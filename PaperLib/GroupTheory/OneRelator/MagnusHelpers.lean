module

public import Mathlib.GroupTheory.Coprod.Basic
public import Mathlib.GroupTheory.FreeGroup.CyclicallyReduced
public import Mathlib.GroupTheory.HNNExtension
public import Mathlib.GroupTheory.PresentedGroup
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import TauCeti.GroupTheory.ProperPower

import Mathlib.GroupTheory.CoprodI
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.Group
import TauCeti.GroupTheory.FreeGroup.Conjugacy.Basic
import TauCeti.GroupTheory.FreeGroup.CyclicallyReduced
import TauCeti.GroupTheory.FreeGroup.MaximalRoot.Basic
import TauCeti.GroupTheory.PresentedGroup

/-!
# Group-Theoretic Helpers for Magnus's One-Relator Induction

This module under standard Lean axioms provides the reusable structural lemmas on free groups,
binary free products,
HNN extensions, and one-relator presentations required for Magnus's Freiheitssatz,
Karrass--Magnus--Solitar torsion-freeness, and cyclicity of centralizers of torsion elements in
one-relator groups:

1. **Free group helpers**: cyclic reduction of conjugacy classes, maximal-root decomposition into a
   nonempty cyclically reduced root that is not a proper power (hence not conjugate to any proper
   power), and torsion-freeness.
2. **Binary free product (`Monoid.Coprod`) helpers**: canonical equivalence with `Bool`-indexed
   `Monoid.CoprodI`, injectivity of `Monoid.Coprod.map`, conjugacy of finite-order elements into
   factors, factor containment of centralizers of nonidentity factor elements, and transfer of
   torsion-freeness and torsion-centralizer cyclicity when one factor is torsion-free.
3. **HNN extension (`HNNExtension`) helpers**: conjugacy of finite-order elements into the base
   group, base-group containment of centralizers of nonidentity torsion elements when the associated
   subgroups are torsion-free, and transfer of torsion-freeness and torsion-centralizer cyclicity
   from the base group.
4. **Presented group helpers**: invariance under conjugating a single relator and splitting off
   generators outside the relator support as a free product with a free group.

## Main declarations

* `FreeGroup.eq_one_of_isOfFinOrder`
* `FreeGroup.exists_isConj_isCyclicallyReduced`
* `FreeGroup.exists_isConj_pow_not_isProperPower`
* `Monoid.Coprod.map_injective`
* `Monoid.Coprod.isConj_inl_or_inr_of_isOfFinOrder`
* `Monoid.Coprod.centralizer_inl_le_range_inl`
* `Monoid.Coprod.eq_one_of_isOfFinOrder`
* `Monoid.Coprod.isCyclic_centralizer_of_isOfFinOrder`
* `HNNExtension.exists_isConj_of_of_isOfFinOrder`
* `HNNExtension.centralizer_of_le_range_of_of_isOfFinOrder`
* `HNNExtension.eq_one_of_isOfFinOrder`
* `HNNExtension.isCyclic_centralizer_of_isOfFinOrder`
* `PresentedGroup.equivOfIsConjSingleton`
* `PresentedGroup.equivCoprodFreeGroupOfSupport`

## References

* Robert D. Gray, Nik Ruškuc, *On groups of units of special and one-relator inverse monoids*,
  arXiv:2103.02995 (2023) (source licensed under CC BY 4.0).
-/

public section

universe u

open scoped Monoid.Coprod

/-! ### 1. Free group helpers -/

namespace FreeGroup

variable {α : Type*}

/-- Every free group is torsion-free: the only element of finite order is `1`. -/
theorem eq_one_of_isOfFinOrder {g : FreeGroup α} (hg : IsOfFinOrder g) : g = 1 := by
  by_contra hg1
  exact not_isOfFinOrder_of_isMulTorsionFree hg1 hg

/-- Every element of `FreeGroup α` is conjugate to an element whose reduced word is cyclically
reduced, preserving non-triviality. -/
theorem exists_isConj_isCyclicallyReduced [DecidableEq α] (r : FreeGroup α) :
    ∃ r' : FreeGroup α, IsConj r r' ∧ IsCyclicallyReduced r'.toWord ∧ (r ≠ 1 → r' ≠ 1) := by
  let L := reduceCyclically r.toWord
  have hcr : IsCyclicallyReduced L := reduceCyclically.isCyclicallyReduced isReduced_toWord
  have hword : (mk L).toWord = L := by
    rw [toWord_mk, hcr.isReduced.reduce_eq]
  have hconj : IsConj r (mk L) := by
    simpa only [mk_toWord] using isConj_mk_reduceCyclically r.toWord
  refine ⟨mk L, hconj, ?_, ?_⟩
  · rwa [hword]
  · intro hr hL1
    rw [hL1] at hconj
    exact hr (isConj_one_left.mp hconj)

/-- Every nonidentity element of `FreeGroup α` is conjugate to a positive power `w ^ m` (`1 ≤ m`)
of a nonidentity cyclically reduced word `w` that is not a proper power (hence not conjugate to any
proper power). -/
theorem exists_isConj_pow_not_isProperPower [DecidableEq α] {r : FreeGroup α} (hr : r ≠ 1) :
    ∃ (w : FreeGroup α) (m : ℕ), 1 ≤ m ∧ w ≠ 1 ∧ IsCyclicallyReduced w.toWord ∧
      IsConj r (w ^ m) ∧ ¬ TauCeti.IsProperPower w := by
  obtain ⟨r₀, hconj₀, _, hne₀⟩ := exists_isConj_isCyclicallyReduced r
  have hr₀ : r₀ ≠ 1 := hne₀ hr
  obtain ⟨⟨w₀, m⟩, ⟨hm0, hpow, hnotpp⟩, -⟩ := IsFreeGroup.exists_maximalRoot (x := r₀) hr₀
  dsimp only at hm0 hpow hnotpp
  obtain ⟨w, hwconj, hwcr, hwne⟩ := exists_isConj_isCyclicallyReduced w₀
  have hw₀1 : w₀ ≠ 1 := TauCeti.ne_one_of_not_isProperPower hnotpp
  have hw1 : w ≠ 1 := hwne hw₀1
  have hwnotpp : ¬ TauCeti.IsProperPower w := by
    obtain ⟨c, hc⟩ := isConj_iff.mp hwconj
    rw [← hc, TauCeti.isProperPower_conj_iff]
    exact hnotpp
  have hpowconj : IsConj r₀ (w ^ m) := by
    rw [← hpow]
    obtain ⟨c, hc⟩ := isConj_iff.mp hwconj
    exact isConj_iff.mpr ⟨c, by rw [← hc, conj_pow]⟩
  exact ⟨w, m, Nat.one_le_iff_ne_zero.mpr hm0, hw1, hwcr, hconj₀.trans hpowconj, hwnotpp⟩

end FreeGroup

/-! ### 2. Binary free product (`Monoid.Coprod`) helpers -/

namespace Monoid.Coprod

private def centralizerConjEquiv {G : Type*} [Group G] {x y c : G} (hc : c * x * c⁻¹ = y) :
    Subgroup.centralizer ({x} : Set G) ≃* Subgroup.centralizer ({y} : Set G) where
  toFun := fun ⟨z, hz⟩ ↦ ⟨MulAut.conj c z, by
    rw [Subgroup.mem_centralizer_singleton_iff] at hz ⊢
    rw [← hc, MulAut.conj_apply]
    calc
      c * z * c⁻¹ * (c * x * c⁻¹) = c * (z * x) * c⁻¹ := by group
      _ = c * (x * z) * c⁻¹ := by rw [hz]
      _ = c * x * c⁻¹ * (c * z * c⁻¹) := by group⟩
  invFun := fun ⟨z, hz⟩ ↦ ⟨(MulAut.conj c).symm z, by
    rw [Subgroup.mem_centralizer_singleton_iff] at hz ⊢
    apply (MulAut.conj c).injective
    rw [map_mul, map_mul, (MulAut.conj c).apply_symm_apply]
    have hcx : MulAut.conj c x = y := hc
    rw [hcx]
    exact hz⟩
  left_inv := fun ⟨z, _⟩ ↦ Subtype.ext ((MulAut.conj c).symm_apply_apply z)
  right_inv := fun ⟨z, _⟩ ↦ Subtype.ext ((MulAut.conj c).apply_symm_apply z)
  map_mul' := fun _ _ ↦ Subtype.ext (map_mul _ _ _)

section BoolCoprodI

private abbrev boolFamily (A B : Type u) : Bool → Type u :=
  Bool.rec A B

@[instance_reducible]
private def instGroupBoolFamily {A B : Type u} [Group A] [Group B] (b : Bool) :
    Group (boolFamily A B b) :=
  Bool.rec (motive := fun b ↦ Group (boolFamily A B b)) ‹Group A› ‹Group B› b

attribute [local instance] instGroupBoolFamily

private def coprodEquivCoprodI (A B : Type u) [Group A] [Group B] :
    (A ∗ B) ≃* Monoid.CoprodI (boolFamily A B) :=
  MonoidHom.toMulEquiv
    (Monoid.Coprod.lift
      (Monoid.CoprodI.of (M := boolFamily A B) (i := false))
      (Monoid.CoprodI.of (M := boolFamily A B) (i := true)))
    (Monoid.CoprodI.lift (M := boolFamily A B) (Bool.rec Monoid.Coprod.inl Monoid.Coprod.inr))
    (Monoid.Coprod.hom_ext
      (by ext x; simp only [MonoidHom.comp_apply, MonoidHom.id_apply, Monoid.Coprod.lift_apply_inl,
        Monoid.CoprodI.lift_of])
      (by ext y; simp only [MonoidHom.comp_apply, MonoidHom.id_apply, Monoid.Coprod.lift_apply_inr,
        Monoid.CoprodI.lift_of]))
    (Monoid.CoprodI.ext_hom _ _ (Bool.rec
      (by ext x; simp only [MonoidHom.comp_apply, MonoidHom.id_apply, Monoid.CoprodI.lift_of,
        Monoid.Coprod.lift_apply_inl])
      (by ext y; simp only [MonoidHom.comp_apply, MonoidHom.id_apply, Monoid.CoprodI.lift_of,
        Monoid.Coprod.lift_apply_inr])))

private lemma coprodEquivCoprodI_inl {A B : Type u} [Group A] [Group B] (a : A) :
    coprodEquivCoprodI A B (Monoid.Coprod.inl a) =
      Monoid.CoprodI.of (M := boolFamily A B) (i := false) a :=
  rfl

private lemma coprodEquivCoprodI_inr {A B : Type u} [Group A] [Group B] (b : B) :
    coprodEquivCoprodI A B (Monoid.Coprod.inr b) =
      Monoid.CoprodI.of (M := boolFamily A B) (i := true) b :=
  rfl

private lemma coprodEquivCoprodI_symm_of_false {A B : Type u} [Group A] [Group B] (a : A) :
    (coprodEquivCoprodI A B).symm (Monoid.CoprodI.of (M := boolFamily A B) (i := false) a) =
      Monoid.Coprod.inl a :=
  (coprodEquivCoprodI A B).symm_apply_apply (Monoid.Coprod.inl a)

private lemma coprodEquivCoprodI_symm_of_true {A B : Type u} [Group A] [Group B] (b : B) :
    (coprodEquivCoprodI A B).symm (Monoid.CoprodI.of (M := boolFamily A B) (i := true) b) =
      Monoid.Coprod.inr b :=
  (coprodEquivCoprodI A B).symm_apply_apply (Monoid.Coprod.inr b)

end BoolCoprodI

section CoprodWordHelpers

private lemma word_prod_eq_one_iff {ι : Type*} {G : ι → Type*} [∀ i, Group (G i)]
    (w : Monoid.CoprodI.Word G) :
    w.prod = 1 ↔ w.toList = [] := by
  classical
  constructor
  · intro h
    have heq : Monoid.CoprodI.Word.equiv (M := G).symm w =
        Monoid.CoprodI.Word.equiv (M := G).symm Monoid.CoprodI.Word.empty := h
    have hw : w = Monoid.CoprodI.Word.empty := Monoid.CoprodI.Word.equiv.symm.injective heq
    rw [hw]
    rfl
  · intro h
    rw [Monoid.CoprodI.Word.prod, h]
    simp

private lemma word_prod_eq_of_iff_eq_singleton {ι : Type*} {G : ι → Type*} [∀ i, Group (G i)]
    (w : Monoid.CoprodI.Word G) {i : ι} {g : G i} (hg : g ≠ 1) :
    w.prod = Monoid.CoprodI.of g ↔ w.toList = [⟨i, g⟩] := by
  classical
  let w0 : Monoid.CoprodI.Word G :=
    { toList := [⟨i, g⟩]
      ne_one := by simpa using hg
      chain_ne := List.isChain_singleton _ }
  have hw0 : w0.prod = Monoid.CoprodI.of g := by
    simp [w0, Monoid.CoprodI.Word.prod]
  constructor
  · intro h
    have heq : Monoid.CoprodI.Word.equiv (M := G).symm w =
        Monoid.CoprodI.Word.equiv (M := G).symm w0 := h.trans hw0.symm
    exact congrArg Monoid.CoprodI.Word.toList (Monoid.CoprodI.Word.equiv.symm.injective heq)
  · intro h
    rw [Monoid.CoprodI.Word.prod, h]
    simp

private lemma coprodI_map_injective {ι : Type*} {G H : ι → Type*}
    [∀ i, Group (G i)] [∀ i, Group (H i)] (f : ∀ i, G i →* H i)
    (hf : ∀ i, Function.Injective (f i)) :
    Function.Injective
      (Monoid.CoprodI.lift fun i ↦ (Monoid.CoprodI.of (M := H) (i := i)).comp (f i)) := by
  classical
  rw [injective_iff_map_eq_one]
  intro x hx
  let w : Monoid.CoprodI.Word G := Monoid.CoprodI.Word.equiv x
  have hwx : w.prod = x := Monoid.CoprodI.Word.equiv.symm_apply_apply x
  let w' : Monoid.CoprodI.Word H :=
    { toList := w.toList.map fun p ↦ ⟨p.1, f p.1 p.2⟩
      ne_one := by
        intro p hp
        obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
        intro h1
        exact w.ne_one q hq ((injective_iff_map_eq_one (f q.1)).mp (hf q.1) q.2 h1)
      chain_ne := by
        have hch := w.chain_ne
        rw [List.isChain_map]
        exact hch }
  have hprod : w'.prod =
      Monoid.CoprodI.lift (fun i ↦ (Monoid.CoprodI.of (M := H) (i := i)).comp (f i)) x := by
    rw [← hwx, Monoid.CoprodI.Word.prod, Monoid.CoprodI.Word.prod, map_list_prod, List.map_map,
      List.map_map]
    congr 1
  have hw'nil : w'.toList = [] := (word_prod_eq_one_iff w').mp (hprod.trans hx)
  have hwnil : w.toList = [] := List.map_eq_nil_iff.mp hw'nil
  rw [← hwx]
  exact (word_prod_eq_one_iff w).mpr hwnil

private lemma coprodI_word_append {ι : Type*} {G : ι → Type*} [∀ i, Group (G i)]
    (w₁ w₂ : Monoid.CoprodI.Word G)
    (hjoin : ∀ a ∈ w₁.toList.getLast?, ∀ b ∈ w₂.toList.head?, a.1 ≠ b.1) :
    ∃ w : Monoid.CoprodI.Word G,
      w.toList = w₁.toList ++ w₂.toList ∧ w.prod = w₁.prod * w₂.prod := by
  refine ⟨{
    toList := w₁.toList ++ w₂.toList
    ne_one := fun l hl ↦ by
      rcases List.mem_append.mp hl with h1 | h2
      · exact w₁.ne_one l h1
      · exact w₂.ne_one l h2
    chain_ne := List.isChain_append.mpr ⟨w₁.chain_ne, w₂.chain_ne, hjoin⟩ }, rfl, ?_⟩
  simp [Monoid.CoprodI.Word.prod]

private lemma coprodI_word_inv {ι : Type*} {G : ι → Type*} [∀ i, Group (G i)]
    (w : Monoid.CoprodI.Word G) :
    ∃ wi : Monoid.CoprodI.Word G,
      wi.toList = (w.toList.map fun p ↦ (⟨p.1, p.2⁻¹⟩ : Σ i, G i)).reverse ∧
      wi.prod = w.prod⁻¹ := by
  have hne : ∀ l ∈ (w.toList.map fun p ↦ (⟨p.1, p.2⁻¹⟩ : Σ i, G i)).reverse, l.2 ≠ 1 := by
    intro l hl
    rw [List.mem_reverse, List.mem_map] at hl
    obtain ⟨p, hp, rfl⟩ := hl
    exact inv_ne_one.mpr (w.ne_one p hp)
  have hchain : ((w.toList.map fun p ↦ (⟨p.1, p.2⁻¹⟩ : Σ i, G i)).reverse).IsChain
      (fun a b ↦ a.1 ≠ b.1) := by
    rw [List.isChain_reverse, List.isChain_map]
    exact w.chain_ne.imp fun _ _ h ↦ h.symm
  refine ⟨⟨_, hne, hchain⟩, rfl, ?_⟩
  simp only [Monoid.CoprodI.Word.prod]
  rw [List.map_reverse, List.map_map]
  induction w.toList with
  | nil => simp
  | cons p t ih =>
    simp only [List.map_cons, List.reverse_cons, List.prod_append, List.prod_cons, List.prod_nil,
      mul_one, mul_inv_rev, Function.comp_apply, map_inv]
    rw [ih]

private lemma coprodI_of_mul_of_eq {ι : Type*} {G : ι → Type*} [∀ i, Group (G i)]
    (p q : Σ i, G i) (h : p.1 = q.1) :
    (Monoid.CoprodI.of p.2 : Monoid.CoprodI G) * Monoid.CoprodI.of q.2 =
      Monoid.CoprodI.of ((h ▸ p.2) * q.2) := by
  cases p with
  | mk i g =>
    cases q with
    | mk j k =>
      dsimp at h
      subst h
      simp [map_mul]

private lemma coprodI_isConj_of_of_isOfFinOrder {ι : Type*} [Nonempty ι]
    {G : ι → Type*} [∀ i, Group (G i)] {x : Monoid.CoprodI G} (hx : IsOfFinOrder x) :
    ∃ (i : ι) (g : G i), IsConj x (Monoid.CoprodI.of g) := by
  classical
  let P : ℕ → Prop := fun n ↦
    ∃ y : Monoid.CoprodI G, IsConj x y ∧ (Monoid.CoprodI.Word.equiv y).toList.length = n
  have hP : ∃ n, P n := ⟨(Monoid.CoprodI.Word.equiv x).toList.length, x, IsConj.refl x, rfl⟩
  obtain ⟨y, hyconj, hylen⟩ := Nat.find_spec hP
  let w : Monoid.CoprodI.Word G := Monoid.CoprodI.Word.equiv y
  have hwy : w.prod = y := Monoid.CoprodI.Word.equiv.symm_apply_apply y
  have hyfin : IsOfFinOrder y := by
    obtain ⟨c, hc⟩ := isConj_iff.mp hyconj
    rw [← hc]
    exact (MulAut.conj c).toMonoidHom.isOfFinOrder hx
  rcases hlist : w.toList with _ | ⟨p, t⟩
  · have hy1 : y = 1 := by
      rw [← hwy]
      exact (word_prod_eq_one_iff w).mpr hlist
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    exact ⟨i₀, 1, by rw [map_one, ← hy1]; exact hyconj⟩
  · rcases ht : t with _ | ⟨q, t'⟩
    · have hyp : y = Monoid.CoprodI.of p.2 := by
        rw [← hwy, Monoid.CoprodI.Word.prod, hlist, ht]
        simp
      exact ⟨p.1, p.2, hyp ▸ hyconj⟩
    · exfalso
      have hne_nil : p :: q :: t' ≠ [] := List.cons_ne_nil _ _
      let lastEl := (p :: q :: t').getLast hne_nil
      by_cases hsame : lastEl.1 = p.1
      · have hlast_eq : (q :: t') = (q :: t').dropLast ++ [lastEl] := by
          have := List.dropLast_append_getLast (List.cons_ne_nil q t')
          simpa [lastEl, List.getLast_cons (List.cons_ne_nil q t')] using this.symm
        let mid : List (Σ i, G i) := (q :: t').dropLast
        have hdecomp : w.toList = [p] ++ mid ++ [lastEl] := by
          rw [hlist, ht]
          simpa [mid] using congrArg (List.cons p) hlast_eq
        let y' : Monoid.CoprodI G := (Monoid.CoprodI.of p.2)⁻¹ * y * Monoid.CoprodI.of p.2
        have hy'conj : IsConj x y' :=
          hyconj.trans (isConj_iff.mpr ⟨(Monoid.CoprodI.of p.2)⁻¹, by simp [y']⟩)
        have hmid_ne : ∀ l ∈ mid, l.2 ≠ 1 := fun l hl ↦
          w.ne_one l (by rw [hdecomp]; simp [hl])
        have hmid_ch : mid.IsChain (fun a b ↦ a.1 ≠ b.1) :=
          w.chain_ne.infix ⟨[p], [lastEl], by simpa [List.append_assoc] using hdecomp.symm⟩
        let wmid : Monoid.CoprodI.Word G := ⟨mid, hmid_ne, hmid_ch⟩
        have hmid_len : mid.length + 2 = Nat.find hP := by
          have := congrArg List.length hdecomp
          simp only [List.length_append, List.length_singleton] at this
          have hwl : w.toList.length = Nat.find hP := hylen
          omega
        let comb : G p.1 := (hsame ▸ lastEl.2) * p.2
        have hy'_eq' : y' = wmid.prod * Monoid.CoprodI.of comb := by
          calc
            y' = (Monoid.CoprodI.of p.2)⁻¹ * w.prod * Monoid.CoprodI.of p.2 := by rw [hwy]
            _ = (Monoid.CoprodI.of p.2)⁻¹ *
                (Monoid.CoprodI.of p.2 * wmid.prod * Monoid.CoprodI.of lastEl.2) *
                Monoid.CoprodI.of p.2 := by
                  simp [Monoid.CoprodI.Word.prod, wmid, hdecomp, mul_assoc]
            _ = wmid.prod * (Monoid.CoprodI.of lastEl.2 * Monoid.CoprodI.of p.2) := by group
            _ = wmid.prod * Monoid.CoprodI.of comb := by
                  rw [coprodI_of_mul_of_eq lastEl p hsame]
        by_cases hcomb : comb = 1
        · have hy'_eq_mid : y' = wmid.prod := by rw [hy'_eq', hcomb, map_one, mul_one]
          have hlen_lt : (Monoid.CoprodI.Word.equiv y').toList.length < Nat.find hP := by
            rw [hy'_eq_mid]
            have : Monoid.CoprodI.Word.equiv wmid.prod = wmid :=
              Monoid.CoprodI.Word.equiv.apply_symm_apply wmid
            rw [this]
            change mid.length < Nat.find hP
            omega
          exact Nat.find_min hP hlen_lt ⟨y', hy'conj, rfl⟩
        · have hjoin : ∀ a ∈ wmid.toList.getLast?, a.1 ≠ p.1 := by
            intro a ha
            have hmid_last_ch : (mid ++ [lastEl]).IsChain (fun u v ↦ u.1 ≠ v.1) :=
              w.chain_ne.infix ⟨[p], [], by simpa [List.append_assoc] using hdecomp.symm⟩
            have := (List.isChain_append.mp hmid_last_ch).2.2 a ha lastEl (by simp)
            exact hsame ▸ this
          let wcomb : Monoid.CoprodI.Word G :=
            { toList := [⟨p.1, comb⟩]
              ne_one := by simpa using hcomb
              chain_ne := List.isChain_singleton _ }
          obtain ⟨wy', hwy'_list, hwy'_prod⟩ := coprodI_word_append wmid wcomb
            (fun a ha b hb ↦ by
              simp only [wcomb, List.head?_cons, Option.mem_def, Option.some.injEq] at hb
              subst hb
              exact hjoin a ha)
          have hy'_eq_wy' : y' = wy'.prod := by
            rw [hy'_eq', hwy'_prod]
            simp [wcomb, Monoid.CoprodI.Word.prod]
          have hlen_lt : (Monoid.CoprodI.Word.equiv y').toList.length < Nat.find hP := by
            rw [hy'_eq_wy']
            have : Monoid.CoprodI.Word.equiv wy'.prod = wy' :=
              Monoid.CoprodI.Word.equiv.apply_symm_apply wy'
            rw [this, hwy'_list]
            simp only [wmid, wcomb, List.length_append, List.length_singleton]
            omega
          exact Nat.find_min hP hlen_lt ⟨y', hy'conj, rfl⟩
      · rw [isOfFinOrder_iff_pow_eq_one] at hyfin
        obtain ⟨k, hk_pos, hpow⟩ := hyfin
        have hlast_head : ∀ a ∈ w.toList.getLast?, ∀ b ∈ w.toList.head?, a.1 ≠ b.1 := by
          intro a ha b hb
          rw [hlist, ht] at ha hb
          have ha' : a = lastEl := by
            rw [Option.mem_def, List.getLast?_eq_some_getLast hne_nil] at ha
            exact Option.some.inj ha.symm
          have hb' : b = p := (Option.some.inj hb).symm
          rw [ha', hb']
          exact hsame
        have hrep : ∀ m : ℕ, 1 ≤ m →
            ∃ wm : Monoid.CoprodI.Word G,
              wm.toList = (List.replicate m w.toList).flatten ∧ wm.prod = y ^ m := by
          intro m hm
          induction m with
          | zero => omega
          | succ m ih =>
            rcases m with _ | m
            · refine ⟨w, by simp, by simp [hwy]⟩
            · obtain ⟨wm, hwm_list, hwm_prod⟩ := ih (by omega)
              have hjoin : ∀ a ∈ w.toList.getLast?, ∀ b ∈ wm.toList.head?, a.1 ≠ b.1 := by
                intro a ha b hb
                rw [hwm_list, List.replicate_succ, List.flatten_cons] at hb
                have hne_w : w.toList ≠ [] := by rw [hlist]; simp
                have hb' : b ∈ w.toList.head? := by
                  rwa [List.head?_append_of_ne_nil _ hne_w] at hb
                exact hlast_head a ha b hb'
              obtain ⟨wsucc, hwsucc_list, hwsucc_prod⟩ := coprodI_word_append w wm hjoin
              refine ⟨wsucc, ?_, ?_⟩
              · rw [hwsucc_list, hwm_list, List.replicate_succ (n := m + 1), List.flatten_cons]
              · rw [hwsucc_prod, hwy, hwm_prod, ← pow_succ']
        obtain ⟨wk, hwk_list, hwk_prod⟩ := hrep k hk_pos
        have hnil := (word_prod_eq_one_iff wk).mp (hwk_prod.trans hpow)
        have hlen0 := congrArg List.length (hwk_list.symm.trans hnil)
        simp only [List.length_flatten, List.map_replicate, List.sum_replicate, smul_eq_mul,
          List.length_nil] at hlen0
        have hwpos : 0 < w.toList.length := by rw [hlist]; simp
        exact Nat.ne_of_gt (Nat.mul_pos hk_pos hwpos) hlen0

private lemma coprodI_centralizer_of_le_range_of {ι : Type*} {G : ι → Type*} [∀ i, Group (G i)]
    {i : ι} {a : G i} (ha : a ≠ 1) {x : Monoid.CoprodI G}
    (hx : x ∈ Subgroup.centralizer ({Monoid.CoprodI.of a} : Set (Monoid.CoprodI G))) :
    x ∈ (Monoid.CoprodI.of (M := G) (i := i)).range := by
  classical
  have hcomm : x * Monoid.CoprodI.of a * x⁻¹ = Monoid.CoprodI.of a := by
    have hmul : Monoid.CoprodI.of a * x = x * Monoid.CoprodI.of a :=
      Subgroup.mem_centralizer_iff.mp hx _ rfl
    rw [← hmul]
    group
  let w : Monoid.CoprodI.Word G := Monoid.CoprodI.Word.equiv x
  have hwx : w.prod = x := Monoid.CoprodI.Word.equiv.symm_apply_apply x
  rcases hnil : w.toList.eq_nil_or_concat with h0 | ⟨l, last, hl⟩
  · have hx1 : x = 1 := by rw [← hwx]; exact (word_prod_eq_one_iff w).mpr h0
    exact ⟨1, by rw [map_one, hx1]⟩
  · rw [List.concat_eq_append] at hl
    obtain ⟨u, a_end, hxu, hu_last⟩ :
        ∃ (u : Monoid.CoprodI.Word G) (a_end : G i),
          x = u.prod * Monoid.CoprodI.of a_end ∧
          ∀ p ∈ u.toList.getLast?, p.1 ≠ i := by
      by_cases hi : last.1 = i
      · have hl_ne : ∀ p ∈ l, p.2 ≠ 1 := fun p hp ↦
          w.ne_one p (by rw [hl]; exact List.mem_append_left _ hp)
        have hl_ch : l.IsChain (fun p q ↦ p.1 ≠ q.1) :=
          w.chain_ne.infix ⟨[], [last], by simpa using hl.symm⟩
        let u : Monoid.CoprodI.Word G := ⟨l, hl_ne, hl_ch⟩
        have hlast_ch : ∀ p ∈ l.getLast?, p.1 ≠ i := by
          intro p hp
          have hch := w.chain_ne
          rw [hl, List.isChain_append] at hch
          exact hi ▸ hch.2.2 p hp last (by simp)
        refine ⟨u, hi ▸ last.2, ?_, hlast_ch⟩
        rw [← hwx, Monoid.CoprodI.Word.prod, hl, List.map_append, List.prod_append]
        change _ = u.prod * Monoid.CoprodI.of (hi ▸ last.2)
        cases last with
        | mk il gl =>
          dsimp at hi
          subst hi
          simp [u, Monoid.CoprodI.Word.prod]
      · refine ⟨w, 1, by rw [map_one, mul_one, hwx], ?_⟩
        intro p hp
        rw [hl, List.getLast?_concat] at hp
        have : p = last := Option.some.inj hp.symm
        rwa [this]
    by_cases hunil : u.toList = []
    · have hu1 : u.prod = 1 := (word_prod_eq_one_iff u).mpr hunil
      rw [hxu, hu1, one_mul]
      exact ⟨a_end, rfl⟩
    · exfalso
      let a' : G i := a_end * a * a_end⁻¹
      have ha' : a' ≠ 1 := by
        intro h1
        have : a = 1 := by
          calc
            a = a_end⁻¹ * a' * a_end := by simp [a', mul_assoc]
            _ = a_end⁻¹ * 1 * a_end := by rw [h1]
            _ = 1 := by group
        exact ha this
      let wa' : Monoid.CoprodI.Word G :=
        { toList := [⟨i, a'⟩]
          ne_one := by simpa using ha'
          chain_ne := List.isChain_singleton _ }
      obtain ⟨ui, hui_list, hui_prod⟩ := coprodI_word_inv u
      have hjoin1 : ∀ p ∈ u.toList.getLast?, ∀ q ∈ wa'.toList.head?, p.1 ≠ q.1 := by
        intro p hp q hq
        simp only [wa', List.head?_cons, Option.mem_def, Option.some.injEq] at hq
        subst hq
        exact hu_last p hp
      obtain ⟨w1, hw1_list, hw1_prod⟩ := coprodI_word_append u wa' hjoin1
      have hjoin2 : ∀ p ∈ w1.toList.getLast?, ∀ q ∈ ui.toList.head?, p.1 ≠ q.1 := by
        intro p hp q hq
        rw [hw1_list] at hp
        have hp' : p = ⟨i, a'⟩ := by simpa [wa'] using hp.symm
        rw [hui_list] at hq
        have hq' : ∃ r ∈ u.toList.getLast?, q = ⟨r.1, r.2⁻¹⟩ := by
          rw [Option.mem_def, List.head?_reverse, List.getLast?_map] at hq
          cases hlast_u : u.toList.getLast? with
          | none => simp [hlast_u] at hq
          | some r =>
            rw [hlast_u] at hq
            exact ⟨r, rfl, (Option.some.inj hq).symm⟩
        obtain ⟨r, hr, rfl⟩ := hq'
        rw [hp']
        exact (hu_last r hr).symm
      obtain ⟨w2, hw2_list, hw2_prod⟩ := coprodI_word_append w1 ui hjoin2
      have hw2_eq : w2.prod = Monoid.CoprodI.of a := by
        calc
          w2.prod = u.prod * Monoid.CoprodI.of a' * u.prod⁻¹ := by
            rw [hw2_prod, hw1_prod, hui_prod]
            simp [wa', Monoid.CoprodI.Word.prod]
          _ = (u.prod * Monoid.CoprodI.of a_end) * Monoid.CoprodI.of a *
              (u.prod * Monoid.CoprodI.of a_end)⁻¹ := by
            simp only [a', map_mul, map_inv]
            group
          _ = x * Monoid.CoprodI.of a * x⁻¹ := by rw [← hxu]
          _ = Monoid.CoprodI.of a := hcomm
      have hw2_single := (word_prod_eq_of_iff_eq_singleton w2 ha).mp hw2_eq
      have hlen := congrArg List.length (hw2_list.symm.trans hw2_single)
      simp only [hw1_list, hui_list, wa', List.length_append, List.length_singleton,
        List.length_reverse, List.length_map] at hlen
      have hupos : 0 < u.toList.length := List.length_pos_iff.mpr hunil
      omega

end CoprodWordHelpers

attribute [local instance] instGroupBoolFamily

/-- `Monoid.Coprod.map` preserves injectivity for groups. -/
theorem map_injective {A₁ A₂ B₁ B₂ : Type u} [Group A₁] [Group A₂] [Group B₁] [Group B₂]
    {f : A₁ →* A₂} {g : B₁ →* B₂} (hf : Function.Injective f) (hg : Function.Injective g) :
    Function.Injective (Monoid.Coprod.map f g) := by
  let e₁ := coprodEquivCoprodI A₁ B₁
  let e₂ := coprodEquivCoprodI A₂ B₂
  let fgI : ∀ b : Bool, boolFamily A₁ B₁ b →* boolFamily A₂ B₂ b := Bool.rec f g
  have hfgI : ∀ b : Bool, Function.Injective (fgI b) := Bool.rec hf hg
  have hcomm :
      e₂.toMonoidHom.comp (Monoid.Coprod.map f g) =
        (Monoid.CoprodI.lift fun b ↦
          (Monoid.CoprodI.of (M := boolFamily A₂ B₂) (i := b)).comp (fgI b)).comp
          e₁.toMonoidHom := by
    apply Monoid.Coprod.hom_ext
    · ext a
      change e₂ (Monoid.Coprod.inl (f a)) =
        Monoid.CoprodI.lift (fun b ↦ (Monoid.CoprodI.of (i := b)).comp (fgI b))
          (e₁ (Monoid.Coprod.inl a))
      rw [coprodEquivCoprodI_inl, coprodEquivCoprodI_inl, Monoid.CoprodI.lift_of]
      rfl
    · ext b
      change e₂ (Monoid.Coprod.inr (g b)) =
        Monoid.CoprodI.lift (fun b ↦ (Monoid.CoprodI.of (i := b)).comp (fgI b))
          (e₁ (Monoid.Coprod.inr b))
      rw [coprodEquivCoprodI_inr, coprodEquivCoprodI_inr, Monoid.CoprodI.lift_of]
      rfl
  have hinj : Function.Injective (e₂.toMonoidHom.comp (Monoid.Coprod.map f g)) := by
    rw [hcomm]
    exact (coprodI_map_injective fgI hfgI).comp e₁.injective
  exact Function.Injective.of_comp hinj

/-- Every finite-order element of a binary free product `A ∗ B` is conjugate to an element of `A`
or an element of `B`. -/
theorem isConj_inl_or_inr_of_isOfFinOrder {A B : Type u} [Group A] [Group B]
    {x : A ∗ B} (hx : IsOfFinOrder x) :
    (∃ a : A, IsConj x (Monoid.Coprod.inl a)) ∨ (∃ b : B, IsConj x (Monoid.Coprod.inr b)) := by
  let e := coprodEquivCoprodI A B
  have hx' : IsOfFinOrder (e x) := e.toMonoidHom.isOfFinOrder hx
  obtain ⟨b, g, hconj⟩ := coprodI_isConj_of_of_isOfFinOrder hx'
  cases b with
  | false =>
    left
    refine ⟨g, ?_⟩
    have h1 := e.symm.toMonoidHom.map_isConj hconj
    rw [MulEquiv.coe_toMonoidHom, e.symm_apply_apply, coprodEquivCoprodI_symm_of_false] at h1
    exact h1
  | true =>
    right
    refine ⟨g, ?_⟩
    have h1 := e.symm.toMonoidHom.map_isConj hconj
    rw [MulEquiv.coe_toMonoidHom, e.symm_apply_apply, coprodEquivCoprodI_symm_of_true] at h1
    exact h1

/-- In a binary free product `A ∗ B`, the centralizer of any nonidentity element `inl a` lies in
the image of `inl`. -/
theorem centralizer_inl_le_range_inl {A B : Type u} [Group A] [Group B]
    {a : A} (ha : a ≠ 1) :
    Subgroup.centralizer ({Monoid.Coprod.inl a} : Set (A ∗ B)) ≤
      (Monoid.Coprod.inl : A →* A ∗ B).range := by
  intro x hx
  let e := coprodEquivCoprodI A B
  have hex : e x ∈ Subgroup.centralizer
      ({Monoid.CoprodI.of (M := boolFamily A B) (i := false) a} :
        Set (Monoid.CoprodI (boolFamily A B))) := by
    rw [Subgroup.mem_centralizer_singleton_iff] at hx ⊢
    rw [← coprodEquivCoprodI_inl]
    exact hx.map e
  obtain ⟨a', ha'⟩ := coprodI_centralizer_of_le_range_of ha hex
  refine ⟨a', e.injective ?_⟩
  exact (coprodEquivCoprodI_inl (A := A) (B := B) a').trans ha'

/-- If both factors `A` and `B` of a binary free product are torsion-free, then `A ∗ B` is
torsion-free. -/
theorem eq_one_of_isOfFinOrder {A B : Type u} [Group A] [Group B]
    (hA : ∀ a : A, IsOfFinOrder a → a = 1) (hB : ∀ b : B, IsOfFinOrder b → b = 1)
    {x : A ∗ B} (hx : IsOfFinOrder x) : x = 1 := by
  rcases isConj_inl_or_inr_of_isOfFinOrder hx with ⟨a, hconj⟩ | ⟨b, hconj⟩
  · have ha_fin : IsOfFinOrder (Monoid.Coprod.inl a : A ∗ B) := by
      obtain ⟨c, hc⟩ := isConj_iff.mp hconj
      rw [← hc]
      exact (MulAut.conj c).toMonoidHom.isOfFinOrder hx
    have ha_fin' : IsOfFinOrder a := by
      simpa using (Monoid.Coprod.fst (M := A) (N := B)).isOfFinOrder ha_fin
    have ha1 : a = 1 := hA a ha_fin'
    rw [ha1, map_one] at hconj
    exact isConj_one_left.mp hconj
  · have hb_fin : IsOfFinOrder (Monoid.Coprod.inr b : A ∗ B) := by
      obtain ⟨c, hc⟩ := isConj_iff.mp hconj
      rw [← hc]
      exact (MulAut.conj c).toMonoidHom.isOfFinOrder hx
    have hb_fin' : IsOfFinOrder b := by
      simpa using (Monoid.Coprod.snd (M := A) (N := B)).isOfFinOrder hb_fin
    have hb1 : b = 1 := hB b hb_fin'
    rw [hb1, map_one] at hconj
    exact isConj_one_left.mp hconj

/-- If `B` is torsion-free and every nonidentity torsion element of `A` has cyclic centralizer,
then every nonidentity torsion element of `A ∗ B` has cyclic centralizer. -/
theorem isCyclic_centralizer_of_isOfFinOrder {A B : Type u} [Group A] [Group B]
    (hA : ∀ a : A, a ≠ 1 → IsOfFinOrder a → IsCyclic (Subgroup.centralizer ({a} : Set A)))
    (hB : ∀ b : B, IsOfFinOrder b → b = 1)
    {x : A ∗ B} (hx : x ≠ 1) (htors : IsOfFinOrder x) :
    IsCyclic (Subgroup.centralizer ({x} : Set (A ∗ B))) := by
  rcases isConj_inl_or_inr_of_isOfFinOrder htors with ⟨a, hconj⟩ | ⟨b, hconj⟩
  · obtain ⟨c, hc⟩ := isConj_iff.mp hconj
    have ha1 : a ≠ 1 := by
      rintro rfl
      rw [map_one] at hconj
      exact hx (isConj_one_left.mp hconj)
    have ha_fin : IsOfFinOrder a := by
      have h1 : IsOfFinOrder (Monoid.Coprod.inl a : A ∗ B) := by
        rw [← hc]
        exact (MulAut.conj c).toMonoidHom.isOfFinOrder htors
      simpa using (Monoid.Coprod.fst (M := A) (N := B)).isOfFinOrder h1
    have hcycA : IsCyclic (Subgroup.centralizer ({a} : Set A)) := hA a ha1 ha_fin
    let eConj := centralizerConjEquiv hc
    let φ : Subgroup.centralizer ({Monoid.Coprod.inl a} : Set (A ∗ B)) →*
        Subgroup.centralizer ({a} : Set A) :=
      { toFun := fun ⟨z, hz⟩ ↦ ⟨Monoid.Coprod.fst z, by
          rw [Subgroup.mem_centralizer_singleton_iff] at hz ⊢
          simpa using hz.map (Monoid.Coprod.fst (M := A) (N := B))⟩
        map_one' := Subtype.ext (map_one _)
        map_mul' := fun _ _ ↦ Subtype.ext (map_mul _ _ _) }
    have hφ_inj : Function.Injective φ := by
      rintro ⟨z₁, hz₁⟩ ⟨z₂, hz₂⟩ heq
      obtain ⟨a₁, rfl⟩ := centralizer_inl_le_range_inl ha1 hz₁
      obtain ⟨a₂, rfl⟩ := centralizer_inl_le_range_inl ha1 hz₂
      have haeq : a₁ = a₂ := by
        have := congrArg Subtype.val heq
        simpa [φ] using this
      exact Subtype.ext (congrArg Monoid.Coprod.inl haeq)
    exact isCyclic_of_injective (φ.comp eConj.toMonoidHom) (hφ_inj.comp eConj.injective)
  · exfalso
    obtain ⟨c, hc⟩ := isConj_iff.mp hconj
    have hb_fin : IsOfFinOrder b := by
      have h1 : IsOfFinOrder (Monoid.Coprod.inr b : A ∗ B) := by
        rw [← hc]
        exact (MulAut.conj c).toMonoidHom.isOfFinOrder htors
      simpa using (Monoid.Coprod.snd (M := A) (N := B)).isOfFinOrder h1
    have hb1 : b = 1 := hB b hb_fin
    rw [hb1, map_one] at hconj
    exact hx (isConj_one_left.mp hconj)

end Monoid.Coprod

/-! ### 3. HNN extension (`HNNExtension`) helpers -/

namespace HNNExtension

variable {H : Type*} [Group H] {A B : Subgroup H} {φ : A ≃* B}

private lemma exists_reducedWord_eq (x : HNNExtension H A B φ) :
    ∃ w : NormalWord.ReducedWord H A B, w.prod φ = x := by
  obtain ⟨d⟩ := NormalWord.TransversalPair.nonempty H A B
  let w := NormalWord.equiv φ d x
  exact ⟨w.toReducedWord, (NormalWord.equiv φ d).symm_apply_apply x⟩

private lemma reducedWord_append_of_head_one (w₁ w₂ : NormalWord.ReducedWord H A B)
    (h₂ : w₂.head = 1)
    (hjoin : ∀ a ∈ w₁.toList.getLast?, ∀ b ∈ w₂.toList.head?,
      a.2 ∈ toSubgroup A B a.1 → a.1 = b.1) :
    ∃ w : NormalWord.ReducedWord H A B,
      w.head = w₁.head ∧ w.toList = w₁.toList ++ w₂.toList ∧
      w.prod φ = w₁.prod φ * w₂.prod φ := by
  refine ⟨{
    head := w₁.head
    toList := w₁.toList ++ w₂.toList
    chain := List.isChain_append.mpr ⟨w₁.chain, w₂.chain, hjoin⟩ }, rfl, rfl, ?_⟩
  simp [NormalWord.ReducedWord.prod, h₂, mul_assoc]

/-- Every element of finite order in `HNNExtension H A B φ` is conjugate to `HNNExtension.of h` for
some `h : H`. -/
theorem exists_isConj_of_of_isOfFinOrder {x : HNNExtension H A B φ} (hx : IsOfFinOrder x) :
    ∃ h : H, IsConj x (of h) := by
  classical
  let P : ℕ → Prop := fun n ↦
    ∃ (y : HNNExtension H A B φ) (w : NormalWord.ReducedWord H A B),
      IsConj x y ∧ w.prod φ = y ∧ w.toList.length = n
  have hP : ∃ n, P n := by
    obtain ⟨w, hw⟩ := exists_reducedWord_eq x
    exact ⟨w.toList.length, x, w, IsConj.refl x, hw, rfl⟩
  obtain ⟨y, w, hyconj, hwy, hwlen⟩ := Nat.find_spec hP
  rcases hlist : w.toList with _ | ⟨p, t⟩
  · refine ⟨w.head, ?_⟩
    have : y = of w.head := by
      rw [← hwy, NormalWord.ReducedWord.prod, hlist]
      simp
    exact this ▸ hyconj
  · exfalso
    have hne : p :: t ≠ [] := List.cons_ne_nil _ _
    let last := (p :: t).getLast hne
    let init := (p :: t).dropLast
    have hdecomp : p :: t = init ++ [last] := (List.dropLast_append_getLast hne).symm
    let w₁ : NormalWord.ReducedWord H A B :=
      { head := 1
        toList := init ++ [(last.1, last.2 * w.head)]
        chain := by
          have hch := w.chain
          rw [hlist, hdecomp, List.isChain_append] at hch
          refine List.isChain_append.mpr ⟨hch.1, List.isChain_singleton _, ?_⟩
          intro a ha b hb ham
          simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hb
          subst hb
          exact hch.2.2 a ha last (by simp) ham }
    let y₁ : HNNExtension H A B φ := (of w.head)⁻¹ * y * of w.head
    have hy₁conj : IsConj x y₁ :=
      hyconj.trans (isConj_iff.mpr ⟨(of w.head)⁻¹, by simp [y₁]⟩)
    have hw₁prod : w₁.prod φ = y₁ := by
      have : y = of w.head *
          ((init.map fun z ↦ HNNExtension.t ^ (z.1 : ℤ) * of z.2).prod *
            (HNNExtension.t ^ (last.1 : ℤ) * of last.2)) := by
        rw [← hwy, NormalWord.ReducedWord.prod, hlist, hdecomp, List.map_append, List.prod_append]
        simp
      simp only [w₁, NormalWord.ReducedWord.prod, map_one, one_mul, List.map_append,
        List.prod_append, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
        map_mul, y₁, this]
      group
    have hw₁len : w₁.toList.length = Nat.find hP := by
      rw [← hwlen, hlist, hdecomp]
      simp [w₁]
    have hy₁fin : IsOfFinOrder y₁ := by
      obtain ⟨c, hc⟩ := isConj_iff.mp hy₁conj
      rw [← hc]
      exact (MulAut.conj c).toMonoidHom.isOfFinOrder hx
    by_cases hpinch : last.2 * w.head ∈ toSubgroup A B last.1 ∧ last.1 = -p.1
    · obtain ⟨hmem, hneg⟩ := hpinch
      rcases hinit : init with _ | ⟨q, init'⟩
      · have hp_last : p = last := by
          have := hdecomp
          rw [hinit, List.nil_append] at this
          exact (List.cons.inj this).1
        rw [hp_last] at hneg
        rcases Int.units_eq_one_or last.1 with h1 | h1 <;> rw [h1] at hneg <;> simp at hneg
      · have hqp : q = p := by
          have := hdecomp
          rw [hinit, List.cons_append] at this
          exact (List.cons.inj this).1.symm
        let a_el : toSubgroup A B last.1 := ⟨last.2 * w.head, hmem⟩
        let b_el : H := (toSubgroupEquiv φ last.1 a_el : H)
        have hconj_rel : (HNNExtension.t ^ (last.1 : ℤ) * of (last.2 * w.head) :
            HNNExtension H A B φ) * HNNExtension.t ^ (p.1 : ℤ) = of b_el := by
          have hp_eq : p.1 = -last.1 := by rw [hneg, neg_neg]
          rw [hp_eq]
          have hrel_gen (u : ℤˣ) (x : H) (hx : x ∈ toSubgroup A B u) :
              (HNNExtension.t ^ (u : ℤ) * of x : HNNExtension H A B φ) *
                HNNExtension.t ^ ((-u : ℤˣ) : ℤ) =
                of (toSubgroupEquiv φ u ⟨x, hx⟩ : H) := by
            rcases Int.units_eq_one_or u with rfl | rfl
            · simp only [Units.val_one, zpow_one, Units.val_neg, zpow_neg, toSubgroupEquiv_one]
              exact (equiv_eq_conj (φ := φ) ⟨x, hx⟩).symm
            · simp only [Units.val_neg, Units.val_one, zpow_neg, zpow_one, neg_neg,
                toSubgroupEquiv_neg_one]
              exact (equiv_symm_eq_conj (φ := φ) ⟨x, hx⟩).symm
          exact hrel_gen last.1 (last.2 * w.head) hmem
        let c : HNNExtension H A B φ := HNNExtension.t ^ (last.1 : ℤ) * of (last.2 * w.head)
        let y₂ : HNNExtension H A B φ := c * y₁ * c⁻¹
        have hy₂conj : IsConj x y₂ :=
          hy₁conj.trans (isConj_iff.mpr ⟨c, rfl⟩)
        have hw₁_split : y₁ = (HNNExtension.t ^ (p.1 : ℤ) * of p.2) *
            (init'.map fun z ↦ HNNExtension.t ^ (z.1 : ℤ) * of z.2).prod * c := by
          rw [← hw₁prod]
          simp only [w₁, NormalWord.ReducedWord.prod, map_one, one_mul, hinit, hqp,
            List.cons_append, List.map_cons, List.map_append, List.map_nil, List.prod_cons,
            List.prod_append, List.prod_nil, mul_one, c]
          group
        have hy₂_eq : y₂ = of (b_el * p.2) *
            (init'.map fun z ↦ HNNExtension.t ^ (z.1 : ℤ) * of z.2).prod := by
          calc
            y₂ = c * ((HNNExtension.t ^ (p.1 : ℤ) * of p.2) *
                (init'.map fun z ↦ HNNExtension.t ^ (z.1 : ℤ) * of z.2).prod * c) * c⁻¹ := by
                  dsimp only [y₂]; rw [hw₁_split]
            _ = (c * HNNExtension.t ^ (p.1 : ℤ)) * of p.2 *
                (init'.map fun z ↦ HNNExtension.t ^ (z.1 : ℤ) * of z.2).prod := by group
            _ = of b_el * of p.2 *
                (init'.map fun z ↦ HNNExtension.t ^ (z.1 : ℤ) * of z.2).prod := by rw [hconj_rel]
            _ = of (b_el * p.2) *
                (init'.map fun z ↦ HNNExtension.t ^ (z.1 : ℤ) * of z.2).prod := by rw [map_mul]
        have hinit'_ch : init'.IsChain (fun a b ↦ a.2 ∈ toSubgroup A B a.1 → a.1 = b.1) := by
          have hch : (init ++ [(last.1, last.2 * w.head)]).IsChain
              (fun a b ↦ a.2 ∈ toSubgroup A B a.1 → a.1 = b.1) := w₁.chain
          rw [hinit, List.cons_append] at hch
          exact List.IsChain.infix (List.isChain_cons.mp hch).2
            ⟨[], [(last.1, last.2 * w.head)], rfl⟩
        let w₂ : NormalWord.ReducedWord H A B :=
          { head := b_el * p.2
            toList := init'
            chain := hinit'_ch }
        have hw₂_prod : w₂.prod φ = y₂ := by
          rw [hy₂_eq]
          rfl
        have hlen_lt : w₂.toList.length < Nat.find hP := by
          have h1 : w₁.toList.length = init'.length + 2 := by
            simp [w₁, hinit]
          have h2 : w₂.toList.length = init'.length := rfl
          omega
        exact Nat.find_min hP hlen_lt ⟨y₂, w₂, hy₂conj, hw₂_prod, rfl⟩
    · rw [isOfFinOrder_iff_pow_eq_one] at hy₁fin
      obtain ⟨k, hk_pos, hpow⟩ := hy₁fin
      have hhead_fst : ∀ b ∈ w₁.toList.head?, b.1 = p.1 := by
        intro b hb
        cases hinit : init with
        | nil =>
          have hpl : p = last := by
            have := hdecomp
            rw [hinit, List.nil_append] at this
            exact (List.cons.inj this).1
          simp only [w₁, hinit, List.nil_append, List.head?_cons, Option.mem_def,
            Option.some.injEq] at hb
          subst hb
          exact (congrArg Prod.fst hpl).symm
        | cons r rs =>
          have hrp : r = p := by
            have := hdecomp
            rw [hinit, List.cons_append] at this
            exact (List.cons.inj this).1.symm
          simp only [w₁, hinit, List.cons_append, List.head?_cons, Option.mem_def,
            Option.some.injEq] at hb
          subst hb
          exact congrArg Prod.fst hrp
      have hjoin_self : ∀ a ∈ w₁.toList.getLast?, ∀ b ∈ w₁.toList.head?,
          a.2 ∈ toSubgroup A B a.1 → a.1 = b.1 := by
        intro a ha b hb ham
        have ha' : a = (last.1, last.2 * w.head) := by
          have : w₁.toList.getLast? = some (last.1, last.2 * w.head) := by simp [w₁]
          rw [Option.mem_def, this] at ha
          exact (Option.some.inj ha).symm
        rw [ha'] at ham ⊢
        rw [hhead_fst b hb]
        by_contra hne_u
        have hneg : last.1 = -p.1 := (Int.units_ne_iff_eq_neg).mp hne_u
        exact hpinch ⟨ham, hneg⟩
      have hrep : ∀ m : ℕ, 1 ≤ m →
          ∃ wm : NormalWord.ReducedWord H A B,
            wm.head = 1 ∧ wm.toList = (List.replicate m w₁.toList).flatten ∧
              wm.prod φ = y₁ ^ m := by
        intro m hm
        induction m with
        | zero => omega
        | succ m ih =>
          rcases m with _ | m
          · exact ⟨w₁, rfl, by simp, by simp [hw₁prod]⟩
          · obtain ⟨wm, hwm_head, hwm_list, hwm_prod⟩ := ih (by omega)
            have hjoin : ∀ a ∈ w₁.toList.getLast?, ∀ b ∈ wm.toList.head?,
                a.2 ∈ toSubgroup A B a.1 → a.1 = b.1 := by
              intro a ha b hb ham
              rw [hwm_list, List.replicate_succ, List.flatten_cons] at hb
              have hne_w₁ : w₁.toList ≠ [] := by simp [w₁]
              have hb' : b ∈ w₁.toList.head? := by
                rwa [List.head?_append_of_ne_nil _ hne_w₁] at hb
              exact hjoin_self a ha b hb' ham
            obtain ⟨wsucc, hwsucc_head, hwsucc_list, hwsucc_prod⟩ :=
              reducedWord_append_of_head_one (φ := φ) w₁ wm hwm_head hjoin
            refine ⟨wsucc, hwsucc_head, ?_, ?_⟩
            · rw [hwsucc_list, hwm_list, List.replicate_succ (n := m + 1), List.flatten_cons]
            · rw [hwsucc_prod, hw₁prod, hwm_prod, ← pow_succ']
      obtain ⟨wk, _, hwk_list, hwk_prod⟩ := hrep k hk_pos
      have hnil : wk.toList = [] :=
        ReducedWord.toList_eq_nil_of_mem_of_range φ wk
          (by rw [hwk_prod, hpow]; exact ⟨1, map_one _⟩)
      have hlen0 := congrArg List.length (hwk_list.symm.trans hnil)
      simp only [List.length_flatten, List.map_replicate, List.sum_replicate, smul_eq_mul,
        List.length_nil] at hlen0
      have hw₁pos : 0 < w₁.toList.length := by simp [w₁]
      exact Nat.ne_of_gt (Nat.mul_pos hk_pos hw₁pos) hlen0

/-- When both associated subgroups `A` and `B` are torsion-free, the centralizer of any nonidentity
finite-order element `of h` in `HNNExtension H A B φ` lies in `of.range`. -/
theorem centralizer_of_le_range_of_of_isOfFinOrder
    (hA : ∀ a : H, a ∈ A → IsOfFinOrder a → a = 1)
    (hB : ∀ b : H, b ∈ B → IsOfFinOrder b → b = 1)
    {h : H} (hh : h ≠ 1) (htors : IsOfFinOrder h) :
    Subgroup.centralizer ({of h} : Set (HNNExtension H A B φ)) ≤
      (of : H →* HNNExtension H A B φ).range := by
  have hconj_word : ∀ (l : List (ℤˣ × H)) (g : H)
      (hch : l.IsChain (fun a b ↦ a.2 ∈ toSubgroup A B a.1 → a.1 = b.1))
      (hl_ne : l ≠ []) (hlast : (l.getLast hl_ne).2 = 1)
      (h' : H) (hh' : h' ∉ toSubgroup A B (l.getLast hl_ne).1),
      ∃ w : NormalWord.ReducedWord H A B,
        w.head = g ∧
        w.toList.head?.map Prod.fst = l.head?.map Prod.fst ∧
        w.toList.getLast? = some (-(l.head hl_ne).1, g⁻¹) ∧
        w.toList.length = 2 * l.length ∧
        w.prod φ = (of g * (l.map fun z ↦ HNNExtension.t ^ (z.1 : ℤ) * of z.2).prod) *
          of h' * (of g * (l.map fun z ↦ HNNExtension.t ^ (z.1 : ℤ) * of z.2).prod)⁻¹ := by
    intro l
    induction l with
    | nil => intro _ _ hl_ne; exact False.elim (hl_ne rfl)
    | cons p tl ih =>
      intro g hch hl_ne hlast h' hh'
      rcases tl with _ | ⟨q, tl'⟩
      · have hp2 : p.2 = 1 := by simpa using hlast
        have hh'p : h' ∉ toSubgroup A B p.1 := by simpa using hh'
        refine ⟨{
          head := g
          toList := [(p.1, h'), (-p.1, g⁻¹)]
          chain := by
            rw [List.isChain_cons_cons]
            exact ⟨fun hm ↦ False.elim (hh'p hm), List.isChain_singleton _⟩ },
          rfl, by simp, by simp, by simp, ?_⟩
        simp only [NormalWord.ReducedWord.prod, List.map_cons, List.map_nil, List.prod_cons,
          List.prod_nil, mul_one, hp2, map_one, Units.val_neg, zpow_neg, map_inv]
        group
      · have htl_ne : q :: tl' ≠ [] := List.cons_ne_nil _ _
        have hpq : p.2 ∈ toSubgroup A B p.1 → p.1 = q.1 := (List.isChain_cons_cons.mp hch).1
        have htl_ch : (q :: tl').IsChain (fun a b ↦ a.2 ∈ toSubgroup A B a.1 → a.1 = b.1) :=
          (List.isChain_cons.mp hch).2
        have hlast_tl : ((q :: tl').getLast htl_ne).2 = 1 := by
          simpa [List.getLast_cons htl_ne] using hlast
        have hh'_tl : h' ∉ toSubgroup A B ((q :: tl').getLast htl_ne).1 := by
          simpa [List.getLast_cons htl_ne] using hh'
        obtain ⟨w₀, hw₀_head, hw₀_fst, hw₀_last, hw₀_len, hw₀_prod⟩ :=
          ih p.2 htl_ch htl_ne hlast_tl h' hh'_tl
        have hw₀_chain_left : ((p.1, p.2) :: w₀.toList).IsChain
            (fun a b ↦ a.2 ∈ toSubgroup A B a.1 → a.1 = b.1) := by
          refine List.isChain_cons.mpr ⟨?_, w₀.chain⟩
          intro b hb hmem
          have hfst : w₀.toList.head?.map Prod.fst = some q.1 := by simpa using hw₀_fst
          have hb_eq : w₀.toList.head? = some b := hb
          rw [hb_eq, Option.map_some] at hfst
          rw [Option.some.inj hfst]
          exact hpq hmem
        have hw₀_chain_full : ((p.1, p.2) :: w₀.toList ++ [(-p.1, g⁻¹)]).IsChain
            (fun a b ↦ a.2 ∈ toSubgroup A B a.1 → a.1 = b.1) := by
          refine List.isChain_append.mpr ⟨hw₀_chain_left, List.isChain_singleton _, ?_⟩
          intro a ha b hb hmem
          simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hb
          subst hb
          have hw₀_ne : w₀.toList ≠ [] := by
            intro hnil
            rw [hnil] at hw₀_len
            simp at hw₀_len
          have ha' : a = (-q.1, p.2⁻¹) := by
            have hgl : ((p.1, p.2) :: w₀.toList).getLast? = w₀.toList.getLast? :=
              List.getLast?_cons_of_ne_nil hw₀_ne
            rw [Option.mem_def, hgl, hw₀_last] at ha
            exact (Option.some.inj ha).symm
          rw [ha'] at hmem ⊢
          by_cases heq : p.1 = q.1
          · rw [heq]
          · have hneg : -q.1 = p.1 := by
              have h1 : q.1 = -p.1 := (Int.units_ne_iff_eq_neg).mp (Ne.symm heq)
              rw [h1, neg_neg]
            rw [hneg] at hmem
            have hp2_mem : p.2 ∈ toSubgroup A B p.1 := inv_mem_iff.mp hmem
            exact False.elim (heq (hpq hp2_mem))
        refine ⟨{
          head := g
          toList := (p.1, p.2) :: w₀.toList ++ [(-p.1, g⁻¹)]
          chain := hw₀_chain_full }, rfl, by simp, ?_, by simp [hw₀_len]; omega, ?_⟩
        · change ((p.1, p.2) :: w₀.toList ++ [(-p.1, g⁻¹)]).getLast? = some (-p.1, g⁻¹)
          rw [List.getLast?_concat]
        · let step : ℤˣ × H → HNNExtension H A B φ :=
            fun z ↦ HNNExtension.t ^ (z.1 : ℤ) * of z.2
          have hw₀_prod' : (w₀.toList.map step).prod = (of p.2)⁻¹ * w₀.prod φ := by
            change (w₀.toList.map fun z ↦ HNNExtension.t ^ (z.1 : ℤ) * of z.2).prod =
              (of p.2)⁻¹ * (of w₀.head *
                (w₀.toList.map fun z ↦ HNNExtension.t ^ (z.1 : ℤ) * of z.2).prod)
            rw [hw₀_head]
            group
          have hl_prod :
              (((p.1, p.2) :: w₀.toList ++ [(-p.1, g⁻¹)]).map step).prod =
                step (p.1, p.2) * (w₀.toList.map step).prod * step (-p.1, g⁻¹) := by
            simp only [List.cons_append, List.map_cons, List.map_append, List.map_nil,
              List.prod_cons, List.prod_append, List.prod_nil, mul_one, mul_assoc]
          change of g * (((p.1, p.2) :: w₀.toList ++ [(-p.1, g⁻¹)]).map step).prod = _
          rw [hl_prod, hw₀_prod', hw₀_prod]
          simp only [step, List.map_cons, List.prod_cons, Units.val_neg, zpow_neg, map_inv]
          group
  intro x hx
  have hcomm : x * of h * x⁻¹ = of h := by
    have hmul : of h * x = x * of h := Subgroup.mem_centralizer_iff.mp hx _ rfl
    rw [← hmul]
    group
  obtain ⟨w, hwx⟩ := exists_reducedWord_eq x
  rcases hnil : w.toList.eq_nil_or_concat with h0 | ⟨l, last, hl⟩
  · refine ⟨w.head, ?_⟩
    rw [← hwx, NormalWord.ReducedWord.prod, h0]
    simp
  · rw [List.concat_eq_append] at hl
    exfalso
    let l' : List (ℤˣ × H) := l ++ [(last.1, 1)]
    have hl'_ne : l' ≠ [] := by simp [l']
    have hl'_last : l'.getLast hl'_ne = (last.1, 1) := by simp [l']
    have hl'_ch : l'.IsChain (fun a b ↦ a.2 ∈ toSubgroup A B a.1 → a.1 = b.1) := by
      have hch := w.chain
      rw [hl, List.isChain_append] at hch
      refine List.isChain_append.mpr ⟨hch.1, List.isChain_singleton _, ?_⟩
      intro a ha b hb ham
      simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hb
      subst hb
      exact hch.2.2 a ha last (by simp) ham
    let h' : H := last.2 * h * last.2⁻¹
    have hh'_ne : h' ≠ 1 := by
      intro h1
      have : h = 1 := by
        calc
          h = last.2⁻¹ * h' * last.2 := by simp [h', mul_assoc]
          _ = last.2⁻¹ * 1 * last.2 := by rw [h1]
          _ = 1 := by group
      exact hh this
    have hh'_fin : IsOfFinOrder h' := (MulAut.conj last.2).toMonoidHom.isOfFinOrder htors
    have hh'_notMem : h' ∉ toSubgroup A B (l'.getLast hl'_ne).1 := by
      intro hmem
      rw [hl'_last] at hmem
      rcases Int.units_eq_one_or last.1 with hu | hu
      · rw [hu, toSubgroup_one] at hmem
        exact hh'_ne (hA h' hmem hh'_fin)
      · rw [hu, toSubgroup_neg_one] at hmem
        exact hh'_ne (hB h' hmem hh'_fin)
    obtain ⟨w_conj, _, _, _, hw_len, hw_prod⟩ :=
      hconj_word l' w.head hl'_ch hl'_ne (by rw [hl'_last]) h' hh'_notMem
    have hx_split : x = (of w.head * (l'.map fun z ↦ HNNExtension.t ^ (z.1 : ℤ) * of z.2).prod) *
        of last.2 := by
      rw [← hwx, NormalWord.ReducedWord.prod, hl]
      simp only [l', List.map_append, List.prod_append, List.map_cons, List.map_nil, List.prod_cons,
        List.prod_nil, mul_one, map_one]
      group
    have hw_eq_of : w_conj.prod φ = of h := by
      calc
        w_conj.prod φ =
            (of w.head * (l'.map fun z ↦ HNNExtension.t ^ (z.1 : ℤ) * of z.2).prod) * of h' *
            (of w.head * (l'.map fun z ↦ HNNExtension.t ^ (z.1 : ℤ) * of z.2).prod)⁻¹ := hw_prod
        _ = ((of w.head * (l'.map fun z ↦ HNNExtension.t ^ (z.1 : ℤ) * of z.2).prod) * of last.2) *
            of h *
            ((of w.head * (l'.map fun z ↦ HNNExtension.t ^ (z.1 : ℤ) * of z.2).prod) *
              of last.2)⁻¹ := by
              simp only [h', map_mul, map_inv]
              group
        _ = x * of h * x⁻¹ := by rw [← hx_split]
        _ = of h := hcomm
    have hnil_conj : w_conj.toList = [] :=
      ReducedWord.toList_eq_nil_of_mem_of_range φ w_conj (by rw [hw_eq_of]; exact ⟨h, rfl⟩)
    rw [hnil_conj] at hw_len
    simp only [List.length_nil, l', List.length_append, List.length_singleton] at hw_len
    omega

/-- If the base group `H` is torsion-free, then every HNN extension `HNNExtension H A B φ` is
torsion-free. -/
theorem eq_one_of_isOfFinOrder
    (hH : ∀ h : H, IsOfFinOrder h → h = 1)
    {x : HNNExtension H A B φ} (hx : IsOfFinOrder x) : x = 1 := by
  obtain ⟨h, hconj⟩ := exists_isConj_of_of_isOfFinOrder (φ := φ) hx
  obtain ⟨c, hc⟩ := isConj_iff.mp hconj
  have hof_fin : IsOfFinOrder (of h : HNNExtension H A B φ) := by
    rw [← hc]
    exact (MulAut.conj c).toMonoidHom.isOfFinOrder hx
  have hh_fin : IsOfFinOrder h := by
    rw [isOfFinOrder_iff_pow_eq_one] at hof_fin ⊢
    obtain ⟨n, hn, hpow⟩ := hof_fin
    refine ⟨n, hn, of_injective (φ := φ) ?_⟩
    rw [map_pow, map_one, hpow]
  have hh1 : h = 1 := hH h hh_fin
  rw [hh1, map_one] at hconj
  exact isConj_one_left.mp hconj

/-- If the associated subgroups `A` and `B` are torsion-free and every nonidentity torsion element
of the base group `H` has cyclic centralizer, then every nonidentity torsion element of
`HNNExtension H A B φ` has cyclic centralizer. -/
theorem isCyclic_centralizer_of_isOfFinOrder
    (hA : ∀ a : H, a ∈ A → IsOfFinOrder a → a = 1)
    (hB : ∀ b : H, b ∈ B → IsOfFinOrder b → b = 1)
    (hH : ∀ h : H, h ≠ 1 → IsOfFinOrder h → IsCyclic (Subgroup.centralizer ({h} : Set H)))
    {x : HNNExtension H A B φ} (hx : x ≠ 1) (htors : IsOfFinOrder x) :
    IsCyclic (Subgroup.centralizer ({x} : Set (HNNExtension H A B φ))) := by
  obtain ⟨h, hconj⟩ := exists_isConj_of_of_isOfFinOrder (φ := φ) htors
  obtain ⟨c, hc⟩ := isConj_iff.mp hconj
  have hh1 : h ≠ 1 := by
    rintro rfl
    rw [map_one] at hconj
    exact hx (isConj_one_left.mp hconj)
  have hof_fin : IsOfFinOrder (of h : HNNExtension H A B φ) := by
    rw [← hc]
    exact (MulAut.conj c).toMonoidHom.isOfFinOrder htors
  have hh_fin : IsOfFinOrder h := by
    rw [isOfFinOrder_iff_pow_eq_one] at hof_fin ⊢
    obtain ⟨n, hn, hpow⟩ := hof_fin
    refine ⟨n, hn, of_injective (φ := φ) ?_⟩
    rw [map_pow, map_one, hpow]
  have hcycH : IsCyclic (Subgroup.centralizer ({h} : Set H)) := hH h hh1 hh_fin
  let eConj : Subgroup.centralizer ({x} : Set (HNNExtension H A B φ)) ≃*
      Subgroup.centralizer ({of h} : Set (HNNExtension H A B φ)) :=
    { toFun := fun ⟨z, hz⟩ ↦ ⟨MulAut.conj c z, by
        rw [Subgroup.mem_centralizer_singleton_iff] at hz ⊢
        rw [← hc, MulAut.conj_apply]
        calc
          c * z * c⁻¹ * (c * x * c⁻¹) = c * (z * x) * c⁻¹ := by group
          _ = c * (x * z) * c⁻¹ := by rw [hz]
          _ = c * x * c⁻¹ * (c * z * c⁻¹) := by group⟩
      invFun := fun ⟨z, hz⟩ ↦ ⟨(MulAut.conj c).symm z, by
        rw [Subgroup.mem_centralizer_singleton_iff] at hz ⊢
        apply (MulAut.conj c).injective
        rw [map_mul, map_mul, (MulAut.conj c).apply_symm_apply]
        have hcx : MulAut.conj c x = of h := hc
        rw [hcx]
        exact hz⟩
      left_inv := fun ⟨z, _⟩ ↦ Subtype.ext ((MulAut.conj c).symm_apply_apply z)
      right_inv := fun ⟨z, _⟩ ↦ Subtype.ext ((MulAut.conj c).apply_symm_apply z)
      map_mul' := fun _ _ ↦ Subtype.ext (map_mul _ _ _) }
  let eOf : H ≃* (of : H →* HNNExtension H A B φ).range :=
    MonoidHom.ofInjective (of_injective (φ := φ))
  have hle := centralizer_of_le_range_of_of_isOfFinOrder (φ := φ) hA hB hh1 hh_fin
  let ψ : Subgroup.centralizer ({of h} : Set (HNNExtension H A B φ)) →*
      Subgroup.centralizer ({h} : Set H) :=
    { toFun := fun ⟨z, hz⟩ ↦ ⟨eOf.symm ⟨z, hle hz⟩, by
        have hz' : z * of h = of h * z := Subgroup.mem_centralizer_singleton_iff.mp hz
        rw [Subgroup.mem_centralizer_singleton_iff]
        apply of_injective (φ := φ)
        rw [map_mul, map_mul]
        have heq : of (eOf.symm ⟨z, hle hz⟩) = z :=
          congrArg Subtype.val (eOf.apply_symm_apply ⟨z, hle hz⟩)
        rw [heq, hz']⟩
      map_one' := by
        apply Subtype.ext
        apply of_injective (φ := φ)
        change of (eOf.symm ⟨1, hle (one_mem _)⟩) = of 1
        have h1 : of (eOf.symm ⟨1, hle (one_mem _)⟩) = 1 :=
          congrArg Subtype.val (eOf.apply_symm_apply ⟨1, hle (one_mem _)⟩)
        rw [h1, map_one]
      map_mul' := fun ⟨z₁, hz₁⟩ ⟨z₂, hz₂⟩ ↦ by
        apply Subtype.ext
        apply of_injective (φ := φ)
        change of (eOf.symm ⟨z₁ * z₂, hle (mul_mem hz₁ hz₂)⟩) =
          of (eOf.symm ⟨z₁, hle hz₁⟩ * eOf.symm ⟨z₂, hle hz₂⟩)
        rw [map_mul]
        have h1 : of (eOf.symm ⟨z₁, hle hz₁⟩) = z₁ :=
          congrArg Subtype.val (eOf.apply_symm_apply ⟨z₁, hle hz₁⟩)
        have h2 : of (eOf.symm ⟨z₂, hle hz₂⟩) = z₂ :=
          congrArg Subtype.val (eOf.apply_symm_apply ⟨z₂, hle hz₂⟩)
        have h12 : of (eOf.symm ⟨z₁ * z₂, hle (mul_mem hz₁ hz₂)⟩) = z₁ * z₂ :=
          congrArg Subtype.val (eOf.apply_symm_apply ⟨z₁ * z₂, hle (mul_mem hz₁ hz₂)⟩)
        rw [h1, h2, h12] }
  have hψ_inj : Function.Injective ψ := by
    rintro ⟨z₁, hz₁⟩ ⟨z₂, hz₂⟩ heq
    have hval : eOf.symm ⟨z₁, hle hz₁⟩ = eOf.symm ⟨z₂, hle hz₂⟩ := congrArg Subtype.val heq
    have h1 : of (eOf.symm ⟨z₁, hle hz₁⟩) = z₁ :=
      congrArg Subtype.val (eOf.apply_symm_apply ⟨z₁, hle hz₁⟩)
    have h2 : of (eOf.symm ⟨z₂, hle hz₂⟩) = z₂ :=
      congrArg Subtype.val (eOf.apply_symm_apply ⟨z₂, hle hz₂⟩)
    apply Subtype.ext
    change z₁ = z₂
    rw [← h1, ← h2, hval]
  exact isCyclic_of_injective (ψ.comp eConj.toMonoidHom) (hψ_inj.comp eConj.injective)

end HNNExtension

/-! ### 4. Presented group helpers -/

namespace PresentedGroup

/-- Conjugate relators generate the same normal closure, hence present canonically isomorphic
one-relator groups (preserving every generator). -/
def equivOfIsConjSingleton {α : Type*} {r₁ r₂ : FreeGroup α} (h : IsConj r₁ r₂) :
    PresentedGroup ({r₁} : Set (FreeGroup α)) ≃* PresentedGroup ({r₂} : Set (FreeGroup α)) :=
  PresentedGroup.equivOfNormalClosureEq <| by
    obtain ⟨c, hc⟩ := isConj_iff.mp h
    apply le_antisymm
    · refine Subgroup.normalClosure_le_normal ?_
      intro x hx
      rw [Set.mem_singleton_iff.mp hx]
      have hr₁ : r₁ = c⁻¹ * r₂ * c := by rw [← hc]; group
      rw [hr₁]
      exact Subgroup.normalClosure_normal.conj_mem' r₂ (Subgroup.subset_normalClosure rfl) c
    · refine Subgroup.normalClosure_le_normal ?_
      intro x hx
      rw [Set.mem_singleton_iff.mp hx, ← hc]
      exact Subgroup.normalClosure_normal.conj_mem r₁ (Subgroup.subset_normalClosure rfl) c

@[simp]
theorem equivOfIsConjSingleton_of {α : Type*} {r₁ r₂ : FreeGroup α} (h : IsConj r₁ r₂) (a : α) :
    equivOfIsConjSingleton h (PresentedGroup.of a) = PresentedGroup.of a :=
  PresentedGroup.equivOfNormalClosureEq_mk _ (FreeGroup.of a)

@[simp]
theorem equivOfIsConjSingleton_symm_of {α : Type*} {r₁ r₂ : FreeGroup α} (h : IsConj r₁ r₂)
    (a : α) :
    (equivOfIsConjSingleton h).symm (PresentedGroup.of a) = PresentedGroup.of a :=
  PresentedGroup.equivOfNormalClosureEq_symm_mk _ (FreeGroup.of a)

/-- Splitting a one-relator presentation along a predicate `P : α → Prop` containing all letters
of the relator `r` decomposes `PresentedGroup {r}` as the free product of the restricted
one-relator group `PresentedGroup {r₀}` and `FreeGroup {x // ¬ P x}`. -/
def equivCoprodFreeGroupOfSupport {α : Type u} (P : α → Prop) [DecidablePred P]
    {r₀ : FreeGroup {x : α // P x}} {r : FreeGroup α}
    (hr : FreeGroup.map Subtype.val r₀ = r) :
    PresentedGroup ({r} : Set (FreeGroup α)) ≃*
      (PresentedGroup ({r₀} : Set (FreeGroup {x : α // P x})) ∗ FreeGroup {x : α // ¬ P x}) := by
  let f : α →
      PresentedGroup ({r₀} : Set (FreeGroup {x : α // P x})) ∗ FreeGroup {x : α // ¬ P x} :=
    fun a ↦ if h : P a then Monoid.Coprod.inl (PresentedGroup.of ⟨a, h⟩)
            else Monoid.Coprod.inr (FreeGroup.of ⟨a, h⟩)
  have hf_comp : (FreeGroup.lift f).comp (FreeGroup.map (Subtype.val : {x : α // P x} → α)) =
      Monoid.Coprod.inl.comp (PresentedGroup.mk ({r₀} : Set (FreeGroup {x : α // P x}))) := by
    apply FreeGroup.ext_hom
    intro x
    simp [f, x.property, PresentedGroup.of]
  have hf_rel : ∀ w ∈ ({r} : Set (FreeGroup α)), FreeGroup.lift f w = 1 := by
    rintro _ rfl
    rw [← hr, ← MonoidHom.comp_apply, hf_comp, MonoidHom.comp_apply,
      PresentedGroup.one_of_mem rfl, map_one]
  let toFunHom : PresentedGroup ({r} : Set (FreeGroup α)) →*
      PresentedGroup ({r₀} : Set (FreeGroup {x : α // P x})) ∗ FreeGroup {x : α // ¬ P x} :=
    PresentedGroup.toGroup hf_rel
  let invLeft : PresentedGroup ({r₀} : Set (FreeGroup {x : α // P x})) →*
      PresentedGroup ({r} : Set (FreeGroup α)) :=
    PresentedGroup.map (FreeGroup.map Subtype.val) (by rintro _ rfl; exact hr)
  let invRight : FreeGroup {x : α // ¬ P x} →* PresentedGroup ({r} : Set (FreeGroup α)) :=
    FreeGroup.lift fun x ↦ PresentedGroup.of x.val
  let invFunHom :
      PresentedGroup ({r₀} : Set (FreeGroup {x : α // P x})) ∗ FreeGroup {x : α // ¬ P x} →*
        PresentedGroup ({r} : Set (FreeGroup α)) :=
    Monoid.Coprod.lift invLeft invRight
  refine MonoidHom.toMulEquiv toFunHom invFunHom ?_ ?_
  · apply PresentedGroup.ext
    intro a
    change invFunHom (toFunHom (PresentedGroup.of a)) = PresentedGroup.of a
    simp only [toFunHom, PresentedGroup.toGroup.of, f]
    split_ifs with ha
    · change invLeft (PresentedGroup.of ⟨a, ha⟩) = PresentedGroup.of a
      rfl
    · change invRight (FreeGroup.of ⟨a, ha⟩) = PresentedGroup.of a
      simp [invRight]
  · apply Monoid.Coprod.hom_ext
    · apply PresentedGroup.ext
      intro x
      change toFunHom (invLeft (PresentedGroup.of x)) = Monoid.Coprod.inl (PresentedGroup.of x)
      change toFunHom (PresentedGroup.of x.val) = _
      simp [toFunHom, f, x.property]
    · apply FreeGroup.ext_hom
      intro x
      change toFunHom (invRight (FreeGroup.of x)) = Monoid.Coprod.inr (FreeGroup.of x)
      simp [invRight, toFunHom, f, x.property]

@[simp]
theorem equivCoprodFreeGroupOfSupport_of_pos {α : Type u} (P : α → Prop) [DecidablePred P]
    {r₀ : FreeGroup {x : α // P x}} {r : FreeGroup α}
    (hr : FreeGroup.map Subtype.val r₀ = r) {a : α} (ha : P a) :
    equivCoprodFreeGroupOfSupport P hr (PresentedGroup.of a) =
      Monoid.Coprod.inl (PresentedGroup.of ⟨a, ha⟩) := by
  simp [equivCoprodFreeGroupOfSupport, ha]

@[simp]
theorem equivCoprodFreeGroupOfSupport_of_neg {α : Type u} (P : α → Prop) [DecidablePred P]
    {r₀ : FreeGroup {x : α // P x}} {r : FreeGroup α}
    (hr : FreeGroup.map Subtype.val r₀ = r) {a : α} (ha : ¬ P a) :
    equivCoprodFreeGroupOfSupport P hr (PresentedGroup.of a) =
      Monoid.Coprod.inr (FreeGroup.of ⟨a, ha⟩) := by
  simp [equivCoprodFreeGroupOfSupport, ha]

end PresentedGroup

namespace FreeGroup

/-- Pushing a list along an injective map `f : α → β` preserves `FreeGroup.IsReduced`. -/
theorem isReduced_map_prod_id {α β : Type*} {f : α → β} (hf : Function.Injective f)
    {L : List (α × Bool)} (hred : FreeGroup.IsReduced L) :
    FreeGroup.IsReduced (L.map (Prod.map f id)) := by
  induction L with
  | nil => simp [FreeGroup.IsReduced]
  | cons p L ih =>
    cases L with
    | nil => simp [FreeGroup.IsReduced]
    | cons q L' =>
      rw [List.map_cons, List.map_cons, FreeGroup.IsReduced, List.isChain_cons_cons]
      rw [FreeGroup.IsReduced, List.isChain_cons_cons] at hred
      refine ⟨fun h ↦ hred.1 (hf h), ?_⟩
      simpa [FreeGroup.IsReduced] using ih hred.2

/-- Pushing a list along an injective map `f : α → β` preserves `FreeGroup.IsCyclicallyReduced`. -/
theorem isCyclicallyReduced_map_prod_id {α β : Type*} {f : α → β} (hf : Function.Injective f)
    {L : List (α × Bool)} (hcr : FreeGroup.IsCyclicallyReduced L) :
    FreeGroup.IsCyclicallyReduced (L.map (Prod.map f id)) := by
  refine ⟨isReduced_map_prod_id hf hcr.1, ?_⟩
  cases L with
  | nil => simp
  | cons p L' =>
    intro u hu v hv hfst
    rw [List.map_cons, List.head?_cons, Option.mem_some_iff] at hv
    have hmem : (L'.cons p).map (Prod.map f id) ≠ [] := by simp
    rw [List.getLast?_eq_some_getLast hmem, Option.mem_some_iff] at hu
    have hlast := List.getLast_map (f := Prod.map f id) hmem
    rw [hu] at hlast
    rw [hlast, ← hv] at hfst ⊢
    exact hcr.2 _ (List.getLast?_eq_some_getLast (List.cons_ne_nil p L') ▸ rfl)
      _ rfl (hf hfst)

/-- For an injective map `f : α → β`,
`(FreeGroup.map f w).toWord = w.toWord.map (Prod.map f id)`. -/
theorem toWord_map_of_injective {α β : Type*} [DecidableEq α] [DecidableEq β]
    {f : α → β} (hf : Function.Injective f) (w : FreeGroup α) :
    (FreeGroup.map f w).toWord = w.toWord.map (Prod.map f id) := by
  have hmk : ∀ L : List (α × Bool),
      FreeGroup.map f (FreeGroup.mk L) = FreeGroup.mk (L.map (Prod.map f id)) := by
    intro L
    induction L with
    | nil => rfl
    | cons p L ih =>
      rcases p with ⟨a, b⟩
      rw [List.map_cons, Prod.map_apply, id_eq]
      have hc₁ : FreeGroup.mk ((a, b) :: L) =
          (if b then FreeGroup.of a else (FreeGroup.of a)⁻¹) * FreeGroup.mk L := by
        cases b <;> rfl
      have hc₂ : FreeGroup.mk ((f a, b) :: L.map (Prod.map f id)) =
          (if b then FreeGroup.of (f a) else (FreeGroup.of (f a))⁻¹) *
            FreeGroup.mk (L.map (Prod.map f id)) := by
        cases b <;> rfl
      rw [hc₁, hc₂, _root_.map_mul, ih]
      cases b <;> simp
  conv_lhs => rw [← FreeGroup.mk_toWord (x := w)]
  rw [hmk, FreeGroup.toWord_mk]
  exact (isReduced_map_prod_id hf FreeGroup.isReduced_toWord).reduce_eq

/-- For an equivalence `e : α ≃ β`, `(freeGroupCongr e w).toWord = w.toWord.map (Prod.map e id)`. -/
theorem toWord_freeGroupCongr {α β : Type*} [DecidableEq α] [DecidableEq β]
    (e : α ≃ β) (w : FreeGroup α) :
    (FreeGroup.freeGroupCongr e w).toWord = w.toWord.map (Prod.map e id) :=
  toWord_map_of_injective e.injective w

end FreeGroup

end
