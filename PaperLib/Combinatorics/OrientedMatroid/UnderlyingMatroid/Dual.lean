module

public import PaperLib.Combinatorics.OrientedMatroid.UnderlyingMatroid.Basic

import Mathlib.GroupTheory.Perm.Fin

/-!
# Orthogonal Duality for Chirotopes and Underlying Matroids

This module constructs the orthogonal dual chirotope `χ.dualFin` on `Fin n` and `χ.dual` on an
arbitrary finite ground type `E`, and proves that the underlying matroid of the dual chirotope
equals the matroid dual `(χ.toMatroid)✶`.

## Main declarations

- `OrientedMatroid.Chirotope.dualFin`: orthogonal dual chirotope on `Fin n` of rank `n - r`.
- `OrientedMatroid.Chirotope.dualFin_toMatroid`: equality `χ.dualFin.toMatroid = (χ.toMatroid)✶`.
- `OrientedMatroid.Chirotope.dual`: orthogonal dual chirotope on an arbitrary finite type `E` of
  rank `Fintype.card E - r`.
- `OrientedMatroid.Chirotope.dual_toMatroid`: equality `χ.dual.toMatroid = (χ.toMatroid)✶`.

## References

* Lamar Chidiac, Winfried Hochstättler, *Independent Hyperplanes in Oriented Paving Matroids*,
  arXiv:2101.12290 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace OrientedMatroid

namespace Chirotope

section DualHelpers

private lemma exists_perm_of_range_eq' {E : Type*} {r : ℕ} {f g : Fin r → E}
    (hf : Function.Injective f) (hg : Function.Injective g) (hr : Set.range f = Set.range g) :
    ∃ σ : Equiv.Perm (Fin r), g = f ∘ σ := by
  let ef := Equiv.ofInjective f hf
  let eg := Equiv.ofInjective g hg
  let σ : Equiv.Perm (Fin r) := eg.trans ((Set.equivOfEq hr.symm).trans ef.symm)
  refine ⟨σ, funext fun i ↦ ?_⟩
  have hmem : g i ∈ Set.range f := hr ▸ ⟨i, rfl⟩
  exact (congr_arg Subtype.val (ef.apply_symm_apply ⟨g i, hmem⟩)).symm

private lemma sign_units_ne_zero' {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    SignType.sign (Equiv.Perm.sign σ : ℤ) ≠ 0 :=
  sign_ne_zero.mpr (Units.ne_zero _)

private lemma sign_units_mul_self {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    SignType.sign (Equiv.Perm.sign σ : ℤ) * SignType.sign (Equiv.Perm.sign σ : ℤ) = 1 := by
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]

private lemma signType_mul_self_of_ne_zero {x : SignType} (hx : x ≠ 0) : x * x = 1 := by
  revert x hx; decide

private lemma exists_compl_tuple {r k n : ℕ} (hrk : r + k = n) {y : Fin k → Fin n}
    (hy : Function.Injective y) :
    ∃ x : Fin r → Fin n, Function.Injective x ∧ Disjoint (Set.range x) (Set.range y) := by
  let I : Finset (Fin n) := (Finset.univ.image y)ᶜ
  have hcard : I.card = r := by
    rw [Finset.card_compl, Finset.card_image_of_injective _ hy, Finset.card_univ,
      Fintype.card_fin, Fintype.card_fin]; omega
  refine ⟨I.orderEmbOfFin hcard, (I.orderEmbOfFin hcard).injective, ?_⟩
  rw [Set.disjoint_left]; rintro _ ⟨a, rfl⟩ ⟨b, hb⟩
  exact (Finset.mem_compl.mp (hb ▸ Finset.orderEmbOfFin_mem I hcard a))
    (Finset.mem_image_of_mem y (Finset.mem_univ b))

private lemma exists_compl_tuple_right {r k n : ℕ} (hrk : r + k = n) {x : Fin r → Fin n}
    (hx : Function.Injective x) :
    ∃ y : Fin k → Fin n, Function.Injective y ∧ Disjoint (Set.range x) (Set.range y) := by
  let I : Finset (Fin n) := (Finset.univ.image x)ᶜ
  have hcard : I.card = k := by
    rw [Finset.card_compl, Finset.card_image_of_injective _ hx, Finset.card_univ,
      Fintype.card_fin, Fintype.card_fin]; omega
  refine ⟨I.orderEmbOfFin hcard, (I.orderEmbOfFin hcard).injective, ?_⟩
  rw [Set.disjoint_left]; rintro _ ⟨a, rfl⟩ ⟨b, hb⟩
  exact (Finset.mem_compl.mp (hb ▸ Finset.orderEmbOfFin_mem I hcard b))
    (Finset.mem_image_of_mem x (Finset.mem_univ a))

private noncomputable def shufflePerm {r k n : ℕ} (hrk : r + k = n) {x : Fin r → Fin n}
    {y : Fin k → Fin n} (hx : Function.Injective x) (hy : Function.Injective y)
    (hd : Disjoint (Set.range x) (Set.range y)) : Equiv.Perm (Fin n) :=
  let sumInj : Function.Injective (Sum.elim x y) := by
    rintro (a | a) (b | b) hab
    · exact congr_arg Sum.inl (hx hab)
    · exact False.elim (Set.disjoint_left.mp hd ⟨a, rfl⟩ ⟨b, hab.symm⟩)
    · exact False.elim (Set.disjoint_right.mp hd ⟨a, rfl⟩ ⟨b, hab.symm⟩)
    · exact congr_arg Sum.inr (hy hab)
  let E : Fin r ⊕ Fin k ≃ Fin n := finSumFinEquiv.trans (finCongr hrk)
  Equiv.ofBijective ((Sum.elim x y) ∘ E.symm)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨sumInj.comp E.symm.injective, rfl⟩)

private lemma permSign_trans {n : ℕ} (σ τ : Equiv.Perm (Fin n)) :
    SignType.sign (Equiv.Perm.sign (σ.trans τ) : ℤ) =
      SignType.sign (Equiv.Perm.sign τ : ℤ) * SignType.sign (Equiv.Perm.sign σ : ℤ) := by
  simp [Equiv.Perm.sign_trans, sign_mul]

private lemma shufflePerm_comp_left {r k n : ℕ} (hrk : r + k = n) {x : Fin r → Fin n}
    {y : Fin k → Fin n} (hx : Function.Injective x) (hy : Function.Injective y)
    (hd : Disjoint (Set.range x) (Set.range y)) (τ : Equiv.Perm (Fin r)) :
    shufflePerm hrk (hx.comp τ.injective) hy (by simpa [Set.range_comp] using hd) =
      ((finSumFinEquiv.trans (finCongr hrk)).permCongr (Equiv.Perm.sumCongr τ 1)).trans
        (shufflePerm hrk hx hy hd) := by
  ext z
  have h1 : (finSumFinEquiv.trans (finCongr hrk)).symm
      (((finSumFinEquiv.trans (finCongr hrk)).permCongr (Equiv.Perm.sumCongr τ 1)) z) =
      Equiv.Perm.sumCongr τ 1 ((finSumFinEquiv.trans (finCongr hrk)).symm z) := by
    simp
  have hl : (shufflePerm hrk (hx.comp τ.injective) hy (by simpa [Set.range_comp] using hd)) z =
      (Sum.elim (x ∘ τ) y) ((finSumFinEquiv.trans (finCongr hrk)).symm z) := rfl
  have hr' : (((finSumFinEquiv.trans (finCongr hrk)).permCongr (Equiv.Perm.sumCongr τ 1)).trans
      (shufflePerm hrk hx hy hd)) z =
      (Sum.elim x y) ((finSumFinEquiv.trans (finCongr hrk)).symm
        (((finSumFinEquiv.trans (finCongr hrk)).permCongr (Equiv.Perm.sumCongr τ 1)) z)) := rfl
  rw [hl, hr', h1]
  cases (finSumFinEquiv.trans (finCongr hrk)).symm z <;> rfl

private lemma shufflePerm_comp_right {r k n : ℕ} (hrk : r + k = n) {x : Fin r → Fin n}
    {y : Fin k → Fin n} (hx : Function.Injective x) (hy : Function.Injective y)
    (hd : Disjoint (Set.range x) (Set.range y)) (σ : Equiv.Perm (Fin k)) :
    shufflePerm hrk hx (hy.comp σ.injective) (by simpa [Set.range_comp] using hd) =
      ((finSumFinEquiv.trans (finCongr hrk)).permCongr (Equiv.Perm.sumCongr 1 σ)).trans
        (shufflePerm hrk hx hy hd) := by
  ext z
  have h1 : (finSumFinEquiv.trans (finCongr hrk)).symm
      (((finSumFinEquiv.trans (finCongr hrk)).permCongr (Equiv.Perm.sumCongr 1 σ)) z) =
      Equiv.Perm.sumCongr 1 σ ((finSumFinEquiv.trans (finCongr hrk)).symm z) := by
    simp
  have hl : (shufflePerm hrk hx (hy.comp σ.injective) (by simpa [Set.range_comp] using hd)) z =
      (Sum.elim x (y ∘ σ)) ((finSumFinEquiv.trans (finCongr hrk)).symm z) := rfl
  have hr' : (((finSumFinEquiv.trans (finCongr hrk)).permCongr (Equiv.Perm.sumCongr 1 σ)).trans
      (shufflePerm hrk hx hy hd)) z =
      (Sum.elim x y) ((finSumFinEquiv.trans (finCongr hrk)).symm
        (((finSumFinEquiv.trans (finCongr hrk)).permCongr (Equiv.Perm.sumCongr 1 σ)) z)) := rfl
  rw [hl, hr', h1]
  cases (finSumFinEquiv.trans (finCongr hrk)).symm z <;> rfl

private lemma shufflePerm_swap {r k n : ℕ} (hrk : r + k = n) {x : Fin r → Fin n}
    {y : Fin k → Fin n} (hx : Function.Injective x) (hy : Function.Injective y)
    (hd : Disjoint (Set.range x) (Set.range y)) (i : Fin r) (j : Fin k) :
    let E := finSumFinEquiv.trans (finCongr hrk)
    let x' := Function.update x i (y j)
    let y' := Function.update y j (x i)
    ∃ (hx' : Function.Injective x') (hy' : Function.Injective y')
      (hd' : Disjoint (Set.range x') (Set.range y')),
      shufflePerm hrk hx' hy' hd' =
        (Equiv.swap (E (Sum.inl i)) (E (Sum.inr j))).trans (shufflePerm hrk hx hy hd) := by
  intro E x' y'
  have hyj_not_x : y j ∉ Set.range x := fun ⟨i', hi'⟩ ↦
    Set.disjoint_left.mp hd ⟨i', hi'⟩ ⟨j, rfl⟩
  have hxi_not_y : x i ∉ Set.range y := fun ⟨j', hj'⟩ ↦
    Set.disjoint_left.mp hd ⟨i, rfl⟩ ⟨j', hj'⟩
  have hx' : Function.Injective x' := fun a b hab ↦ by
    by_cases ha : a = i <;> by_cases hb : b = i
    · exact ha.trans hb.symm
    · subst ha; exfalso; exact hyj_not_x ⟨b, by simpa [x', Function.update_of_ne hb] using hab.symm⟩
    · subst hb; exfalso; exact hyj_not_x ⟨a, by simpa [x', Function.update_of_ne ha] using hab⟩
    · exact hx (by simpa [x', Function.update_of_ne ha, Function.update_of_ne hb] using hab)
  have hy' : Function.Injective y' := fun a b hab ↦ by
    by_cases ha : a = j <;> by_cases hb : b = j
    · exact ha.trans hb.symm
    · subst ha; exfalso; exact hxi_not_y ⟨b, by simpa [y', Function.update_of_ne hb] using hab.symm⟩
    · subst hb; exfalso; exact hxi_not_y ⟨a, by simpa [y', Function.update_of_ne ha] using hab⟩
    · exact hy (by simpa [y', Function.update_of_ne ha, Function.update_of_ne hb] using hab)
  have hd' : Disjoint (Set.range x') (Set.range y') := by
    rw [Set.disjoint_left]; rintro z ⟨a, rfl⟩ ⟨b, hab⟩
    by_cases ha : a = i <;> by_cases hb : b = j
    · simp only [ha, hb, x', y', Function.update_self] at hab
      exact Set.disjoint_left.mp hd ⟨i, rfl⟩ ⟨j, hab.symm⟩
    · simp only [ha, x', Function.update_self, y', Function.update_of_ne hb] at hab
      exact hb (hy hab.symm).symm
    · simp only [hb, x', Function.update_of_ne ha, y', Function.update_self] at hab
      exact ha (hx hab.symm)
    · simp only [x', Function.update_of_ne ha, y', Function.update_of_ne hb] at hab
      exact Set.disjoint_left.mp hd ⟨a, rfl⟩ ⟨b, hab⟩
  refine ⟨hx', hy', hd', ?_⟩
  ext z
  have hl : (shufflePerm hrk hx' hy' hd') z = (Sum.elim x' y') (E.symm z) := rfl
  have hr' : ((Equiv.swap (E (Sum.inl i)) (E (Sum.inr j))).trans
      (shufflePerm hrk hx hy hd)) z =
      (Sum.elim x y) (E.symm ((Equiv.swap (E (Sum.inl i)) (E (Sum.inr j))) z)) := rfl
  rw [hl, hr']
  by_cases hz1 : z = E (Sum.inl i)
  · subst hz1; rw [E.symm_apply_apply, Equiv.swap_apply_left, E.symm_apply_apply]
    simp only [Sum.elim_inl, Sum.elim_inr, x']
    exact congr_arg Fin.val (Function.update_self i (y j) x)
  · by_cases hz2 : z = E (Sum.inr j)
    · subst hz2; rw [E.symm_apply_apply, Equiv.swap_apply_right, E.symm_apply_apply]
      simp only [Sum.elim_inr, Sum.elim_inl, y']
      exact congr_arg Fin.val (Function.update_self j (x i) y)
    · rw [Equiv.swap_apply_of_ne_of_ne hz1 hz2]
      rcases hs : E.symm z with a | b
      · have ha : a ≠ i := fun h ↦ hz1 (E.symm.injective (by rw [hs, E.symm_apply_apply, h]))
        simp only [Sum.elim_inl, x']
        exact congr_arg Fin.val (Function.update_of_ne ha (y j) x)
      · have hb : b ≠ j := fun h ↦ hz2 (E.symm.injective (by rw [hs, E.symm_apply_apply, h]))
        simp only [Sum.elim_inr, y']
        exact congr_arg Fin.val (Function.update_of_ne hb (x i) y)

private lemma range_eq_compl_of_disjoint {r k n : ℕ} (hrk : r + k = n) {x : Fin r → Fin n}
    {y : Fin k → Fin n} (hx : Function.Injective x) (hy : Function.Injective y)
    (hd : Disjoint (Set.range x) (Set.range y)) :
    Set.range x = (Set.range y)ᶜ := by
  have hsub : Finset.univ.image x ⊆ (Finset.univ.image y)ᶜ := by
    intro a ha; obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp ha
    rw [Finset.mem_compl, Finset.mem_image]; rintro ⟨j, -, hj⟩
    exact Set.disjoint_left.mp hd ⟨i, rfl⟩ ⟨j, hj⟩
  have hcard : (Finset.univ.image x).card = ((Finset.univ.image y)ᶜ).card := by
    rw [Finset.card_image_of_injective _ hx, Finset.card_compl,
      Finset.card_image_of_injective _ hy, Finset.card_univ, Finset.card_univ,
      Fintype.card_fin, Fintype.card_fin, Fintype.card_fin]; omega
  ext a; simpa using congr_arg (a ∈ ·) (Finset.eq_of_subset_of_card_le hsub hcard.ge)

private lemma dualFin_sum_eval_eq_of_disjoint {n r : ℕ} (χ : Chirotope (Fin n) r)
    {x₀ x : Fin r → Fin n} {y : Fin (n - r) → Fin n}
    (hx₀ : Function.Injective x₀) (hx : Function.Injective x) (hy : Function.Injective y)
    (hd₀ : Disjoint (Set.range x₀) (Set.range y)) (hd : Disjoint (Set.range x) (Set.range y)) :
    SignType.sign (Equiv.Perm.sign (shufflePerm (by
        have hrn : r ≤ n := by simpa using χ.rank_le_card
        omega : r + (n - r) = n) hx hy hd) : ℤ) * χ x =
      SignType.sign (Equiv.Perm.sign (shufflePerm (by
        have hrn : r ≤ n := by simpa using χ.rank_le_card
        omega : r + (n - r) = n) hx₀ hy hd₀) : ℤ) * χ x₀ := by
  have hrn : r ≤ n := by simpa using χ.rank_le_card
  have hrange : Set.range x₀ = Set.range x :=
    (range_eq_compl_of_disjoint (by omega : r + (n - r) = n) hx₀ hy hd₀).trans
      (range_eq_compl_of_disjoint (by omega : r + (n - r) = n) hx hy hd).symm
  obtain ⟨τ, rfl⟩ := exists_perm_of_range_eq' hx₀ hx hrange
  have hperm := shufflePerm_comp_left (by omega : r + (n - r) = n) hx₀ hy hd₀ τ
  have hs_τ : SignType.sign (Equiv.Perm.sign ((finSumFinEquiv.trans (finCongr
      (by omega : r + (n - r) = n))).permCongr (Equiv.Perm.sumCongr τ 1)) : ℤ) =
      SignType.sign (Equiv.Perm.sign τ : ℤ) := by simp
  rw [hperm, permSign_trans, hs_τ, χ.alternating τ x₀]
  have hs_sq := sign_units_mul_self τ
  calc
    (SignType.sign (Equiv.Perm.sign (shufflePerm _ hx₀ hy hd₀) : ℤ) *
        SignType.sign (Equiv.Perm.sign τ : ℤ)) *
        (SignType.sign (Equiv.Perm.sign τ : ℤ) * χ x₀)
      = (SignType.sign (Equiv.Perm.sign τ : ℤ) * SignType.sign (Equiv.Perm.sign τ : ℤ)) *
          (SignType.sign (Equiv.Perm.sign (shufflePerm _ hx₀ hy hd₀) : ℤ) * χ x₀) := by ac_rfl
    _ = SignType.sign (Equiv.Perm.sign (shufflePerm _ hx₀ hy hd₀) : ℤ) * χ x₀ := by
        rw [hs_sq, one_mul]

private def emb4Join {r k n : ℕ} (hr : 2 ≤ r) (hk : 2 ≤ k) (hrk : r + k = n) : Fin 4 ↪ Fin n where
  toFun := fun
    | 0 => ⟨0, by omega⟩ | 1 => ⟨1, by omega⟩
    | 2 => ⟨r, by omega⟩ | 3 => ⟨r + 1, by omega⟩
  inj' := fun a b h ↦ by
    fin_cases a <;> fin_cases b <;> simp [Fin.ext_iff] at h ⊢ <;> omega

private lemma prependTwo_val_ge {α : Type*} {r : ℕ} (hr : 2 ≤ r) (u v : α)
    (δ : Fin (r - 2) → α) (p : Fin r) (h : 2 ≤ p.val) :
    prependTwo u v δ p = δ ⟨p.val - 2, by omega⟩ := by
  have hp : p = ⟨(⟨p.val - 2, by omega⟩ : Fin (r - 2)).val + 2, by simp; omega⟩ :=
    Fin.ext (by simp; omega)
  conv_lhs => rw [hp, prependTwo_add_two hr]

private lemma prependTwo_inj_of {r n : ℕ} (hr : 2 ≤ r) {u v : Fin n} (huv : u ≠ v)
    {δ : Fin (r - 2) → Fin n} (hδ : Function.Injective δ)
    (hδu : ∀ i, δ i ≠ u) (hδv : ∀ i, δ i ≠ v) :
    Function.Injective (prependTwo u v δ) := fun p₁ p₂ hp ↦ by
  have h0 : ∀ p : Fin r, p.val = 0 → prependTwo u v δ p = u := fun p h ↦ by
    rw [show p = ⟨0, by omega⟩ from Fin.ext h, prependTwo_zero hr]
  have h1 : ∀ p : Fin r, p.val = 1 → prependTwo u v δ p = v := fun p h ↦ by
    rw [show p = ⟨1, by omega⟩ from Fin.ext h, prependTwo_one hr]
  by_cases hp10 : p₁.val = 0 <;> by_cases hp20 : p₂.val = 0
  · exact Fin.ext (hp10.trans hp20.symm)
  · by_cases hp21 : p₂.val = 1
    · rw [h0 p₁ hp10, h1 p₂ hp21] at hp; exact absurd hp huv
    · rw [h0 p₁ hp10, prependTwo_val_ge hr u v δ p₂ (by omega)] at hp
      exact absurd hp.symm (hδu _)
  · by_cases hp11 : p₁.val = 1
    · rw [h1 p₁ hp11, h0 p₂ hp20] at hp; exact absurd hp.symm huv
    · rw [prependTwo_val_ge hr u v δ p₁ (by omega), h0 p₂ hp20] at hp
      exact absurd hp (hδu _)
  · by_cases hp11 : p₁.val = 1 <;> by_cases hp21 : p₂.val = 1
    · exact Fin.ext (hp11.trans hp21.symm)
    · rw [h1 p₁ hp11, prependTwo_val_ge hr u v δ p₂ (by omega)] at hp
      exact absurd hp.symm (hδv _)
    · rw [prependTwo_val_ge hr u v δ p₁ (by omega), h1 p₂ hp21] at hp
      exact absurd hp (hδv _)
    · have hp1 : 2 ≤ p₁.val := by omega
      have hp2 : 2 ≤ p₂.val := by omega
      rw [prependTwo_val_ge hr u v δ p₁ hp1, prependTwo_val_ge hr u v δ p₂ hp2] at hp
      have hv := congr_arg Fin.val (hδ hp)
      simp only at hv
      exact Fin.ext (by omega)

private lemma shufflePerm_four_perm {r k n : ℕ} (hr : 2 ≤ r) (hk : 2 ≤ k) (hrk : r + k = n)
    {a b c d : Fin n} (habcd : Function.Injective ![a, b, c, d])
    {δ : Fin (r - 2) → Fin n} {γ : Fin (k - 2) → Fin n}
    (hδ : Function.Injective δ) (hγ : Function.Injective γ)
    (hδγ : Disjoint (Set.range δ) (Set.range γ))
    (hδq : ∀ i x, δ i ≠ ![a, b, c, d] x) (hγq : ∀ j x, γ j ≠ ![a, b, c, d] x)
    (σ₄ : Equiv.Perm (Fin 4)) :
    let u := ![a, b, c, d] ∘ σ₄
    let x₀ := prependTwo a b δ
    let y₀ := prependTwo c d γ
    let x := prependTwo (u 0) (u 1) δ
    let y := prependTwo (u 2) (u 3) γ
    ∃ (hx₀ : Function.Injective x₀) (hy₀ : Function.Injective y₀)
      (hd₀ : Disjoint (Set.range x₀) (Set.range y₀))
      (hx : Function.Injective x) (hy : Function.Injective y)
      (hd : Disjoint (Set.range x) (Set.range y)),
      SignType.sign (Equiv.Perm.sign (shufflePerm hrk hx hy hd) : ℤ) =
        SignType.sign (Equiv.Perm.sign σ₄ : ℤ) *
          SignType.sign (Equiv.Perm.sign (shufflePerm hrk hx₀ hy₀ hd₀) : ℤ) := by
  intro u x₀ y₀ x y
  have hmk : ∀ (τ : Equiv.Perm (Fin 4)),
      let w := ![a, b, c, d] ∘ τ
      Function.Injective (prependTwo (w 0) (w 1) δ) ∧
        Function.Injective (prependTwo (w 2) (w 3) γ) ∧
        Disjoint (Set.range (prependTwo (w 0) (w 1) δ)) (Set.range (prependTwo (w 2) (w 3) γ)) := by
    intro τ w
    refine ⟨prependTwo_inj_of hr (fun h ↦ absurd (τ.injective (habcd h)) (by decide)) hδ
        (fun i ↦ hδq i _) (fun i ↦ hδq i _),
      prependTwo_inj_of hk (fun h ↦ absurd (τ.injective (habcd h)) (by decide)) hγ
        (fun j ↦ hγq j _) (fun j ↦ hγq j _), ?_⟩
    rw [Set.disjoint_left]; rintro z ⟨p₁, rfl⟩ ⟨p₂, hp2⟩
    by_cases hp10 : p₁.val = 0
    · rw [show p₁ = ⟨0, by omega⟩ from Fin.ext hp10, prependTwo_zero hr] at hp2
      by_cases hp20 : p₂.val = 0
      · rw [show p₂ = ⟨0, by omega⟩ from Fin.ext hp20, prependTwo_zero hk] at hp2
        exact absurd (τ.injective (habcd hp2.symm)) (by decide)
      · by_cases hp21 : p₂.val = 1
        · rw [show p₂ = ⟨1, by omega⟩ from Fin.ext hp21, prependTwo_one hk] at hp2
          exact absurd (τ.injective (habcd hp2.symm)) (by decide)
        · rw [prependTwo_val_ge hk (w 2) (w 3) γ p₂ (by omega)] at hp2
          exact hγq _ _ hp2
    · by_cases hp11 : p₁.val = 1
      · rw [show p₁ = ⟨1, by omega⟩ from Fin.ext hp11, prependTwo_one hr] at hp2
        by_cases hp20 : p₂.val = 0
        · rw [show p₂ = ⟨0, by omega⟩ from Fin.ext hp20, prependTwo_zero hk] at hp2
          exact absurd (τ.injective (habcd hp2.symm)) (by decide)
        · by_cases hp21 : p₂.val = 1
          · rw [show p₂ = ⟨1, by omega⟩ from Fin.ext hp21, prependTwo_one hk] at hp2
            exact absurd (τ.injective (habcd hp2.symm)) (by decide)
          · rw [prependTwo_val_ge hk (w 2) (w 3) γ p₂ (by omega)] at hp2
            exact hγq _ _ hp2
      · rw [prependTwo_val_ge hr (w 0) (w 1) δ p₁ (by omega)] at hp2
        by_cases hp20 : p₂.val = 0
        · rw [show p₂ = ⟨0, by omega⟩ from Fin.ext hp20, prependTwo_zero hk] at hp2
          exact hδq _ _ hp2.symm
        · by_cases hp21 : p₂.val = 1
          · rw [show p₂ = ⟨1, by omega⟩ from Fin.ext hp21, prependTwo_one hk] at hp2
            exact hδq _ _ hp2.symm
          · rw [prependTwo_val_ge hk (w 2) (w 3) γ p₂ (by omega)] at hp2
            exact Set.disjoint_left.mp hδγ ⟨_, rfl⟩ ⟨_, hp2⟩
  obtain ⟨hx₀, hy₀, hd₀⟩ := hmk 1
  obtain ⟨hx, hy, hd⟩ := hmk σ₄
  refine ⟨hx₀, hy₀, hd₀, hx, hy, hd, ?_⟩
  let E := finSumFinEquiv.trans (finCongr hrk)
  let emb := emb4Join hr hk hrk
  let τ : Equiv.Perm (Fin n) := σ₄.viaFintypeEmbedding emb
  have hperm : shufflePerm hrk hx hy hd = τ.trans (shufflePerm hrk hx₀ hy₀ hd₀) := by
    ext z
    have hl : (shufflePerm hrk hx hy hd) z = (Sum.elim x y) (E.symm z) := rfl
    have hr' : (τ.trans (shufflePerm hrk hx₀ hy₀ hd₀)) z = (Sum.elim x₀ y₀) (E.symm (τ z)) := rfl
    rw [hl, hr']
    by_cases hz : z ∈ Set.range emb
    · obtain ⟨q, rfl⟩ := hz
      rw [Equiv.Perm.viaFintypeEmbedding_apply_image σ₄ emb q]
      have he0 : emb 0 = ⟨0, by omega⟩ := rfl
      have he1 : emb 1 = ⟨1, by omega⟩ := rfl
      have he2 : emb 2 = ⟨r, by omega⟩ := rfl
      have he3 : emb 3 = ⟨r + 1, by omega⟩ := rfl
      have hE : ∀ (w : Fin 4 → Fin n) q',
          (Sum.elim (prependTwo (w 0) (w 1) δ) (prependTwo (w 2) (w 3) γ)) (E.symm (emb q')) =
            w q' := fun w q' ↦ by
        fin_cases q'
        · have heq : E.symm (emb 0) = Sum.inl ⟨0, by omega⟩ := by
            apply E.injective; rw [E.apply_symm_apply, he0]; apply Fin.ext; simp [E]
          change Sum.elim (prependTwo (w 0) (w 1) δ) (prependTwo (w 2) (w 3) γ)
            (E.symm (emb 0)) = w 0
          rw [heq]; simp [prependTwo_zero hr]
        · have heq : E.symm (emb 1) = Sum.inl ⟨1, by omega⟩ := by
            apply E.injective; rw [E.apply_symm_apply, he1]; apply Fin.ext; simp [E]
          change Sum.elim (prependTwo (w 0) (w 1) δ) (prependTwo (w 2) (w 3) γ)
            (E.symm (emb 1)) = w 1
          rw [heq]; simp [prependTwo_one hr]
        · have heq : E.symm (emb 2) = Sum.inr ⟨0, by omega⟩ := by
            apply E.injective; rw [E.apply_symm_apply, he2]; apply Fin.ext; simp [E]
          change Sum.elim (prependTwo (w 0) (w 1) δ) (prependTwo (w 2) (w 3) γ)
            (E.symm (emb 2)) = w 2
          rw [heq]; simp [prependTwo_zero hk]
        · have heq : E.symm (emb 3) = Sum.inr ⟨1, by omega⟩ := by
            apply E.injective; rw [E.apply_symm_apply, he3]; apply Fin.ext; simp [E]
          change Sum.elim (prependTwo (w 0) (w 1) δ) (prependTwo (w 2) (w 3) γ)
            (E.symm (emb 3)) = w 3
          rw [heq]; simp [prependTwo_one hk]
      have h1 := hE u q
      have h2 := hE ![a, b, c, d] (σ₄ q)
      simpa [x, y, x₀, y₀, u] using congr_arg Fin.val (h1.trans h2.symm)
    · rw [Equiv.Perm.viaFintypeEmbedding_apply_notMem_range σ₄ emb hz]
      have he0 : emb 0 = ⟨0, by omega⟩ := rfl
      have he1 : emb 1 = ⟨1, by omega⟩ := rfl
      have he2 : emb 2 = ⟨r, by omega⟩ := rfl
      have he3 : emb 3 = ⟨r + 1, by omega⟩ := rfl
      rcases hs : E.symm z with p | p
      · have hp2 : 2 ≤ p.val := by
          by_contra hlt; have hlt' : p.val < 2 := Nat.lt_of_not_le hlt
          interval_cases hp : p.val
          · apply hz; refine ⟨0, E.symm.injective ?_⟩
            rw [hs]; apply E.injective; rw [E.apply_symm_apply, he0]; apply Fin.ext; simp [E, hp]
          · apply hz; refine ⟨1, E.symm.injective ?_⟩
            rw [hs]; apply E.injective; rw [E.apply_symm_apply, he1]; apply Fin.ext; simp [E, hp]
        let s : Fin (r - 2) := ⟨p.val - 2, by omega⟩
        have hps : p = ⟨s.val + 2, by simp [s]; omega⟩ := Fin.ext (by simp [s]; omega)
        simp [x, x₀, hps, prependTwo_add_two hr]
      · have hp2 : 2 ≤ p.val := by
          by_contra hlt; have hlt' : p.val < 2 := Nat.lt_of_not_le hlt
          interval_cases hp : p.val
          · apply hz; refine ⟨2, E.symm.injective ?_⟩
            rw [hs]; apply E.injective; rw [E.apply_symm_apply, he2]; apply Fin.ext
            simp [E, Fin.val_natAdd, hp]
          · apply hz; refine ⟨3, E.symm.injective ?_⟩
            rw [hs]; apply E.injective; rw [E.apply_symm_apply, he3]; apply Fin.ext
            simp [E, Fin.val_natAdd, hp]
        let s : Fin (k - 2) := ⟨p.val - 2, by omega⟩
        have hps : p = ⟨s.val + 2, by simp [s]; omega⟩ := Fin.ext (by simp [s]; omega)
        simp [y, y₀, hps, prependTwo_add_two hk]
  rw [hperm, permSign_trans, mul_comm (SignType.sign (Equiv.Perm.sign σ₄ : ℤ))]
  simp [τ, Equiv.Perm.viaFintypeEmbedding_sign]

private noncomputable def perm4Of {a b c d : Fin 4} (habcd : ![a, b, c, d].Injective) :
    Equiv.Perm (Fin 4) :=
  Equiv.ofBijective ![a, b, c, d] ((Fintype.bijective_iff_injective_and_card _).mpr ⟨habcd, rfl⟩)

private lemma perm4Of_sign_patterns :
    SignType.sign (Equiv.Perm.sign (perm4Of (a := 1) (b := 2) (c := 0) (d := 3) (by decide)) : ℤ) =
      1 ∧
    SignType.sign (Equiv.Perm.sign (perm4Of (a := 0) (b := 3) (c := 1) (d := 2) (by decide)) : ℤ) =
      1 ∧
    SignType.sign (Equiv.Perm.sign (perm4Of (a := 2) (b := 3) (c := 0) (d := 1) (by decide)) : ℤ) =
      1 ∧
    SignType.sign (Equiv.Perm.sign (perm4Of (a := 0) (b := 1) (c := 2) (d := 3) (by decide)) : ℤ) =
      1 ∧
    SignType.sign (Equiv.Perm.sign (perm4Of (a := 1) (b := 3) (c := 0) (d := 2) (by decide)) : ℤ) =
      -1 ∧
    SignType.sign (Equiv.Perm.sign (perm4Of (a := 0) (b := 2) (c := 1) (d := 3) (by decide)) : ℤ) =
      -1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [perm4Of] <;> decide

private noncomputable def dualFinFun {n r : ℕ} (χ : Chirotope (Fin n) r)
    (y : Fin (n - r) → Fin n) : SignType :=
  @dite SignType (Function.Injective y) (Classical.propDecidable _)
    (fun hy ↦
      let I : Finset (Fin n) := (Finset.univ.image y)ᶜ
      have hrn : r ≤ n := by simpa using χ.rank_le_card
      have hcard : I.card = r := by
        rw [Finset.card_compl, Finset.card_image_of_injective _ hy, Finset.card_univ,
          Fintype.card_fin, Fintype.card_fin]; omega
      let x : Fin r → Fin n := I.orderEmbOfFin hcard
      have hx : Function.Injective x := (I.orderEmbOfFin hcard).injective
      have hd : Disjoint (Set.range x) (Set.range y) := by
        rw [Set.disjoint_left]; rintro _ ⟨a, rfl⟩ ⟨b, hb⟩
        exact (Finset.mem_compl.mp (hb ▸ Finset.orderEmbOfFin_mem I hcard a))
          (Finset.mem_image_of_mem y (Finset.mem_univ b))
      SignType.sign (Equiv.Perm.sign
        (shufflePerm (by omega : r + (n - r) = n) hx hy hd) : ℤ) * χ x)
    (fun _ ↦ 0)

private lemma dualFinFun_eq_of_disjoint {n r : ℕ} (χ : Chirotope (Fin n) r)
    {x : Fin r → Fin n} {y : Fin (n - r) → Fin n} (hx : Function.Injective x)
    (hy : Function.Injective y) (hd : Disjoint (Set.range x) (Set.range y)) :
    dualFinFun χ y =
      SignType.sign (Equiv.Perm.sign
        (shufflePerm (by
          have hrn : r ≤ n := by simpa using χ.rank_le_card
          omega : r + (n - r) = n) hx hy hd) : ℤ) * χ x := by
  dsimp only [dualFinFun]
  split_ifs
  exact (dualFin_sum_eval_eq_of_disjoint χ _ hx hy _ hd).symm

private lemma dualFinFun_alternating {n r : ℕ} (χ : Chirotope (Fin n) r)
    (σ : Equiv.Perm (Fin (n - r))) (y : Fin (n - r) → Fin n) :
    dualFinFun χ (y ∘ σ) = SignType.sign (Equiv.Perm.sign σ : ℤ) * dualFinFun χ y := by
  by_cases hy : Function.Injective y
  · have hrn : r ≤ n := by simpa using χ.rank_le_card
    obtain ⟨x, hx, hd⟩ := exists_compl_tuple (by omega : r + (n - r) = n) hy
    have hd' : Disjoint (Set.range x) (Set.range (y ∘ σ)) := by simpa [Set.range_comp] using hd
    rw [dualFinFun_eq_of_disjoint χ hx hy hd,
      dualFinFun_eq_of_disjoint χ hx (hy.comp σ.injective) hd']
    have hperm := shufflePerm_comp_right (by omega : r + (n - r) = n) hx hy hd σ
    have hs : SignType.sign (Equiv.Perm.sign ((finSumFinEquiv.trans
        (finCongr (by omega : r + (n - r) = n))).permCongr (Equiv.Perm.sumCongr 1 σ)) : ℤ) =
        SignType.sign (Equiv.Perm.sign σ : ℤ) := by simp
    rw [hperm, permSign_trans, hs]
    ac_rfl
  · have hyσ : ¬ Function.Injective (y ∘ σ) := fun h ↦
      hy fun a b hab ↦ σ.symm.injective (h (by simp [hab]))
    dsimp only [dualFinFun]
    rw [dite_eq_right_of_eq_false (eq_false hy), dite_eq_right_of_eq_false (eq_false hyσ), mul_zero]

private lemma dualFinFun_exchange {n r : ℕ} (χ : Chirotope (Fin n) r)
    (y₁ y₂ : Fin (n - r) → Fin n) (j₀ : Fin (n - r))
    (hy₁₂ : dualFinFun χ y₁ * dualFinFun χ y₂ ≠ 0) :
    ∃ l : Fin (n - r), 0 < dualFinFun χ y₁ * dualFinFun χ y₂ *
      dualFinFun χ (Function.update y₁ j₀ (y₂ l)) *
      dualFinFun χ (Function.update y₂ l (y₁ j₀)) := by
  have hy₁_ne : dualFinFun χ y₁ ≠ 0 := left_ne_zero_of_mul hy₁₂
  have hy₂_ne : dualFinFun χ y₂ ≠ 0 := right_ne_zero_of_mul hy₁₂
  have hy₁ : Function.Injective y₁ := by
    by_contra hnot; apply hy₁_ne; dsimp only [dualFinFun]
    exact dite_eq_right_of_eq_false (eq_false hnot)
  have hy₂ : Function.Injective y₂ := by
    by_contra hnot; apply hy₂_ne; dsimp only [dualFinFun]
    exact dite_eq_right_of_eq_false (eq_false hnot)
  by_cases he : y₁ j₀ ∈ Set.range y₂
  · obtain ⟨l, hl⟩ := he
    refine ⟨l, ?_⟩
    rw [hl, Function.update_eq_self, ← hl, Function.update_eq_self]
    calc
      dualFinFun χ y₁ * dualFinFun χ y₂ * dualFinFun χ y₁ * dualFinFun χ y₂
        = (dualFinFun χ y₁ * dualFinFun χ y₁) * (dualFinFun χ y₂ * dualFinFun χ y₂) := by ac_rfl
      _ = 1 := by
        rw [signType_mul_self_of_ne_zero hy₁_ne, signType_mul_self_of_ne_zero hy₂_ne, one_mul]
      _ > 0 := by decide
  · have hrn : r ≤ n := by simpa using χ.rank_le_card
    obtain ⟨x₁, hx₁, hd₁⟩ := exists_compl_tuple (by omega : r + (n - r) = n) hy₁
    obtain ⟨x₂, hx₂, hd₂⟩ := exists_compl_tuple (by omega : r + (n - r) = n) hy₂
    have he_rng2 : y₁ j₀ ∈ Set.range x₂ := by
      rw [range_eq_compl_of_disjoint (by omega : r + (n - r) = n) hx₂ hy₂ hd₂]; exact he
    obtain ⟨i₀, hi₀⟩ := he_rng2
    rw [dualFinFun_eq_of_disjoint χ hx₁ hy₁ hd₁] at hy₁_ne
    rw [dualFinFun_eq_of_disjoint χ hx₂ hy₂ hd₂] at hy₂_ne
    have hx₂₁ : χ x₂ * χ x₁ ≠ 0 := mul_ne_zero (right_ne_zero_of_mul hy₂_ne)
      (right_ne_zero_of_mul hy₁_ne)
    obtain ⟨m, hm⟩ := χ.grassmannPlucker_exchange x₂ x₁ i₀ hx₂₁
    have hx₁m_ne : χ (Function.update x₂ i₀ (x₁ m)) ≠ 0 := fun h0 ↦ by simp [h0] at hm
    have hx₁m_rng2 : x₁ m ∈ Set.range y₂ := by
      by_contra hnot
      have hmem : x₁ m ∈ Set.range x₂ := by
        rw [range_eq_compl_of_disjoint (by omega : r + (n - r) = n) hx₂ hy₂ hd₂]; exact hnot
      obtain ⟨i', hi'⟩ := hmem
      by_cases hi'_eq : i' = i₀
      · subst hi'_eq
        exact Set.disjoint_left.mp hd₁ ⟨m, rfl⟩ ⟨j₀, hi₀.symm.trans hi'⟩
      · exact hx₁m_ne (χ.toFun_eq_zero_of_not_injective fun hinj ↦
          hi'_eq (hinj (by rw [Function.update_of_ne hi'_eq, Function.update_self, hi'])))
    obtain ⟨l, hl⟩ := hx₁m_rng2
    refine ⟨l, ?_⟩
    obtain ⟨hx₁', hy₁', hd₁', hswap1⟩ :=
      shufflePerm_swap (by omega : r + (n - r) = n) hx₁ hy₁ hd₁ m j₀
    obtain ⟨hx₂', hy₂', hd₂', hswap2⟩ :=
      shufflePerm_swap (by omega : r + (n - r) = n) hx₂ hy₂ hd₂ i₀ l
    have hy₁'_eq : Function.update y₁ j₀ (y₂ l) = Function.update y₁ j₀ (x₁ m) := by rw [hl]
    have hy₂'_eq : Function.update y₂ l (y₁ j₀) = Function.update y₂ l (x₂ i₀) := by rw [hi₀]
    have hx₁'_eq : Function.update x₁ m (y₁ j₀) = Function.update x₁ m (x₂ i₀) := by rw [hi₀]
    have hx₂'_eq : Function.update x₂ i₀ (y₂ l) = Function.update x₂ i₀ (x₁ m) := by rw [hl]
    rw [dualFinFun_eq_of_disjoint χ hx₁ hy₁ hd₁, dualFinFun_eq_of_disjoint χ hx₂ hy₂ hd₂,
      hy₁'_eq, hy₂'_eq, dualFinFun_eq_of_disjoint χ hx₁' hy₁' hd₁',
      dualFinFun_eq_of_disjoint χ hx₂' hy₂' hd₂']
    have hsign1 : SignType.sign (Equiv.Perm.sign
        (shufflePerm (by omega : r + (n - r) = n) hx₁' hy₁' hd₁') : ℤ) =
        - SignType.sign (Equiv.Perm.sign
          (shufflePerm (by omega : r + (n - r) = n) hx₁ hy₁ hd₁) : ℤ) := by
      rw [hswap1, permSign_trans]
      have hne : (finSumFinEquiv.trans (finCongr (by omega : r + (n - r) = n))) (Sum.inl m) ≠
          (finSumFinEquiv.trans (finCongr (by omega : r + (n - r) = n))) (Sum.inr j₀) := fun h ↦ by
        cases (finSumFinEquiv.trans (finCongr (by omega : r + (n - r) = n))).injective h
      rw [Equiv.Perm.sign_swap hne]
      simp
    have hsign2 : SignType.sign (Equiv.Perm.sign
        (shufflePerm (by omega : r + (n - r) = n) hx₂' hy₂' hd₂') : ℤ) =
        - SignType.sign (Equiv.Perm.sign
          (shufflePerm (by omega : r + (n - r) = n) hx₂ hy₂ hd₂) : ℤ) := by
      rw [hswap2, permSign_trans]
      have hne : (finSumFinEquiv.trans (finCongr (by omega : r + (n - r) = n))) (Sum.inl i₀) ≠
          (finSumFinEquiv.trans (finCongr (by omega : r + (n - r) = n))) (Sum.inr l) := fun h ↦ by
        cases (finSumFinEquiv.trans (finCongr (by omega : r + (n - r) = n))).injective h
      rw [Equiv.Perm.sign_swap hne]
      simp
    rw [hsign1, hsign2, hx₁'_eq, hx₂'_eq]
    set s₁ := SignType.sign (Equiv.Perm.sign (shufflePerm _ hx₁ hy₁ hd₁) : ℤ)
    set s₂ := SignType.sign (Equiv.Perm.sign (shufflePerm _ hx₂ hy₂ hd₂) : ℤ)
    have hs₁ : s₁ * s₁ = 1 := signType_mul_self_of_ne_zero (sign_units_ne_zero' _)
    have hs₂ : s₂ * s₂ = 1 := signType_mul_self_of_ne_zero (sign_units_ne_zero' _)
    calc
      (s₁ * χ x₁) * (s₂ * χ x₂) * (-s₁ * χ (Function.update x₁ m (x₂ i₀))) *
          (-s₂ * χ (Function.update x₂ i₀ (x₁ m)))
        = (s₁ * s₁) * (s₂ * s₂) * (χ x₂ * χ x₁ * χ (Function.update x₂ i₀ (x₁ m)) *
            χ (Function.update x₁ m (x₂ i₀))) := by
          simp only [neg_mul, mul_neg, neg_neg]
          ac_rfl
      _ = χ x₂ * χ x₁ * χ (Function.update x₂ i₀ (x₁ m)) *
            χ (Function.update x₁ m (x₂ i₀)) := by
          rw [hs₁, hs₂, one_mul, one_mul]
      _ > 0 := hm

private lemma dualFinFun_gp {n r : ℕ} (χ : Chirotope (Fin n) r) (hk : 2 ≤ n - r)
    (a b c d : Fin n) (γ : Fin (n - r - 2) → Fin n)
    (h1 : 0 ≤ dualFinFun χ (prependTwo a d γ) * dualFinFun χ (prependTwo b c γ))
    (h2 : 0 ≤ dualFinFun χ (prependTwo c d γ) * dualFinFun χ (prependTwo a b γ)) :
    0 ≤ dualFinFun χ (prependTwo a c γ) * dualFinFun χ (prependTwo b d γ) := by
  by_cases h_ac_bd : Function.Injective (prependTwo a c γ) ∧ Function.Injective (prependTwo b d γ)
  · obtain ⟨hac, hbd⟩ := h_ac_bd
    by_cases hab : a = b
    · subst hab; simpa [mul_comm] using h1
    · by_cases hcd : c = d
      · subst hcd; exact h1
      · by_cases had : a = d
        · subst had
          have hne : (⟨0, by omega⟩ : Fin (n - r)) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
          let σ := Equiv.swap (⟨0, by omega⟩ : Fin (n - r)) ⟨1, by omega⟩
          have haltern : ∀ y : Fin (n - r) → Fin n, dualFinFun χ (y ∘ σ) = - dualFinFun χ y :=
            fun y ↦ by rw [dualFinFun_alternating χ σ y, Equiv.Perm.sign_swap hne]; simp
          have h_swap : ∀ u v : Fin n, prependTwo u v γ = prependTwo v u γ ∘ σ := fun u v ↦ by
            ext i; rcases lt_or_ge i.val 2 with hlt | hge
            · interval_cases hi : i.val
              · rw [show i = ⟨0, by omega⟩ from Fin.ext hi, prependTwo_zero hk,
                  Function.comp_apply, Equiv.swap_apply_left, prependTwo_one hk]
              · rw [show i = ⟨1, by omega⟩ from Fin.ext hi, prependTwo_one hk,
                  Function.comp_apply, Equiv.swap_apply_right, prependTwo_zero hk]
            · let k : Fin (n - r - 2) := ⟨i.val - 2, by omega⟩
              have hi2 : i = ⟨k.val + 2, by simp [k]; omega⟩ := Fin.ext (by simp [k]; omega)
              have hne0 : (⟨k.val + 2, by omega⟩ : Fin (n - r)) ≠ ⟨0, by omega⟩ := by
                simp [Fin.ext_iff]
              have hne1 : (⟨k.val + 2, by omega⟩ : Fin (n - r)) ≠ ⟨1, by omega⟩ := by
                simp [Fin.ext_iff]
              rw [hi2, Function.comp_apply, Equiv.swap_apply_of_ne_of_ne hne0 hne1,
                prependTwo_add_two hk, prependTwo_add_two hk]
          rw [h_swap a c, h_swap b a, haltern, haltern, neg_mul_neg]
          exact h2
        · by_cases hbc : b = c
          · subst hbc; simpa [mul_comm] using h2
          · have hac_ne : a ≠ c := fun h ↦ by
              have h01 := hac (by
                rw [prependTwo_zero hk, prependTwo_one hk, h] :
                  prependTwo a c γ ⟨0, by omega⟩ = prependTwo a c γ ⟨1, by omega⟩)
              have hv := congr_arg Fin.val h01
              simp at hv
            have hbd_ne : b ≠ d := fun h ↦ by
              have h01 := hbd (by
                rw [prependTwo_zero hk, prependTwo_one hk, h] :
                  prependTwo b d γ ⟨0, by omega⟩ = prependTwo b d γ ⟨1, by omega⟩)
              have hv := congr_arg Fin.val h01
              simp at hv
            have hγ_inj : Function.Injective γ := fun i j hij ↦ by
              have h2 := hac (by
                rw [prependTwo_add_two hk, prependTwo_add_two hk, hij] :
                prependTwo a c γ ⟨i.val + 2, by omega⟩ = prependTwo a c γ ⟨j.val + 2, by omega⟩)
              have hv := congr_arg Fin.val h2
              simp only at hv
              exact Fin.ext (by omega)
            have hγq : ∀ j x, γ j ≠ ![a, b, c, d] x := fun j x hj ↦ by
              fin_cases x
              · have hv := congr_arg Fin.val (hac (by
                  rw [prependTwo_zero hk, prependTwo_add_two hk, hj]; rfl :
                  prependTwo a c γ ⟨0, by omega⟩ = prependTwo a c γ ⟨j.val + 2, by omega⟩))
                simp at hv
              · have hv := congr_arg Fin.val (hbd (by
                  rw [prependTwo_zero hk, prependTwo_add_two hk, hj]; rfl :
                  prependTwo b d γ ⟨0, by omega⟩ = prependTwo b d γ ⟨j.val + 2, by omega⟩))
                simp at hv
              · have hv := congr_arg Fin.val (hac (by
                  rw [prependTwo_one hk, prependTwo_add_two hk, hj]; rfl :
                  prependTwo a c γ ⟨1, by omega⟩ = prependTwo a c γ ⟨j.val + 2, by omega⟩))
                simp at hv
              · have hv := congr_arg Fin.val (hbd (by
                  rw [prependTwo_one hk, prependTwo_add_two hk, hj]; rfl :
                  prependTwo b d γ ⟨1, by omega⟩ = prependTwo b d γ ⟨j.val + 2, by omega⟩))
                simp at hv
            have habcd : Function.Injective ![a, b, c, d] := fun i j hij ↦ by
              fin_cases i <;> fin_cases j <;>
                simp [hab, hac_ne, had, hbc, hbd_ne, hcd, eq_comm] at hij ⊢
            let U : Finset (Fin n) := Finset.univ.image γ ∪ Finset.univ.image ![a, b, c, d]
            have hdisjU : Disjoint (Finset.univ.image γ) (Finset.univ.image ![a, b, c, d]) := by
              rw [Finset.disjoint_left]; rintro z hz1 hz2
              obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hz1
              obtain ⟨x, -, hx⟩ := Finset.mem_image.mp hz2
              exact hγq j x hx.symm
            have hU_card : U.card = (n - r - 2) + 4 := by
              rw [Finset.card_union_of_disjoint hdisjU, Finset.card_image_of_injective _ hγ_inj,
                Finset.card_image_of_injective _ habcd, Finset.card_univ, Finset.card_univ,
                Fintype.card_fin, Fintype.card_fin]
            have hrn : r ≤ n := by simpa using χ.rank_le_card
            have hr2 : 2 ≤ r := by
              have hle : U.card ≤ n := by simpa [Fintype.card_fin] using Finset.card_le_univ U
              omega
            let δ : Fin (r - 2) → Fin n := Uᶜ.orderEmbOfFin (by
              rw [Finset.card_compl, Fintype.card_fin, hU_card]; omega)
            have hδ : Function.Injective δ := (Uᶜ.orderEmbOfFin _).injective
            have hδγ : Disjoint (Set.range δ) (Set.range γ) := by
              rw [Set.disjoint_left]; rintro z ⟨i, rfl⟩ ⟨j, hj⟩
              exact (Finset.mem_compl.mp (Finset.orderEmbOfFin_mem Uᶜ _ i))
                (Finset.mem_union_left _ (hj ▸ Finset.mem_image_of_mem γ (Finset.mem_univ j)))
            have hδq : ∀ i x, δ i ≠ ![a, b, c, d] x := fun i x hix ↦ by
              have hmem := Finset.mem_compl.mp (Finset.orderEmbOfFin_mem Uᶜ
                (by rw [Finset.card_compl, Fintype.card_fin, hU_card]; omega) i)
              change δ i ∉ U at hmem
              rw [hix] at hmem
              exact hmem (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ x)))
            let hrk : r + (n - r) = n := by omega
            obtain ⟨_, _, _, hx_bc, hy_ad, hd_bcad, hsp_bcad⟩ :=
              shufflePerm_four_perm hr2 hk hrk habcd hδ hγ_inj hδγ hδq hγq
                (perm4Of (a := 1) (b := 2) (c := 0) (d := 3) (by decide))
            obtain ⟨_, _, _, hx_ad, hy_bc, hd_adbc, hsp_adbc⟩ :=
              shufflePerm_four_perm hr2 hk hrk habcd hδ hγ_inj hδγ hδq hγq
                (perm4Of (a := 0) (b := 3) (c := 1) (d := 2) (by decide))
            obtain ⟨_, _, _, hx_cd, hy_ab, hd_cdab, hsp_cdab⟩ :=
              shufflePerm_four_perm hr2 hk hrk habcd hδ hγ_inj hδγ hδq hγq
                (perm4Of (a := 0) (b := 1) (c := 2) (d := 3) (by decide))
            obtain ⟨_, _, _, hx_ab, hy_cd, hd_abcd, hsp_abcd⟩ :=
              shufflePerm_four_perm hr2 hk hrk habcd hδ hγ_inj hδγ hδq hγq
                (perm4Of (a := 2) (b := 3) (c := 0) (d := 1) (by decide))
            obtain ⟨_, _, _, hx_bd, hy_ac, hd_bdac, hsp_bdac⟩ :=
              shufflePerm_four_perm hr2 hk hrk habcd hδ hγ_inj hδγ hδq hγq
                (perm4Of (a := 1) (b := 3) (c := 0) (d := 2) (by decide))
            obtain ⟨hx₀, hy₀, hd₀, hx_ac, hy_bd, hd_acbd, hsp_acbd⟩ :=
              shufflePerm_four_perm hr2 hk hrk habcd hδ hγ_inj hδγ hδq hγq
                (perm4Of (a := 0) (b := 2) (c := 1) (d := 3) (by decide))
            obtain ⟨hp1, hp2, hp3, hp4, hp5, hp6⟩ := perm4Of_sign_patterns
            have hε_sq := sign_units_mul_self (shufflePerm hrk hx₀ hy₀ hd₀)
            rw [show dualFinFun χ (prependTwo a d γ) =
                SignType.sign (Equiv.Perm.sign (shufflePerm hrk hx_bc hy_ad hd_bcad) : ℤ) *
                  χ (prependTwo b c δ) from
                by simpa [perm4Of] using dualFinFun_eq_of_disjoint χ hx_bc hy_ad hd_bcad,
              show dualFinFun χ (prependTwo b c γ) =
                SignType.sign (Equiv.Perm.sign (shufflePerm hrk hx_ad hy_bc hd_adbc) : ℤ) *
                  χ (prependTwo a d δ) from
                by simpa [perm4Of] using dualFinFun_eq_of_disjoint χ hx_ad hy_bc hd_adbc,
              hsp_bcad, hsp_adbc, hp1, hp2] at h1
            rw [show dualFinFun χ (prependTwo c d γ) =
                SignType.sign (Equiv.Perm.sign (shufflePerm hrk hx_cd hy_ab hd_cdab) : ℤ) *
                  χ (prependTwo a b δ) from
                by simpa [perm4Of] using dualFinFun_eq_of_disjoint χ hx_cd hy_ab hd_cdab,
              show dualFinFun χ (prependTwo a b γ) =
                SignType.sign (Equiv.Perm.sign (shufflePerm hrk hx_ab hy_cd hd_abcd) : ℤ) *
                  χ (prependTwo c d δ) from
                by simpa [perm4Of] using dualFinFun_eq_of_disjoint χ hx_ab hy_cd hd_abcd,
              hsp_cdab, hsp_abcd, hp3, hp4] at h2
            rw [show dualFinFun χ (prependTwo a c γ) =
                SignType.sign (Equiv.Perm.sign (shufflePerm hrk hx_bd hy_ac hd_bdac) : ℤ) *
                  χ (prependTwo b d δ) from
                by simpa [perm4Of] using dualFinFun_eq_of_disjoint χ hx_bd hy_ac hd_bdac,
              show dualFinFun χ (prependTwo b d γ) =
                SignType.sign (Equiv.Perm.sign (shufflePerm hrk hx_ac hy_bd hd_acbd) : ℤ) *
                  χ (prependTwo a c δ) from
                by simpa [perm4Of] using dualFinFun_eq_of_disjoint χ hx_ac hy_bd hd_acbd,
              hsp_bdac, hsp_acbd, hp5, hp6]
            set ε := SignType.sign (Equiv.Perm.sign (shufflePerm hrk hx₀ hy₀ hd₀) : ℤ)
            have h1eq : (1 * ε * χ (prependTwo b c δ)) * (1 * ε * χ (prependTwo a d δ)) =
                χ (prependTwo a d δ) * χ (prependTwo b c δ) := by
              calc
                (1 * ε * χ (prependTwo b c δ)) * (1 * ε * χ (prependTwo a d δ))
                  = (ε * ε) * (χ (prependTwo a d δ) * χ (prependTwo b c δ)) := by
                    simp only [one_mul]; ac_rfl
                _ = χ (prependTwo a d δ) * χ (prependTwo b c δ) := by rw [hε_sq, one_mul]
            have h2eq : (1 * ε * χ (prependTwo a b δ)) * (1 * ε * χ (prependTwo c d δ)) =
                χ (prependTwo c d δ) * χ (prependTwo a b δ) := by
              calc
                (1 * ε * χ (prependTwo a b δ)) * (1 * ε * χ (prependTwo c d δ))
                  = (ε * ε) * (χ (prependTwo c d δ) * χ (prependTwo a b δ)) := by
                    simp only [one_mul]; ac_rfl
                _ = χ (prependTwo c d δ) * χ (prependTwo a b δ) := by rw [hε_sq, one_mul]
            rw [h1eq] at h1
            rw [h2eq] at h2
            have ht3 := χ.grassmannPlucker hr2 a b c d δ h1 h2
            have h3eq : (-1 * ε * χ (prependTwo b d δ)) * (-1 * ε * χ (prependTwo a c δ)) =
                χ (prependTwo a c δ) * χ (prependTwo b d δ) := by
              calc
                (-1 * ε * χ (prependTwo b d δ)) * (-1 * ε * χ (prependTwo a c δ))
                  = ((-1 : SignType) * (-1 : SignType)) * (ε * ε) *
                      (χ (prependTwo a c δ) * χ (prependTwo b d δ)) := by ac_rfl
                _ = χ (prependTwo a c δ) * χ (prependTwo b d δ) := by
                    rw [neg_one_mul, neg_neg, hε_sq, one_mul, one_mul]
            rwa [h3eq]
  · have hzero : dualFinFun χ (prependTwo a c γ) * dualFinFun χ (prependTwo b d γ) = 0 := by
      rcases not_and_or.mp h_ac_bd with hnot | hnot
      · dsimp only [dualFinFun]
        rw [dite_eq_right_of_eq_false (eq_false hnot), zero_mul]
      · dsimp only [dualFinFun]
        rw [dite_eq_right_of_eq_false (eq_false hnot), mul_zero]
    rw [hzero]

end DualHelpers

section Dual

/-- **Dual chirotope on `Fin n`**: for `χ : Chirotope (Fin n) r`, its orthogonal dual chirotope
`χ.dualFin : Chirotope (Fin n) (n - r)` defined by complementary shuffle permutation signs. -/
noncomputable def dualFin {n r : ℕ} (χ : Chirotope (Fin n) r) : Chirotope (Fin n) (n - r) where
  toFun y :=
    @dite SignType (Function.Injective y) (Classical.propDecidable _)
      (fun hy ↦
        let I : Finset (Fin n) := (Finset.univ.image y)ᶜ
        have hrn : r ≤ n := by simpa using χ.rank_le_card
        have hcard : I.card = r := by
          rw [Finset.card_compl, Finset.card_image_of_injective _ hy, Finset.card_univ,
            Fintype.card_fin, Fintype.card_fin]; omega
        let x : Fin r → Fin n := I.orderEmbOfFin hcard
        have hx : Function.Injective x := (I.orderEmbOfFin hcard).injective
        have hd : Disjoint (Set.range x) (Set.range y) := by
          rw [Set.disjoint_left]; rintro _ ⟨a, rfl⟩ ⟨b, hb⟩
          exact (Finset.mem_compl.mp (hb ▸ Finset.orderEmbOfFin_mem I hcard a))
            (Finset.mem_image_of_mem y (Finset.mem_univ b))
        let sumInj : Function.Injective (Sum.elim x y) := by
          rintro (a | a) (b | b) hab
          · exact congr_arg Sum.inl (hx hab)
          · exact False.elim (Set.disjoint_left.mp hd ⟨a, rfl⟩ ⟨b, hab.symm⟩)
          · exact False.elim (Set.disjoint_right.mp hd ⟨a, rfl⟩ ⟨b, hab.symm⟩)
          · exact congr_arg Sum.inr (hy hab)
        let E : Fin r ⊕ Fin (n - r) ≃ Fin n := finSumFinEquiv.trans (finCongr (by omega))
        let π : Equiv.Perm (Fin n) := Equiv.ofBijective ((Sum.elim x y) ∘ E.symm)
          ((Fintype.bijective_iff_injective_and_card _).mpr ⟨sumInj.comp E.symm.injective, rfl⟩)
        SignType.sign (Equiv.Perm.sign π : ℤ) * χ x)
      (fun _ ↦ 0)
  not_all_zero := by
    have hrn : r ≤ n := by simpa using χ.rank_le_card
    obtain ⟨x, hx⟩ := χ.not_all_zero
    have hx_inj : Function.Injective x := χ.injective_of_ne_zero hx
    obtain ⟨y, hy_inj, hd⟩ := exists_compl_tuple_right (by omega : r + (n - r) = n) hx_inj
    refine ⟨y, ?_⟩
    change dualFinFun χ y ≠ 0
    rw [dualFinFun_eq_of_disjoint χ hx_inj hy_inj hd]
    exact mul_ne_zero (sign_units_ne_zero' _) hx
  alternating σ y := by exact dualFinFun_alternating χ σ y
  grassmannPlucker_exchange y₁ y₂ j₀ hy₁₂ := by exact dualFinFun_exchange χ y₁ y₂ j₀ hy₁₂
  grassmannPlucker hk a b c d γ h1 h2 := by exact dualFinFun_gp χ hk a b c d γ h1 h2

/-- On `Fin n`, the underlying matroid of `χ.dualFin` equals the matroid dual `(χ.toMatroid)✶`. -/
@[simp]
theorem dualFin_toMatroid {n r : ℕ} (χ : Chirotope (Fin n) r) :
    χ.dualFin.toMatroid = (χ.toMatroid)✶ := by
  refine Matroid.ext_isBase rfl fun B _ ↦ ?_
  rw [toMatroid_isBase_iff, Matroid.dual_isBase_iff (Set.subset_univ B), toMatroid_ground,
    toMatroid_isBase_iff]
  have hrn : r ≤ n := by simpa using χ.rank_le_card
  constructor
  · rintro ⟨y, rfl, hy⟩
    have hy_inj : Function.Injective y := χ.dualFin.injective_of_ne_zero hy
    obtain ⟨x, hx_inj, hd⟩ := exists_compl_tuple (by omega : r + (n - r) = n) hy_inj
    have hrange : Set.range x = Set.univ \ Set.range y := by
      simpa [Set.compl_eq_univ_sdiff] using
        range_eq_compl_of_disjoint (by omega : r + (n - r) = n) hx_inj hy_inj hd
    have hy' : dualFinFun χ y ≠ 0 := hy
    rw [dualFinFun_eq_of_disjoint χ hx_inj hy_inj hd] at hy'
    exact ⟨x, hrange, right_ne_zero_of_mul hy'⟩
  · rintro ⟨x, hrx, hx⟩
    have hx_inj : Function.Injective x := χ.injective_of_ne_zero hx
    obtain ⟨y, hy_inj, hd⟩ := exists_compl_tuple_right (by omega : r + (n - r) = n) hx_inj
    have hrange_x : Set.range x = (Set.range y)ᶜ :=
      range_eq_compl_of_disjoint (by omega : r + (n - r) = n) hx_inj hy_inj hd
    have hrange_y : Set.range y = B := by
      have h1 : Set.univ \ B = Bᶜ := (Set.compl_eq_univ_sdiff B).symm
      rw [← compl_compl B, ← h1, ← hrx, hrange_x, compl_compl]
    refine ⟨y, hrange_y, ?_⟩
    change dualFinFun χ y ≠ 0
    rw [dualFinFun_eq_of_disjoint χ hx_inj hy_inj hd]
    exact mul_ne_zero (sign_units_ne_zero' _) hx

/-- Orthogonal dual `χ.dual : Chirotope E (Fintype.card E - r)` on any finite ground type `E`. -/
noncomputable def dual {E : Type*} [Fintype E] [DecidableEq E] {r : ℕ} (χ : Chirotope E r) :
    Chirotope E (Fintype.card E - r) :=
  ((χ.mapEquiv (Fintype.equivFin E)).dualFin).mapEquiv (Fintype.equivFin E).symm

/-- The underlying matroid of `χ.dual` equals the matroid dual `(χ.toMatroid)✶`. -/
@[simp]
theorem dual_toMatroid {E : Type*} [Fintype E] [DecidableEq E] {r : ℕ} (χ : Chirotope E r) :
    χ.dual.toMatroid = (χ.toMatroid)✶ := by
  let e := Fintype.equivFin E
  dsimp only [dual]
  refine Matroid.ext_isBase rfl fun B _ ↦ ?_
  rw [mapEquiv_toMatroid_eq, Matroid.mapEquiv_isBase_iff, Equiv.symm_symm, dualFin_toMatroid,
    Matroid.dual_isBase_iff (Set.subset_univ _), mapEquiv_toMatroid_eq, Matroid.mapEquiv_ground_eq,
    toMatroid_ground, Matroid.mapEquiv_isBase_iff, Matroid.dual_isBase_iff (Set.subset_univ B),
    toMatroid_ground]
  refine iff_of_eq (congr_arg χ.toMatroid.IsBase ?_)
  ext x
  simp only [Set.mem_image, Set.mem_sdiff, Set.mem_univ, true_and]
  constructor
  · rintro ⟨_, ⟨⟨a, rfl⟩, hne⟩, hx⟩
    rw [← hx, e.symm_apply_apply]
    exact fun haB ↦ hne ⟨a, haB, rfl⟩
  · intro hxB
    refine ⟨e x, ⟨⟨x, rfl⟩, fun ⟨y, hyB, hy⟩ ↦ hxB (e.injective hy ▸ hyB)⟩, e.symm_apply_apply x⟩

end Dual

end Chirotope

end OrientedMatroid
