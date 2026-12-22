module

public import PaperLib.Analysis.BanachLocalTheory.BleiMixedNorm
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Fintype.Pi

/-!
# Blei's `(ℓ₁, ℓ₂)` Fractional Mixed-Norm Inequality

This module establishes Blei's `(ℓ₁, ℓ₂)` fractional mixed-norm inequality at the
Bohnenblust--Hille exponent `TauCeti.bhExponent t = 2 * t / (t + 1)` under standard Lean axioms.

Given a finite index type `α`, a positive order `t ≥ 1`, and a real tensor
`a : (Fin t → α) → ℝ`, each coordinate direction `s : Fin t` defines a mixed `(ℓ₁, ℓ₂)` directional
quantity obtained by taking the `ℓ₂` norm over all `t - 1` coordinates `r ≠ s` with the `s`-th
coordinate fixed at `x : α`, and then summing over `x : α`. Blei's fractional mixed-norm inequality
bounds the global `ℓ_{2t/(t+1)}` norm of `a` by the geometric mean of these `t` directional
`(ℓ₁, ℓ₂)` norms.

## Main declarations

- `Real.blei_l1_l2_rpow_le`: powered form of Blei's `(ℓ₁, ℓ₂)` fractional mixed-norm inequality at
  exponent `TauCeti.bhExponent t = 2 * t / (t + 1)` for `1 ≤ t`.
- `Real.blei_l1_l2_mixed_norm_le`: normalized norm form of Blei's `(ℓ₁, ℓ₂)` fractional mixed-norm
  inequality for `1 ≤ t`.
- `Real.blei_l1_l2_mixed_norm_filter_le`: slice-filter formulation of Blei's `(ℓ₁, ℓ₂)` fractional
  mixed-norm inequality over `{i : Fin t → α | i s = x}`.
- `Real.blei_l1_l2_mixed_norm_fin_one_eq`, `Real.blei_l1_l2_mixed_norm_basis_eq`,
  `Real.blei_l1_l2_mixed_norm_fin_two_witness`: exact `t = 1` collapse to the `ℓ₁` norm, equality
  on scaled coordinate basis tensors in every dimension `t ≥ 1`, and `2 × 2` equality and strict
  separation witnesses.

## References

* Francisco Escudero Gutiérrez, Miquel Saucedo, Carlos Palazuelos, *Optimal inequalities for
  completely bounded polynomials and the limitations of quantum query algorithms*,
  arXiv:2609.05201 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Finset
open scoped BigOperators

namespace Real

open TauCeti

/-! ### Section 1: Coordinate gluing equivalences and inductive functional -/

private def glueCoord {α : Type*} {t : ℕ} (S : Finset (Fin t))
    (u : S → α) (v : {r : Fin t // r ∉ S} → α) : Fin t → α :=
  fun r ↦ if h : r ∈ S then u ⟨r, h⟩ else v ⟨r, h⟩

private def extendErase {α : Type*} {t : ℕ} (S : Finset (Fin t)) (s : Fin t)
    (x : α) (u' : (S.erase s) → α) (r : S) : α :=
  if hr : r.val = s then x else u' ⟨r.val, mem_erase.mpr ⟨hr, r.property⟩⟩

private def insertPredEquiv {α : Type*} {t : ℕ} {P Q : Fin t → Prop}
    (r₀ : Fin t) (hr₀ : ¬ P r₀) (hiff : ∀ r, Q r ↔ r = r₀ ∨ P r) :
    (α × ({r : Fin t // P r} → α)) ≃ ({r : Fin t // Q r} → α) where
  toFun p r := if h : r.val =
      r₀ then p.1 else p.2 ⟨r.val, ((hiff r.val).mp r.property).resolve_left h⟩
  invFun f :=
    (f ⟨r₀, (hiff r₀).mpr (Or.inl rfl)⟩, fun r ↦ f ⟨r.val, (hiff r.val).mpr (Or.inr r.property)⟩)
  left_inv p := by
    refine Prod.ext (by simp) ?_
    funext r
    have hne : r.val ≠ r₀ := fun h ↦ hr₀ (h ▸ r.property)
    dsimp only
    simp [hne]
  right_inv f := by
    funext r
    dsimp only
    split_ifs with h
    · exact congrArg f (Subtype.ext h.symm)
    · rfl

private def splitRestEquiv {α : Type*} {t : ℕ} {S : Finset (Fin t)} {r₀ : Fin t}
    (hr₀ : r₀ ∉ S) :
    (α × ({r : Fin t // r ∉ insert r₀ S} → α)) ≃ ({r : Fin t // r ∉ S} → α) :=
  insertPredEquiv r₀ (not_not.mpr (mem_insert_self r₀ S)) fun r ↦ by
    by_cases h : r = r₀ <;> simp [h, mem_insert, hr₀]

private def insertSubEquiv {α : Type*} {t : ℕ} {S : Finset (Fin t)} {r₀ : Fin t}
    (hr₀ : r₀ ∉ S) :
    (α × (S → α)) ≃ (↥(insert r₀ S) → α) :=
  insertPredEquiv r₀ hr₀ fun _ ↦ mem_insert

private def insertEraseEquiv {α : Type*} {t : ℕ} {S : Finset (Fin t)} {r₀ s : Fin t}
    (hr₀ : r₀ ∉ S) (hs : s ∈ S) :
    (α × ((S.erase s) → α)) ≃ (((insert r₀ S).erase s) → α) :=
  insertPredEquiv r₀ (fun h ↦ hr₀ (mem_erase.mp h).2) fun r ↦ by
    simp only [mem_erase, mem_insert]
    rcases eq_or_ne r r₀ with rfl | hne
    · exact ⟨fun _ ↦ Or.inl rfl, fun _ ↦ ⟨fun h ↦ hr₀ (h ▸ hs), Or.inl rfl⟩⟩
    · tauto

private def eraseInsertSelfEquiv {α : Type*} {t : ℕ} {S : Finset (Fin t)} {r₀ : Fin t}
    (hr₀ : r₀ ∉ S) :
    (S → α) ≃ (((insert r₀ S).erase r₀) → α) where
  toFun u r := u ⟨r.val, (mem_insert.mp (mem_erase.mp r.property).2).resolve_left
      (mem_erase.mp r.property).1⟩
  invFun u' r := u' ⟨r.val, mem_erase.mpr ⟨fun h ↦ hr₀
      (h ▸ r.property), mem_insert_of_mem r.property⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

private def univEraseEquiv {t : ℕ} (s : Fin t) :
    {r : Fin t // r ∈ (univ : Finset (Fin t)).erase s} ≃ {r : Fin t // r ≠ s} where
  toFun r := ⟨r.val, (mem_erase.mp r.property).1⟩
  invFun r := ⟨r.val, mem_erase.mpr ⟨r.property, mem_univ r.val⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

private lemma glueCoord_insert {α : Type*} {t : ℕ} {S : Finset (Fin t)} {r₀ : Fin t}
    (hr₀ : r₀ ∉ S) (u : S → α) (x : α) (v' : {r : Fin t // r ∉ insert r₀ S} → α) :
    glueCoord S u (splitRestEquiv hr₀ (x, v')) =
      glueCoord (insert r₀ S) (insertSubEquiv hr₀ (x, u)) v' := by
  funext r
  dsimp [glueCoord, splitRestEquiv, insertSubEquiv, insertPredEquiv]
  by_cases hrS : r ∈ S
  · have hrr₀ : r ≠ r₀ := fun h ↦ hr₀ (h ▸ hrS)
    simp [hrS, hrr₀]
  · by_cases hrr₀ : r = r₀
    · subst hrr₀; simp [hrS]
    · simp [hrS, hrr₀]

private lemma glueCoord_insert_extend {α : Type*} {t : ℕ} {S : Finset (Fin t)} {r₀ s : Fin t}
    (hr₀ : r₀ ∉ S) (hs : s ∈ S) (y x : α) (u' : (S.erase s) → α)
    (v' : {r : Fin t // r ∉ insert r₀ S} → α) :
    glueCoord S (extendErase S s y u') (splitRestEquiv hr₀ (x, v')) =
      glueCoord (insert r₀ S)
        (extendErase (insert r₀ S) s y (insertEraseEquiv hr₀ hs (x, u'))) v' := by
  funext r
  dsimp [glueCoord, extendErase, splitRestEquiv, insertEraseEquiv, insertPredEquiv]
  by_cases hrs : r = s
  · subst hrs; simp [hs]
  · by_cases hrS : r ∈ S
    · have hrr₀ : r ≠ r₀ := fun h ↦ hr₀ (h ▸ hrS)
      simp [hrS, hrs, hrr₀]
    · by_cases hrr₀ : r = r₀
      · subst hrr₀; simp [hrS, hrs]
      · simp [hrS, hrr₀]

private lemma glueCoord_insert_self {α : Type*} {t : ℕ} {S : Finset (Fin t)} {r₀ : Fin t}
    (hr₀ : r₀ ∉ S) (x : α) (u : S → α) (v' : {r : Fin t // r ∉ insert r₀ S} → α) :
    glueCoord S u (splitRestEquiv hr₀ (x, v')) =
      glueCoord (insert r₀ S)
        (extendErase (insert r₀ S) r₀ x (eraseInsertSelfEquiv hr₀ u)) v' := by
  funext r
  dsimp [glueCoord, extendErase, splitRestEquiv, eraseInsertSelfEquiv, insertPredEquiv]
  by_cases hrr₀ : r = r₀
  · subst hrr₀; simp [hr₀]
  · by_cases hrS : r ∈ S <;> simp [hrS, hrr₀]

private def bleiFracPhi {α : Type*} [Fintype α] {t : ℕ} (b : (Fin t → α) → ℝ)
    (S : Finset (Fin t)) (s : Fin t) (v : {r : Fin t // r ∉ S} → α) : ℝ :=
  if _ : s ∈ S then
    ∑ x : α, Real.sqrt (∑ u' : (S.erase s) → α, b (glueCoord S (extendErase S s x u') v) ^ 2)
  else
    Real.sqrt (∑ u : S → α, b (glueCoord S u v) ^ 2)

private lemma bleiFracPhi_nonneg {α : Type*} [Fintype α] {t : ℕ} (b : (Fin t → α) → ℝ)
    (S : Finset (Fin t)) (s : Fin t) (v : {r : Fin t // r ∉ S} → α) :
    0 ≤ bleiFracPhi b S s v := by
  dsimp [bleiFracPhi]
  split_ifs
  · exact sum_nonneg fun _ _ ↦ Real.sqrt_nonneg _
  · exact Real.sqrt_nonneg _

/-! ### Section 2: Inductive proof of Blei's `(ℓ₁, ℓ₂)` fractional mixed-norm inequality -/

private lemma bleiFrac_step {α : Type*} [Fintype α] {t : ℕ} (ht : 1 ≤ t)
    (b : (Fin t → α) → ℝ) (S : Finset (Fin t)) (r₀ : Fin t) (hr₀ : r₀ ∉ S) :
    ∑ v : {r : Fin t // r ∉ S} → α,
        ∏ s : Fin t, bleiFracPhi b S s v ^ ((2 : ℝ) / ((t : ℝ) + 1)) ≤
      ∑ v' : {r : Fin t // r ∉ insert r₀ S} → α,
        ∏ s : Fin t, bleiFracPhi b (insert r₀ S) s v' ^ ((2 : ℝ) / ((t : ℝ) + 1)) := by
  set θ : ℝ := (2 : ℝ) / ((t : ℝ) + 1)
  have ht1_pos : (0 : ℝ) < (t : ℝ) + 1 := by positivity
  have hθ_nonneg : 0 ≤ θ := by dsimp [θ]; positivity
  rw [← (splitRestEquiv hr₀).sum_comp, Fintype.sum_prod_type, sum_comm]
  refine sum_le_sum fun v' _ ↦ ?_
  let expFn : Fin t → ℝ := fun s ↦ if s = r₀ then ((t : ℝ) + 1) / 2 else (t : ℝ) + 1
  have hexp_pos (s : Fin t) : 0 < expFn s := by
    dsimp [expFn]; split_ifs <;> positivity
  have hexp_sum : ∑ s : Fin t, 1 / expFn s = 1 := by
    have hsplit : (∑ s : Fin t, 1 / expFn s) =
        ∑ s : Fin t, (if s = r₀ then 1 / (((t : ℝ) + 1) / 2) else 1 / ((t : ℝ) + 1)) :=
      sum_congr rfl fun s _ ↦ by dsimp [expFn]; split_ifs <;> rfl
    rw [hsplit, sum_ite, sum_const, sum_const]
    have hfilter1 : ({s : Fin t | s = r₀} : Finset _) = {r₀} := by ext s; simp
    have hfilter2 : ({s : Fin t | ¬ s = r₀} : Finset _) = univ.erase r₀ := by
      ext s; simp [ne_comm]
    rw [hfilter1, hfilter2, card_singleton, card_erase_of_mem (mem_univ r₀), card_univ,
      Fintype.card_fin, nsmul_eq_mul, nsmul_eq_mul, Nat.cast_one, one_mul, Nat.cast_sub ht,
      Nat.cast_one]
    field_simp
    ring
  have hholder := Real.sum_prod_le_prod_sum_rpow (univ : Finset α) (univ : Finset (Fin t))
    (fun s x ↦ bleiFracPhi b S s (splitRestEquiv hr₀ (x, v')) ^ θ)
    (fun s _ x _ ↦ Real.rpow_nonneg (bleiFracPhi_nonneg b S s _) _)
    expFn (fun s _ ↦ hexp_pos s) hexp_sum
  refine hholder.trans (prod_le_prod₀ (fun s _ ↦ Real.rpow_nonneg
    (sum_nonneg fun x _ ↦ Real.rpow_nonneg
      (Real.rpow_nonneg (bleiFracPhi_nonneg b S s _) _) _) _) fun s _ ↦ ?_)
  by_cases hsr₀ : s = r₀
  · subst hsr₀
    have hterm (x : α) :
        (bleiFracPhi b S s (splitRestEquiv hr₀ (x, v')) ^ θ) ^ expFn s =
          Real.sqrt (∑ u' : ((insert s S).erase s) → α,
            b (glueCoord (insert s S) (extendErase (insert s S) s x u') v') ^ 2) := by
      simp only [expFn, ↓reduceIte]
      rw [← Real.rpow_mul (bleiFracPhi_nonneg b S s _),
        show θ * (((t : ℝ) + 1) / 2) = 1 by dsimp [θ]; field_simp, Real.rpow_one]
      simp only [bleiFracPhi, hr₀, ↓reduceDIte]
      congr 1
      refine (Fintype.sum_equiv (eraseInsertSelfEquiv hr₀) _ _ fun u ↦ ?_)
      rw [glueCoord_insert_self hr₀]
    refine le_of_eq ?_
    simp_rw [hterm]
    simp only [expFn, ↓reduceIte, bleiFracPhi, mem_insert_self, ↓reduceDIte]
    congr 1
    dsimp [θ]
    field_simp
  · by_cases hsS : s ∈ S
    · have hsS' : s ∈ insert r₀ S := mem_insert_of_mem hsS
      let A : α → α → ℝ := fun y x ↦
        Real.sqrt (∑ u' : (S.erase s) → α,
          b (glueCoord S (extendErase S s y u') (splitRestEquiv hr₀ (x, v'))) ^ 2)
      have hterm (x : α) :
          (bleiFracPhi b S s (splitRestEquiv hr₀ (x, v')) ^ θ) ^ expFn s =
            (∑ y : α, A y x ^ (1 : ℝ)) ^ ((2 : ℝ) / (1 : ℝ)) := by
        simp only [expFn, hsr₀, ↓reduceIte]
        rw [← Real.rpow_mul (bleiFracPhi_nonneg b S s _),
          show θ * ((t : ℝ) + 1) = (2 : ℝ) / (1 : ℝ) by dsimp [θ]; field_simp]
        congr 1
        simp only [bleiFracPhi, hsS, ↓reduceDIte, Real.rpow_one, A]
      simp_rw [hterm]
      simp only [expFn, hsr₀, ↓reduceIte]
      have hmink := Real.sum_rpow_sum_rpow_le_mixed (univ : Finset α) (univ : Finset α) A
        (fun _ _ _ _ ↦ Real.sqrt_nonneg _) le_rfl (by norm_num : (1 : ℝ) ≤ 2)
      have hrhs_mink :
          (∑ y : α, (∑ x : α, A y x ^ (2 : ℝ)) ^ ((1 : ℝ) / 2)) ^ (1 / (1 : ℝ)) =
            bleiFracPhi b (insert r₀ S) s v' := by
        rw [div_one, Real.rpow_one]
        simp only [bleiFracPhi, hsS', ↓reduceDIte]
        refine sum_congr rfl fun y _ ↦ ?_
        rw [← Real.sqrt_eq_rpow]
        congr 1
        have hsq (x : α) :
            A y x ^ (2 : ℝ) = ∑ u' : (S.erase s) → α,
              b (glueCoord (insert r₀ S)
                (extendErase (insert r₀ S) s y (insertEraseEquiv hr₀ hsS (x, u'))) v') ^ 2 := by
          rw [Real.rpow_two]
          dsimp [A]
          rw [Real.sq_sqrt (sum_nonneg fun _ _ ↦ sq_nonneg _)]
          refine sum_congr rfl fun u' _ ↦ ?_
          rw [glueCoord_insert_extend hr₀ hsS]
        simp_rw [hsq]
        rw [← (insertEraseEquiv hr₀ hsS).sum_comp, Fintype.sum_prod_type]
      rw [hrhs_mink] at hmink
      have hsum_nn :
          0 ≤ ∑ x : α, (∑ y : α, A y x ^ (1 : ℝ)) ^ ((2 : ℝ) / (1 : ℝ)) :=
        sum_nonneg fun _ _ ↦
          Real.rpow_nonneg (sum_nonneg fun _ _ ↦ Real.rpow_nonneg (Real.sqrt_nonneg _) _) _
      have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hsum_nn _) hmink hθ_nonneg
      rwa [← Real.rpow_mul hsum_nn,
        show (1 / (2 : ℝ)) * θ = 1 / ((t : ℝ) + 1) by dsimp [θ]; field_simp] at hpow
    · have hsS' : s ∉ insert r₀ S := by simp [hsS, hsr₀]
      have hterm (x : α) :
          (bleiFracPhi b S s (splitRestEquiv hr₀ (x, v')) ^ θ) ^ expFn s =
            ∑ u : S → α,
              b (glueCoord (insert r₀ S) (insertSubEquiv hr₀ (x, u)) v') ^ 2 := by
        simp only [expFn, hsr₀, ↓reduceIte]
        rw [← Real.rpow_mul (bleiFracPhi_nonneg b S s _),
          show θ * ((t : ℝ) + 1) = 2 by dsimp [θ]; field_simp, Real.rpow_two]
        simp only [bleiFracPhi, hsS, ↓reduceDIte]
        rw [Real.sq_sqrt (sum_nonneg fun _ _ ↦ sq_nonneg _)]
        refine sum_congr rfl fun u _ ↦ ?_
        rw [glueCoord_insert hr₀]
      refine le_of_eq ?_
      simp_rw [hterm]
      simp only [expFn, hsr₀, ↓reduceIte, bleiFracPhi, hsS', ↓reduceDIte]
      have hsum_eq :
          (∑ x : α, ∑ u : S → α,
            b (glueCoord (insert r₀ S) (insertSubEquiv hr₀ (x, u)) v') ^ 2) =
            ∑ u : ↥(insert r₀ S) → α, b (glueCoord (insert r₀ S) u v') ^ 2 := by
        rw [← (insertSubEquiv hr₀).sum_comp, Fintype.sum_prod_type]
      rw [hsum_eq, Real.sqrt_eq_rpow,
        ← Real.rpow_mul (sum_nonneg fun _ _ ↦ sq_nonneg _)]
      congr 1
      dsimp [θ]
      field_simp

private lemma bleiFrac_loop {α : Type*} [Fintype α] {t : ℕ} (ht : 1 ≤ t)
    (b : (Fin t → α) → ℝ) (hb : ∀ i, 0 ≤ b i) (S : Finset (Fin t)) :
    ∑ i : Fin t → α, b i ^ bhExponent t ≤
      ∑ v : {r : Fin t // r ∉ S} → α,
        ∏ s : Fin t, bleiFracPhi b S s v ^ ((2 : ℝ) / ((t : ℝ) + 1)) := by
  induction S using Finset.induction with
  | empty =>
    let e : ({r : Fin t // r ∉ (∅ : Finset (Fin t))} → α) ≃ (Fin t → α) :=
      { toFun := fun v r ↦ v ⟨r, notMem_empty r⟩
        invFun := fun w r ↦ w r.val
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [← e.sum_comp]
    refine le_of_eq (sum_congr rfl fun v _ ↦ ?_)
    have hfactor (s : Fin t) : bleiFracPhi b ∅ s v = b (e v) := by
      simp only [bleiFracPhi, notMem_empty, ↓reduceDIte]
      have huniq :
          (univ : Finset (↥(∅ : Finset (Fin t)) → α)) =
            {fun r ↦ False.elim (notMem_empty r.val r.property)} := by
        ext u
        simp only [mem_univ, mem_singleton, true_iff]
        funext r
        exact False.elim (notMem_empty r.val r.property)
      rw [huniq, sum_singleton, Real.sqrt_sq (hb _)]
      rfl
    simp_rw [hfactor]
    rw [prod_const, card_univ, Fintype.card_fin, ← Real.rpow_natCast,
      ← Real.rpow_mul (hb (e v)), bhExponent_def]
    congr 1
    ring
  | insert r₀ S hr₀ ih =>
    exact ih.trans (bleiFrac_step ht b S r₀ hr₀)

/-- **Blei's `(ℓ₁, ℓ₂)` fractional mixed-norm inequality (powered form).**
For any finite index type `α`, any integer `t ≥ 1`, and any tensor `a : (Fin t → α) → ℝ`,
`∑ i, |a i| ^ bhExponent t ≤ ∏ s, (∑ x, √(∑ j, a (slice s x j) ^ 2)) ^ (2 / (t + 1))`, where
`TauCeti.bhExponent t = 2 * t / (t + 1)`. -/
theorem blei_l1_l2_rpow_le {α : Type*} [Fintype α] {t : ℕ} (ht : 1 ≤ t)
    (a : (Fin t → α) → ℝ) :
    ∑ i : Fin t → α, |a i| ^ TauCeti.bhExponent t ≤
      ∏ s : Fin t,
        (∑ x : α,
          Real.sqrt (∑ j : {r : Fin t // r ≠ s} → α,
            a (fun r ↦ if h : r = s then x else j ⟨r, h⟩) ^ 2)) ^
          ((2 : ℝ) / ((t : ℝ) + 1)) := by
  have hloop := bleiFrac_loop ht (fun i ↦ |a i|) (fun _ ↦ abs_nonneg _) univ
  let v₀ : {r : Fin t // r ∉ (univ : Finset (Fin t))} → α :=
    fun r ↦ False.elim (r.property (mem_univ r.val))
  have hv₀_uniq :
      (univ : Finset ({r : Fin t // r ∉ (univ : Finset (Fin t))} → α)) = {v₀} := by
    ext v
    simp only [mem_univ, mem_singleton, true_iff]
    funext r
    exact False.elim (r.property (mem_univ r.val))
  rw [hv₀_uniq, sum_singleton] at hloop
  refine hloop.trans_eq (prod_congr rfl fun s _ ↦ ?_)
  congr 1
  simp only [bleiFracPhi, mem_univ, ↓reduceDIte]
  refine sum_congr rfl fun x _ ↦ ?_
  congr 1
  let e : (((univ : Finset (Fin t)).erase s) → α) ≃ ({r : Fin t // r ≠ s} → α) :=
    Equiv.arrowCongr (univEraseEquiv s) (Equiv.refl α)
  refine Fintype.sum_equiv e _ _ fun u' ↦ ?_
  rw [sq_abs]
  congr 1
  congr 1
  funext r
  by_cases hrs : r = s
  · subst hrs; simp [glueCoord, extendErase]
  · simp [glueCoord, extendErase, hrs, e, univEraseEquiv]

/-- **Blei's `(ℓ₁, ℓ₂)` fractional mixed-norm inequality.**
For any finite index type `α`, any integer `t ≥ 1`, and any tensor `a : (Fin t → α) → ℝ`, the
`ℓ_{2t/(t+1)}` norm of `a` is bounded by the geometric mean of its `t` directional `(ℓ₁, ℓ₂)`
mixed norms. -/
theorem blei_l1_l2_mixed_norm_le {α : Type*} [Fintype α] {t : ℕ} (ht : 1 ≤ t)
    (a : (Fin t → α) → ℝ) :
    (∑ i : Fin t → α, |a i| ^ TauCeti.bhExponent t) ^ (1 / TauCeti.bhExponent t) ≤
      (∏ s : Fin t,
        ∑ x : α,
          Real.sqrt (∑ j : {r : Fin t // r ≠ s} → α,
            a (fun r ↦ if h : r = s then x else j ⟨r, h⟩) ^ 2)) ^
        (1 / (t : ℝ)) := by
  have hexp_pos : 0 < bhExponent t := bhExponent_pos ht
  have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr ht
  have hpow := Real.rpow_le_rpow
    (sum_nonneg fun i _ ↦ Real.rpow_nonneg (abs_nonneg (a i)) _)
    (blei_l1_l2_rpow_le ht a)
    (one_div_nonneg.2 hexp_pos.le)
  refine hpow.trans_eq ?_
  let F : Fin t → ℝ := fun s ↦
    ∑ x : α, Real.sqrt (∑ j : {r : Fin t // r ≠ s} → α,
      a (fun r ↦ if h : r = s then x else j ⟨r, h⟩) ^ 2)
  have hF_nn (s : Fin t) : 0 ≤ F s := sum_nonneg fun _ _ ↦ Real.sqrt_nonneg _
  change (∏ s : Fin t, F s ^ ((2 : ℝ) / ((t : ℝ) + 1))) ^ (1 / bhExponent t) =
    (∏ s : Fin t, F s) ^ (1 / (t : ℝ))
  rw [Real.finsetProd_rpow univ F (fun s _ ↦ hF_nn s),
    ← Real.rpow_mul (prod_nonneg fun s _ ↦ hF_nn s)]
  congr 1
  rw [bhExponent_def]
  have ht_ne : (t : ℝ) ≠ 0 := ht_pos.ne'
  field_simp

private lemma sum_slice_sq_eq_sum_filter {α : Type*} [Fintype α] [DecidableEq α]
    {t : ℕ} (a : (Fin t → α) → ℝ) (s : Fin t) (x : α) :
    (∑ j : {r : Fin t // r ≠ s} → α,
        a (fun r ↦ if h : r = s then x else j ⟨r, h⟩) ^ 2) =
      ∑ i ∈ Finset.univ.filter (fun i : Fin t → α ↦ i s = x), a i ^ 2 := by
  refine sum_bij (fun j _ r ↦ if h : r = s then x else j ⟨r, h⟩) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro j _
    simp
  · intro j₁ _ j₂ _ hj
    funext r
    have hval := congr_fun hj r.val
    simpa [r.property] using hval
  · intro i hi
    have his : i s = x := (mem_filter.mp hi).2
    refine ⟨fun r ↦ i r.val, mem_univ _, ?_⟩
    funext r
    by_cases hrs : r = s
    · subst hrs; simp [his]
    · simp [hrs]

/-- **Blei's `(ℓ₁, ℓ₂)` fractional mixed-norm inequality (slice-filter form).**
For any finite decidable-equality index type `α`, any integer `t ≥ 1`, and any tensor
`a : (Fin t → α) → ℝ`, the `ℓ_{2t/(t+1)}` norm of `a` is bounded by the geometric mean over
`s : Fin t` of `∑ x : α, √(∑_{i : i s = x} a i ^ 2)`. -/
theorem blei_l1_l2_mixed_norm_filter_le {α : Type*} [Fintype α] [DecidableEq α]
    {t : ℕ} (ht : 1 ≤ t) (a : (Fin t → α) → ℝ) :
    (∑ i : Fin t → α, |a i| ^ TauCeti.bhExponent t) ^ (1 / TauCeti.bhExponent t) ≤
      (∏ s : Fin t,
        ∑ x : α,
          Real.sqrt (∑ i ∈ Finset.univ.filter (fun i : Fin t → α ↦ i s = x), a i ^ 2)) ^
        (1 / (t : ℝ)) := by
  refine (blei_l1_l2_mixed_norm_le ht a).trans_eq ?_
  congr 1
  refine prod_congr rfl fun s _ ↦ sum_congr rfl fun x _ ↦ ?_
  rw [sum_slice_sq_eq_sum_filter]

/-! ### Section 3: Base case, coordinate-basis attainment, and `2 × 2` witnesses -/

/-- **Exact `t = 1` reduction to the `ℓ₁` norm.**
At `t = 1`, `TauCeti.bhExponent 1 = 1` and both sides of `Real.blei_l1_l2_mixed_norm_le`
collapse identically to `∑ x : α, |a (fun _ ↦ x)|`. -/
theorem blei_l1_l2_mixed_norm_fin_one_eq {α : Type*} [Fintype α]
    (a : (Fin 1 → α) → ℝ) :
    (∑ i : Fin 1 → α, |a i| ^ TauCeti.bhExponent 1) ^ (1 / TauCeti.bhExponent 1) =
        ∑ x : α, |a (fun _ ↦ x)| ∧
      (∏ s : Fin 1,
        ∑ x : α,
          Real.sqrt (∑ j : {r : Fin 1 // r ≠ s} → α,
            a (fun r ↦ if h : r = s then x else j ⟨r, h⟩) ^ 2)) ^
        (1 / ((1 : ℕ) : ℝ)) =
        ∑ x : α, |a (fun _ ↦ x)| := by
  constructor
  · simp only [bhExponent_one, div_one, Real.rpow_one]
    let e : α ≃ (Fin 1 → α) :=
      { toFun := fun x _ ↦ x
        invFun := fun i ↦ i 0
        left_inv := fun _ ↦ rfl
        right_inv := fun i ↦ funext fun r ↦ congrArg i (Subsingleton.elim 0 r) }
    exact (e.sum_comp fun i ↦ |a i|).symm
  · rw [Nat.cast_one, div_one, Real.rpow_one, Fin.prod_univ_one]
    refine sum_congr rfl fun x _ ↦ ?_
    let j₀ : {r : Fin 1 // r ≠ 0} → α :=
      fun r ↦ False.elim (r.property (Subsingleton.elim r.val 0))
    have hj₀_uniq : (univ : Finset ({r : Fin 1 // r ≠ 0} → α)) = {j₀} := by
      ext j
      simp only [mem_univ, mem_singleton, true_iff]
      funext r
      exact False.elim (r.property (Subsingleton.elim r.val 0))
    rw [hj₀_uniq, sum_singleton]
    have hfn : (fun r : Fin 1 ↦ if h : r = 0 then x else j₀ ⟨r, h⟩) = fun _ ↦ x := by
      funext r
      simp [Subsingleton.elim r 0]
    rw [hfn, Real.sqrt_sq_eq_abs]

/-- **Exact attainment on scaled coordinate basis tensors in every dimension `t ≥ 1`.**
For any finite decidable-equality type `α`, any `t ≥ 1`, any index tuple `i₀ : Fin t → α`,
and any scalar `c : ℝ`, the basis tensor `fun i ↦ if i = i₀ then c else 0` evaluates to `|c|`
on both sides of `Real.blei_l1_l2_mixed_norm_le`. -/
theorem blei_l1_l2_mixed_norm_basis_eq {α : Type*} [Fintype α] [DecidableEq α]
    {t : ℕ} (ht : 1 ≤ t) (i₀ : Fin t → α) (c : ℝ) :
    (∑ i : Fin t → α,
        |(if i = i₀ then c else 0)| ^ TauCeti.bhExponent t) ^
      (1 / TauCeti.bhExponent t) = |c| ∧
      (∏ s : Fin t,
        ∑ x : α,
          Real.sqrt (∑ j : {r : Fin t // r ≠ s} → α,
            (if (fun r ↦ if h : r = s then x else j ⟨r, h⟩) = i₀ then c else 0) ^ 2)) ^
        (1 / (t : ℝ)) = |c| := by
  have hexp_pos : 0 < bhExponent t := bhExponent_pos ht
  have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr ht
  constructor
  · have hsum :
        (∑ i : Fin t → α, |(if i = i₀ then c else 0)| ^ bhExponent t) =
          |c| ^ bhExponent t := by
      rw [sum_eq_single i₀]
      · simp
      · intro i _ hne
        simp [hne, Real.zero_rpow hexp_pos.ne']
      · intro hi₀
        exact False.elim (hi₀ (mem_univ i₀))
    rw [hsum, ← Real.rpow_mul (abs_nonneg c), mul_one_div_cancel hexp_pos.ne', Real.rpow_one]
  · have hslice (s : Fin t) :
        (∑ x : α,
          Real.sqrt (∑ j : {r : Fin t // r ≠ s} → α,
            (if (fun r ↦ if h : r = s then x else j ⟨r, h⟩) = i₀ then c else 0) ^ 2)) =
          |c| := by
      simp_rw [sum_slice_sq_eq_sum_filter (fun i ↦ if i = i₀ then c else 0) s]
      rw [sum_eq_single (i₀ s)]
      · have hinner :
            (∑ i ∈ univ.filter (fun i : Fin t → α ↦ i s = i₀ s),
                (if i = i₀ then c else 0) ^ 2) = c ^ 2 := by
          rw [sum_eq_single i₀]
          · simp
          · intro i _ hne
            simp [hne]
          · intro hi₀
            exact False.elim (hi₀ (mem_filter.mpr ⟨mem_univ i₀, rfl⟩))
        rw [hinner, Real.sqrt_sq_eq_abs]
      · intro x _ hne
        have hzero :
            (∑ i ∈ univ.filter (fun i : Fin t → α ↦ i s = x),
                (if i = i₀ then c else 0) ^ 2) = 0 := by
          refine sum_eq_zero fun i hi ↦ ?_
          have hne_i : i ≠ i₀ := fun h ↦ hne ((mem_filter.mp hi).2.symm.trans (congr_fun h s))
          simp [hne_i]
        rw [hzero, Real.sqrt_zero]
      · intro hi₀s
        exact False.elim (hi₀s (mem_univ (i₀ s)))
    simp_rw [hslice]
    rw [prod_const, card_univ, Fintype.card_fin, ← Real.rpow_natCast,
      ← Real.rpow_mul (abs_nonneg c), mul_one_div_cancel ht_pos.ne', Real.rpow_one]

private def finTwoPairEquiv : (Fin 2 × Fin 2) ≃ (Fin 2 → Fin 2) where
  toFun p r := if r = 0 then p.1 else p.2
  invFun i := (i 0, i 1)
  left_inv p := by simp
  right_inv i := by funext r; fin_cases r <;> simp

/-- **Explicit `2 × 2` equality and strict-separation witnesses.**
1. On `Fin 2 → Fin 2`, the all-ones tensor `fun _ ↦ 1` attains equality in
   `Real.blei_l1_l2_mixed_norm_le` at `t = 2`, with both sides equal to
   `4 ^ (3 / 4) = 2 * √2`.
2. The signed `2 × 2` tensor `a(0, 0) = 1`, `a(0, 1) = 1`, `a(1, 0) = -1`, `a(1, 1) = 0`
   satisfies strict inequality `(3 : ℝ) ^ (3 / 4 : ℝ) < √2 + 1` between the two sides. -/
theorem blei_l1_l2_mixed_norm_fin_two_witness :
    (∑ _ : Fin 2 → Fin 2, |(1 : ℝ)| ^ TauCeti.bhExponent 2) ^
        (1 / TauCeti.bhExponent 2) = 2 * Real.sqrt 2 ∧
      (∏ s : Fin 2,
        ∑ x : Fin 2,
          Real.sqrt (∑ j : {r : Fin 2 // r ≠ s} → Fin 2,
            ((fun _ : Fin 2 → Fin 2 ↦ (1 : ℝ))
              (fun r ↦ if h : r = s then x else j ⟨r, h⟩)) ^ 2)) ^
        (1 / ((2 : ℕ) : ℝ)) = 2 * Real.sqrt 2 ∧
      (let a : (Fin 2 → Fin 2) → ℝ := fun i ↦ if i 0 = 0 then 1 else if i 1 = 0 then -1 else 0
       (∑ i : Fin 2 → Fin 2, |a i| ^ TauCeti.bhExponent 2) ^ (1 / TauCeti.bhExponent 2) <
         (∏ s : Fin 2,
           ∑ x : Fin 2,
             Real.sqrt (∑ j : {r : Fin 2 // r ≠ s} → Fin 2,
               a (fun r ↦ if h : r = s then x else j ⟨r, h⟩) ^ 2)) ^
           (1 / ((2 : ℕ) : ℝ))) := by
  refine ⟨?_, ?_, ?_⟩
  · simp_rw [abs_one]
    exact blei_mixed_norm_fin_two_eq.1
  · dsimp only
    have hslice (s : Fin 2) :
        (∑ _ : {r : Fin 2 // r ≠ s} → Fin 2, (1 : ℝ) ^ 2) = 2 := by
      have h := sum_slice_sq_eq_sum_filter (fun _ : Fin 2 → Fin 2 ↦ (1 : ℝ)) s 0
      rw [h, sum_filter, ← finTwoPairEquiv.sum_comp, Fintype.sum_prod_type,
        Fin.sum_univ_two, Fin.sum_univ_two]
      fin_cases s <;> norm_num [finTwoPairEquiv]
    simp_rw [hslice]
    rw [Fin.prod_univ_two, Fin.sum_univ_two]
    have hnn : 0 ≤ Real.sqrt 2 + Real.sqrt 2 := by positivity
    rw [← sq, Nat.cast_ofNat, ← Real.sqrt_eq_rpow, Real.sqrt_sq hnn]
    ring
  · dsimp only
    let a : (Fin 2 → Fin 2) → ℝ := fun i ↦ if i 0 = 0 then 1 else if i 1 = 0 then -1 else 0
    change (∑ i : Fin 2 → Fin 2, |a i| ^ bhExponent 2) ^ (1 / bhExponent 2) <
      (∏ s : Fin 2,
        ∑ x : Fin 2,
          Real.sqrt (∑ j : {r : Fin 2 // r ≠ s} → Fin 2,
            a (fun r ↦ if h : r = s then x else j ⟨r, h⟩) ^ 2)) ^ (1 / ((2 : ℕ) : ℝ))
    have hlhs :
        (∑ i : Fin 2 → Fin 2, |a i| ^ bhExponent 2) ^ (1 / bhExponent 2) =
          (3 : ℝ) ^ (3 / 4 : ℝ) := by
      rw [← finTwoPairEquiv.sum_comp, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two]
      norm_num [finTwoPairEquiv, a, bhExponent_two]
    have hrhs :
        (∏ s : Fin 2,
          ∑ x : Fin 2,
            Real.sqrt (∑ j : {r : Fin 2 // r ≠ s} → Fin 2,
              a (fun r ↦ if h : r = s then x else j ⟨r, h⟩) ^ 2)) ^ (1 / ((2 : ℕ) : ℝ)) =
          Real.sqrt 2 + 1 := by
      simp_rw [sum_slice_sq_eq_sum_filter a]
      have hf (s x : Fin 2) :
          (∑ i ∈ univ.filter (fun i : Fin 2 → Fin 2 ↦ i s = x), a i ^ 2) =
            if x = 0 then 2 else 1 := by
        rw [sum_filter, ← finTwoPairEquiv.sum_comp, Fintype.sum_prod_type,
          Fin.sum_univ_two, Fin.sum_univ_two]
        fin_cases s <;> fin_cases x <;> norm_num [finTwoPairEquiv, a]
      simp_rw [hf]
      have h0 : (if (0 : Fin 2) = 0 then (2 : ℝ) else 1) = 2 := rfl
      have h1 : (if (1 : Fin 2) = 0 then (2 : ℝ) else 1) = 1 := by norm_num
      rw [Fin.prod_univ_two, Fin.sum_univ_two, h0, h1, Real.sqrt_one, ← sq, Nat.cast_ofNat,
        ← Real.sqrt_eq_rpow, Real.sqrt_sq (by positivity)]
    rw [hlhs, hrhs]
    have hpow4_lhs : ((3 : ℝ) ^ (3 / 4 : ℝ)) ^ (4 : ℕ) = 27 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      norm_num
    have hpow4_rhs : 27 < (Real.sqrt 2 + 1) ^ (4 : ℕ) := by
      have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
      have h1 : 1 < Real.sqrt 2 := (Real.lt_sqrt zero_le_one).2 (by norm_num)
      nlinarith
    exact lt_of_pow_lt_pow_left₀ 4 (by positivity) (hpow4_lhs.symm ▸ hpow4_rhs)

end Real

end
