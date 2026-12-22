module

public import PaperLib.Combinatorics.SimpleGraph.Pseudosimilarity.Basic

import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

/-!
# Eight-Vertex Lower Bound for Pseudosimilar Vertices in Simple Graphs

This module proves the classical theorem of Harary and Palmer (1966) and Kimble, Schwenk, and
Stockmeyer (1981) that no finite simple graph on at most `7` vertices admits a pair of
pseudosimilar vertices (`SimpleGraph.not_isPseudosimilar_of_card_le_seven`,
`SimpleGraph.not_hasPseudosimilarMate_of_card_le_seven`), and exhibits the sharp `8`-vertex
asymmetric witness `SimpleGraph.hararyPalmerEightGraph` in which vertices `0` and `1` are
pseudosimilar (`SimpleGraph.hararyPalmerEightGraph_isAsymmetric`,
`SimpleGraph.hararyPalmerEightGraph_isPseudosimilar`,
`SimpleGraph.hararyPalmerEightGraph_hasPseudosimilarMate`). All results are proved under standard
Lean axioms.

## Main declarations

- **Seven-vertex impossibility theorem**: `SimpleGraph.not_isPseudosimilar_of_card_le_seven`,
  `SimpleGraph.not_hasPseudosimilarMate_of_card_le_seven`.
- **Sharpness at eight vertices**: `SimpleGraph.hararyPalmerEightGraph`,
  `SimpleGraph.hararyPalmerEightGraph_def`, `SimpleGraph.instDecidableRelHararyPalmerEightGraphAdj`,
  `SimpleGraph.hararyPalmerEightGraph_isAsymmetric`,
  `SimpleGraph.hararyPalmerEightGraph_isPseudosimilar`,
  `SimpleGraph.hararyPalmerEightGraph_hasPseudosimilarMate`.

## References

* Sergey Ivanov, *Graphs with Long Pseudosimilarity Chains under Consecutive Vertex Deletions*,
  arXiv:2609.00394 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace SimpleGraph

section SmallGraphsLowerBound

private def isoPow {V : Type*} {G : SimpleGraph V} (σ : G ≃g G) : ℕ → (G ≃g G)
  | 0 => Iso.refl
  | m + 1 => (isoPow σ m).trans σ

private lemma isoPow_succ {V : Type*} {G : SimpleGraph V} (σ : G ≃g G) (m : ℕ) (x : V) :
    isoPow σ (m + 1) x = σ (isoPow σ m x) := rfl

private lemma iterate_iso_symm_apply {V : Type*} {G : SimpleGraph V} (σ : G ≃g G) :
    ∀ (m : ℕ) (x : V), σ.symm^[m] (isoPow σ m x) = x
  | 0, _ => rfl
  | m + 1, x => by
    rw [isoPow_succ, Function.iterate_succ_apply, σ.symm_apply_apply]
    exact iterate_iso_symm_apply σ m x

private lemma exists_iterate_eq_self {α : Type*} [Finite α] (e : α ≃ α) (x : α) :
    ∃ m : ℕ, 0 < m ∧ e^[m] x = x := by
  let instFin : Fintype α := Fintype.ofFinite α
  have hlt : Fintype.card α < Fintype.card (Fin (Fintype.card α + 1)) := by simp
  obtain ⟨i, j, hij, heq⟩ :=
    Fintype.exists_ne_map_eq_of_card_lt (fun t : Fin (Fintype.card α + 1) ↦ e^[t.val] x) hlt
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with ilt | jlt
  · rw [← Nat.add_sub_of_le ilt.le, Function.iterate_add_apply] at heq
    exact ⟨j.val - i.val, Nat.sub_pos_of_lt ilt, (e.injective.iterate i.val heq).symm⟩
  · rw [← Nat.add_sub_of_le jlt.le, Function.iterate_add_apply] at heq
    exact ⟨i.val - j.val, Nat.sub_pos_of_lt jlt, e.injective.iterate j.val heq⟩

private lemma exists_dihedral_fix_zmod3 (f : ZMod 3 → Bool) :
    ∃ a : ZMod 3, ∀ x : ZMod 3, f x = f (a - x) := by
  revert f; decide

private lemma exists_dihedral_fix_zmod4 (f : ZMod 4 → Bool) :
    ∃ a : ZMod 4, ∀ x : ZMod 4, f x = f (a - x) := by
  revert f; decide

private lemma exists_dihedral_fix_zmod5 (f : ZMod 5 → Bool) :
    ∃ a : ZMod 5, ∀ x : ZMod 5, f x = f (a - x) := by
  revert f; decide

private lemma exists_dihedral_fix_zmod (r : ℕ) (hr3 : 3 ≤ r) (hr5 : r ≤ 5)
    (S : ZMod r → Prop) : ∃ a : ZMod r, ∀ x : ZMod r, S x ↔ S (a - x) := by
  classical
  interval_cases r
  · obtain ⟨a, ha⟩ := exists_dihedral_fix_zmod3 (fun x ↦ decide (S x))
    exact ⟨a, fun x ↦ by simpa using congrArg (· = true) (ha x)⟩
  · obtain ⟨a, ha⟩ := exists_dihedral_fix_zmod4 (fun x ↦ decide (S x))
    exact ⟨a, fun x ↦ by simpa using congrArg (· = true) (ha x)⟩
  · obtain ⟨a, ha⟩ := exists_dihedral_fix_zmod5 (fun x ↦ decide (S x))
    exact ⟨a, fun x ↦ by simpa using congrArg (· = true) (ha x)⟩

private lemma perm_sq_eq_self_of_card_le_two {D : Type*} [Fintype D]
    (hD : Fintype.card D ≤ 2) (π : D ≃ D) (d : D) : π (π d) = d := by
  classical
  by_cases h1 : π d = d
  · rw [h1, h1]
  · by_contra h2
    have h3 : π (π d) ≠ π d := fun h ↦ h1 (π.injective h)
    have hcard : ({d, π d, π (π d)} : Finset D).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [Ne.symm h3]
      · simp [Ne.symm h1, Ne.symm h2]
    have hle := Finset.card_le_univ ({d, π d, π (π d)} : Finset D)
    omega

private lemma orb_toeplitz {C : Type*} {H : SimpleGraph C} (σ : H ≃g H)
    {r : ℕ} [NeZero r] (orb : ZMod r → C) (horb : ∀ z : ZMod r, σ (orb z) = orb (z + 1))
    (x y : ZMod r) : H.Adj (orb x) (orb y) ↔ H.Adj (orb 0) (orb (y - x)) := by
  have hshift : ∀ (m : ℕ) (u v : ZMod r),
      H.Adj (orb (u + m)) (orb (v + m)) ↔ H.Adj (orb u) (orb v) := by
    intro m
    induction m with
    | zero => intro u v; simp
    | succ m ih =>
      intro u v
      rw [Nat.cast_add, Nat.cast_one, ← add_assoc, ← add_assoc, ← horb, ← horb, σ.map_rel_iff]
      exact ih u v
  simpa [ZMod.natCast_zmod_val] using hshift x.val 0 (y - x)

private lemma orb_refl_adj {C : Type*} {H : SimpleGraph C} (σ : H ≃g H)
    {r : ℕ} [NeZero r] (orb : ZMod r → C) (horb : ∀ z : ZMod r, σ (orb z) = orb (z + 1))
    (a x y : ZMod r) : H.Adj (orb (a - x)) (orb (a - y)) ↔ H.Adj (orb x) (orb y) := by
  rw [orb_toeplitz σ orb horb (a - x) (a - y), orb_toeplitz σ orb horb x y]
  have hneg : ∀ d : ZMod r, H.Adj (orb 0) (orb (-d)) ↔ H.Adj (orb 0) (orb d) := by
    intro d
    rw [H.adj_comm (orb 0) (orb d), orb_toeplitz σ orb horb d 0, zero_sub]
  have hsub : (a - y) - (a - x) = -(y - x) := by ring
  rw [hsub]
  exact hneg (y - x)

private noncomputable def sumComplEquiv {α β : Type*} (f : α → β) (hf : Function.Injective f) :
    α ⊕ ↥(Set.range f)ᶜ ≃ β where
  toFun
    | Sum.inl a => f a
    | Sum.inr b => b.val
  invFun b := by
    classical
    exact if hb : ∃ a, f a = b then Sum.inl hb.choose else Sum.inr ⟨b, fun h ↦ hb h⟩
  left_inv x := by
    classical
    rcases x with a | ⟨b, hb⟩
    · dsimp only
      split_ifs with ha
      · exact congrArg Sum.inl (hf ha.choose_spec)
      · exact absurd ⟨a, rfl⟩ ha
    · dsimp only
      split_ifs with ha
      · exact absurd ha hb
      · rfl
  right_inv b := by
    classical
    dsimp only
    split_ifs with hb
    · exact hb.choose_spec
    · rfl

private lemma cross_adj_const_of_two_cycle {C : Type*} {H : SimpleGraph C} (σ : H ≃g H)
    {r : ℕ} (hr : r = 3) (orb : ZMod r → C) (horb : ∀ z : ZMod r, σ (orb z) = orb (z + 1))
    (d : C) (hd2 : σ (σ d) = d) (z : ZMod r) : H.Adj d (orb z) ↔ H.Adj d (orb 0) := by
  subst hr
  have hstep2 : ∀ x : ZMod 3, H.Adj d (orb (x + 2)) ↔ H.Adj d (orb x) := by
    intro x
    have h2 : orb (x + 2) = σ (σ (orb x)) := by
      rw [horb, horb, add_assoc]
      norm_num
    rw [h2]
    nth_rw 1 [← hd2]
    rw [σ.map_rel_iff, σ.map_rel_iff]
  fin_cases z
  · exact Iff.rfl
  · exact (hstep2 2).trans (hstep2 0)
  · exact hstep2 0

private lemma exists_dihedral_reflection_le_five {C : Type*} [Fintype C]
    (hC : Fintype.card C ≤ 5) (H : SimpleGraph C) (σ : H ≃g H) (S : C → Prop) :
    ∃ τ₀ : H ≃g H, (∀ c : C, τ₀ (σ c) = σ.symm (τ₀ c)) ∧ (∀ c : C, S c ↔ S (τ₀ c)) := by
  classical
  by_cases hinv : ∀ c : C, σ (σ c) = c
  · refine ⟨Iso.refl, fun c ↦ ?_, fun _ ↦ Iff.rfl⟩
    change σ c = σ.symm c
    exact (σ.symm_apply_eq.mpr (hinv c).symm).symm
  · push Not at hinv
    obtain ⟨x₀, hx₀⟩ := hinv
    have hper := exists_iterate_eq_self σ.toEquiv x₀
    let r : ℕ := Nat.find hper
    have hr_pos : 0 < r := (Nat.find_spec hper).1
    have hr_eq : σ^[r] x₀ = x₀ := (Nat.find_spec hper).2
    have hr_min : ∀ m : ℕ, 0 < m → m < r → σ^[m] x₀ ≠ x₀ :=
      fun m hm1 hm2 h ↦ Nat.find_min hper hm2 ⟨hm1, h⟩
    have hr3 : 3 ≤ r := by
      by_contra! hlt
      have hr12 : r = 1 ∨ r = 2 := by omega
      rcases hr12 with hr1 | hr2
      · have h1 : σ x₀ = x₀ := by simpa [hr1] using hr_eq
        exact hx₀ (by rw [h1, h1])
      · have h2 : σ (σ x₀) = x₀ := by simpa [hr2] using hr_eq
        exact hx₀ h2
    have instNeZero : NeZero r := ⟨by omega⟩
    let orb : ZMod r → C := fun z ↦ σ^[z.val] x₀
    have horb_inj : Function.Injective orb := by
      intro z₁ z₂ hz
      apply ZMod.val_injective
      rcases lt_trichotomy z₁.val z₂.val with hlt | heq | hgt
      · have hlt2 : z₂.val < r := ZMod.val_lt z₂
        have hdiff : σ^[z₂.val - z₁.val] x₀ = x₀ := by
          have hiter : σ^[z₁.val] x₀ = σ^[z₂.val] x₀ := hz
          rw [← Nat.add_sub_of_le hlt.le, Function.iterate_add_apply] at hiter
          exact (σ.injective.iterate z₁.val hiter).symm
        exact absurd hdiff (hr_min (z₂.val - z₁.val) (by omega) (by omega))
      · exact heq
      · have hlt1 : z₁.val < r := ZMod.val_lt z₁
        have hdiff : σ^[z₁.val - z₂.val] x₀ = x₀ := by
          have hiter : σ^[z₁.val] x₀ = σ^[z₂.val] x₀ := hz
          rw [← Nat.add_sub_of_le hgt.le, Function.iterate_add_apply] at hiter
          exact σ.injective.iterate z₂.val hiter
        exact absurd hdiff (hr_min (z₁.val - z₂.val) (by omega) (by omega))
    have horb_step : ∀ z : ZMod r, σ (orb z) = orb (z + 1) := by
      intro z
      have h1 : (1 : ZMod r).val = 1 := by
        rw [← Nat.cast_one, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
      have hval : (z + 1).val = (z.val + 1) % r := by
        rw [ZMod.val_add, h1]
      have hzlt : z.val < r := ZMod.val_lt z
      by_cases hsucc : z.val + 1 < r
      · have hval' : (z + 1).val = z.val + 1 := by rw [hval, Nat.mod_eq_of_lt hsucc]
        simp only [orb, hval', Function.iterate_succ_apply']
      · have hzeq : z.val + 1 = r := by omega
        have hval' : (z + 1).val = 0 := by rw [hval, hzeq, Nat.mod_self]
        simp only [orb, hval', Function.iterate_zero, id_eq]
        rw [← Function.iterate_succ_apply' (f := ⇑σ), Nat.succ_eq_add_one, hzeq, hr_eq]
    have horb_symm : ∀ z : ZMod r, σ.symm (orb z) = orb (z - 1) := by
      intro z
      exact σ.symm_apply_eq.mpr (by simpa using (horb_step (z - 1)).symm)
    let D := ↥(Set.range orb)ᶜ
    let e : ZMod r ⊕ D ≃ C := sumComplEquiv orb horb_inj
    have hcard_sum : Fintype.card C = r + Fintype.card D := by
      simpa [ZMod.card] using Fintype.card_congr e.symm
    have hr5 : r ≤ 5 := by omega
    have hD_card : Fintype.card D ≤ 2 := by omega
    have hσ_mem_D : ∀ c : C, c ∉ Set.range orb → σ c ∉ Set.range orb := by
      rintro c hc ⟨z, hz⟩
      apply hc
      refine ⟨z - 1, ?_⟩
      rw [← horb_symm, hz, σ.symm_apply_apply]
    have hσ_symm_mem_D : ∀ c : C, c ∉ Set.range orb → σ.symm c ∉ Set.range orb := by
      rintro c hc ⟨z, hz⟩
      apply hc
      refine ⟨z + 1, ?_⟩
      rw [← horb_step, hz, σ.apply_symm_apply]
    let σD : D ≃ D :=
      { toFun := fun d ↦ ⟨σ d.val, hσ_mem_D d.val d.property⟩
        invFun := fun d ↦ ⟨σ.symm d.val, hσ_symm_mem_D d.val d.property⟩
        left_inv := fun d ↦ Subtype.ext (σ.symm_apply_apply d.val)
        right_inv := fun d ↦ Subtype.ext (σ.apply_symm_apply d.val) }
    have hσD_sq : ∀ d : D, σ (σ d.val) = d.val :=
      fun d ↦ congrArg Subtype.val (perm_sq_eq_self_of_card_le_two hD_card σD d)
    have hcross_const : ∀ (d : D) (z : ZMod r), H.Adj d.val (orb z) ↔ H.Adj d.val (orb 0) := by
      intro d z
      by_cases hfix : σ d.val = d.val
      · have hnat : ∀ m : ℕ, H.Adj d.val (orb m) ↔ H.Adj d.val (orb 0) := by
          intro m
          induction m with
          | zero => simp
          | succ m ih =>
            rw [Nat.cast_add, Nat.cast_one, ← horb_step]
            nth_rw 1 [← hfix]
            rw [σ.map_rel_iff]
            exact ih
        simpa [ZMod.natCast_zmod_val] using hnat z.val
      · have hneD : σD d ≠ d := fun h ↦ hfix (congrArg Subtype.val h)
        have hD2 : 2 ≤ Fintype.card D := by
          have h2 : ({d, σD d} : Finset D).card = 2 := by
            rw [Finset.card_insert_of_notMem, Finset.card_singleton]
            simp [Ne.symm hneD]
          exact h2 ▸ Finset.card_le_univ _
        have hr_eq3 : r = 3 := by omega
        exact cross_adj_const_of_two_cycle σ hr_eq3 orb horb_step d.val (hσD_sq d) z
    obtain ⟨a, ha⟩ := exists_dihedral_fix_zmod r hr3 hr5 (fun z ↦ S (orb z))
    let τSum : ZMod r ⊕ D ≃ ZMod r ⊕ D :=
      { toFun := Sum.elim (fun z ↦ Sum.inl (a - z)) Sum.inr
        invFun := Sum.elim (fun z ↦ Sum.inl (a - z)) Sum.inr
        left_inv := fun x ↦ by rcases x with z | d <;> simp
        right_inv := fun x ↦ by rcases x with z | d <;> simp }
    let τEquiv : C ≃ C := e.symm.trans (τSum.trans e)
    have hτ_orb : ∀ z : ZMod r, τEquiv (orb z) = orb (a - z) := by
      intro z
      change e (τSum (e.symm (e (Sum.inl z)))) = orb (a - z)
      rw [e.symm_apply_apply]
      rfl
    have hτ_D : ∀ d : D, τEquiv d.val = d.val := by
      intro d
      change e (τSum (e.symm (e (Sum.inr d)))) = d.val
      rw [e.symm_apply_apply]
      rfl
    have hτ_adj : ∀ x y : C, H.Adj (τEquiv x) (τEquiv y) ↔ H.Adj x y := by
      intro x y
      obtain ⟨u, rfl⟩ := e.surjective x
      obtain ⟨v, rfl⟩ := e.surjective y
      rcases u with z₁ | d₁ <;> rcases v with z₂ | d₂
      · change H.Adj (τEquiv (orb z₁)) (τEquiv (orb z₂)) ↔ H.Adj (orb z₁) (orb z₂)
        rw [hτ_orb, hτ_orb]
        exact orb_refl_adj σ orb horb_step a z₁ z₂
      · change H.Adj (τEquiv (orb z₁)) (τEquiv d₂.val) ↔ H.Adj (orb z₁) d₂.val
        rw [hτ_orb, hτ_D, H.adj_comm (orb (a - z₁)) d₂.val, H.adj_comm (orb z₁) d₂.val]
        exact (hcross_const d₂ (a - z₁)).trans (hcross_const d₂ z₁).symm
      · change H.Adj (τEquiv d₁.val) (τEquiv (orb z₂)) ↔ H.Adj d₁.val (orb z₂)
        rw [hτ_D, hτ_orb]
        exact (hcross_const d₁ (a - z₂)).trans (hcross_const d₁ z₂).symm
      · change H.Adj (τEquiv d₁.val) (τEquiv d₂.val) ↔ H.Adj d₁.val d₂.val
        rw [hτ_D, hτ_D]
    refine ⟨⟨τEquiv, fun {x y} ↦ hτ_adj x y⟩, fun c ↦ ?_, fun c ↦ ?_⟩
    · obtain ⟨u, rfl⟩ := e.surjective c
      rcases u with z | d
      · change τEquiv (σ (orb z)) = σ.symm (τEquiv (orb z))
        rw [horb_step, hτ_orb, hτ_orb, horb_symm]
        congr 1
        ring
      · change τEquiv (σ d.val) = σ.symm (τEquiv d.val)
        let d' : D := ⟨σ d.val, hσ_mem_D d.val d.property⟩
        change τEquiv d'.val = σ.symm (τEquiv d.val)
        rw [hτ_D d', hτ_D d]
        exact (σ.symm_apply_eq.mpr (hσD_sq d).symm).symm
    · obtain ⟨u, rfl⟩ := e.surjective c
      rcases u with z | d
      · change S (orb z) ↔ S (τEquiv (orb z))
        rw [hτ_orb]
        exact ha z
      · change S d.val ↔ S (τEquiv d.val)
        rw [hτ_D]

private lemma palindromic_reversal_iso {n k : ℕ} (G : SimpleGraph (Fin n))
    (w : Fin (k + 1) → Fin n) (hw_inj : Function.Injective w)
    (hw_toep : ∀ i j : Fin (k + 1), i.val ≤ j.val →
      (G.Adj (w i) (w j) ↔ G.Adj (w 0) (w ⟨j.val - i.val, by omega⟩)))
    (σ : G.induce (Set.range w)ᶜ ≃g G.induce (Set.range w)ᶜ)
    (hcross : ∀ (j : Fin (k + 1)) (c : ↥(Set.range w)ᶜ),
      G.Adj (w j) c.val ↔ G.Adj (w 0) ((σ.symm^[j.val] c).val))
    (τ : G.induce (Set.range w)ᶜ ≃g G.induce (Set.range w)ᶜ)
    (hτ_comm : ∀ c : ↥(Set.range w)ᶜ, τ (σ c) = σ.symm (τ c))
    (hτ_adj : ∀ c : ↥(Set.range w)ᶜ,
      G.Adj (w 0) c.val ↔ G.Adj (w 0) ((σ.symm^[k] (τ c)).val)) :
    ∃ ρ : G ≃g G, ρ (w 0) = w ⟨k, Nat.lt_succ_self k⟩ := by
  let C := ↥(Set.range w)ᶜ
  have hτ_symm : ∀ c : C, τ (σ.symm c) = σ (τ c) := by
    intro c
    have h := congrArg σ (hτ_comm (σ.symm c))
    simpa using h.symm
  have hτ_iter : ∀ (m : ℕ) (c : C), τ (σ.symm^[m] c) = isoPow σ m (τ c) := by
    intro m
    induction m with
    | zero => intro c; rfl
    | succ m ih =>
      intro c
      rw [Function.iterate_succ_apply', hτ_symm, ih, isoPow_succ]
  have hσ_cancel : ∀ (a b : ℕ), b ≤ a → ∀ c : C,
      σ.symm^[a] (isoPow σ b c) = σ.symm^[a - b] c := by
    intro a b hba c
    have hadd : a = (a - b) + b := (Nat.sub_add_cancel hba).symm
    nth_rw 1 [hadd]
    rw [Function.iterate_add_apply, iterate_iso_symm_apply]
  let rev : Fin (k + 1) → Fin (k + 1) := fun i ↦ ⟨k - i.val, by omega⟩
  have hrev_adj : ∀ i j : Fin (k + 1), G.Adj (w (rev i)) (w (rev j)) ↔ G.Adj (w i) (w j) := by
    intro i j
    rcases lt_trichotomy i.val j.val with hij | heq | hji
    · have hrev_lt : (rev j).val ≤ (rev i).val := by simp [rev]; omega
      rw [G.adj_comm (w (rev i)) (w (rev j)), hw_toep (rev j) (rev i) hrev_lt,
        hw_toep i j hij.le]
      have hidx : (⟨(rev i).val - (rev j).val, by omega⟩ : Fin (k + 1)) =
          ⟨j.val - i.val, by omega⟩ := Fin.ext (by simp [rev]; omega)
      rw [hidx]
    · have hij_eq : i = j := Fin.ext heq
      subst hij_eq
      simp
    · have hrev_lt : (rev i).val ≤ (rev j).val := by simp [rev]; omega
      rw [hw_toep (rev i) (rev j) hrev_lt, G.adj_comm (w i) (w j), hw_toep j i hji.le]
      have hidx : (⟨(rev j).val - (rev i).val, by omega⟩ : Fin (k + 1)) =
          ⟨i.val - j.val, by omega⟩ := Fin.ext (by simp [rev]; omega)
      rw [hidx]
  have hcross_rev : ∀ (i : Fin (k + 1)) (c : C),
      G.Adj (w (rev i)) (τ c).val ↔ G.Adj (w i) c.val := by
    intro i c
    rw [hcross (rev i) (τ c)]
    have hshift : σ.symm^[(rev i).val] (τ c) = σ.symm^[k] (τ (σ.symm^[i.val] c)) := by
      rw [hτ_iter i.val c]
      exact (hσ_cancel k i.val (by omega) (τ c)).symm
    change G.Adj (w 0) (σ.symm^[(rev i).val] (τ c)).val ↔ G.Adj (w i) c.val
    rw [hshift, ← hτ_adj (σ.symm^[i.val] c)]
    exact (hcross i c).symm
  let eW : Fin (k + 1) ⊕ C ≃ Fin n := sumComplEquiv w hw_inj
  let ρSum : Fin (k + 1) ⊕ C ≃ Fin (k + 1) ⊕ C :=
    { toFun := Sum.elim (fun i ↦ Sum.inl (rev i)) (fun c ↦ Sum.inr (τ c))
      invFun := Sum.elim (fun i ↦ Sum.inl (rev i)) (fun c ↦ Sum.inr (τ.symm c))
      left_inv := fun x ↦ by
        rcases x with i | c
        · exact congrArg Sum.inl (Fin.ext (by dsimp [rev]; omega))
        · simp
      right_inv := fun x ↦ by
        rcases x with i | c
        · exact congrArg Sum.inl (Fin.ext (by dsimp [rev]; omega))
        · simp }
  let ρEquiv : Fin n ≃ Fin n := eW.symm.trans (ρSum.trans eW)
  have hρ_w : ∀ i : Fin (k + 1), ρEquiv (w i) = w (rev i) := by
    intro i
    change eW (ρSum (eW.symm (eW (Sum.inl i)))) = w (rev i)
    rw [eW.symm_apply_apply]
    rfl
  have hρ_C : ∀ c : C, ρEquiv c.val = (τ c).val := by
    intro c
    change eW (ρSum (eW.symm (eW (Sum.inr c)))) = (τ c).val
    rw [eW.symm_apply_apply]
    rfl
  have hρ_adj : ∀ x y : Fin n, G.Adj (ρEquiv x) (ρEquiv y) ↔ G.Adj x y := by
    intro x y
    obtain ⟨u, rfl⟩ := eW.surjective x
    obtain ⟨v, rfl⟩ := eW.surjective y
    rcases u with i | c₁ <;> rcases v with j | c₂
    · change G.Adj (ρEquiv (w i)) (ρEquiv (w j)) ↔ G.Adj (w i) (w j)
      rw [hρ_w, hρ_w]
      exact hrev_adj i j
    · change G.Adj (ρEquiv (w i)) (ρEquiv c₂.val) ↔ G.Adj (w i) c₂.val
      rw [hρ_w, hρ_C]
      exact hcross_rev i c₂
    · change G.Adj (ρEquiv c₁.val) (ρEquiv (w j)) ↔ G.Adj c₁.val (w j)
      rw [hρ_C, hρ_w, G.adj_comm (τ c₁).val (w (rev j)), G.adj_comm c₁.val (w j)]
      exact hcross_rev j c₁
    · change G.Adj (ρEquiv c₁.val) (ρEquiv c₂.val) ↔ G.Adj c₁.val c₂.val
      rw [hρ_C, hρ_C]
      exact τ.map_rel_iff
  refine ⟨⟨ρEquiv, fun {x y} ↦ hρ_adj x y⟩, ?_⟩
  change ρEquiv (w 0) = w ⟨k, Nat.lt_succ_self k⟩
  rw [hρ_w 0]
  simp [rev]

private lemma not_isPseudosimilar_fin {n : ℕ} (hn : n ≤ 7)
    (G : SimpleGraph (Fin n)) (u v : Fin n) : ¬ G.IsPseudosimilar u v := by
  intro hpseudo
  have huv : u ≠ v := hpseudo.ne
  obtain ⟨φ⟩ := isRemovalSimilar_iff.mp hpseudo.isRemovalSimilar
  have hnsim := hpseudo.not_isSimilar
  let ψ : Fin n ≃ Fin n :=
    { toFun := fun x ↦ if hx : x = u then v else (φ ⟨x, hx⟩).val
      invFun := fun y ↦ if hy : y = v then u else (φ.symm ⟨y, hy⟩).val
      left_inv := fun x ↦ by
        dsimp only
        by_cases h1 : x = u
        · subst h1
          simp only [↓reduceDIte]
        · have hne : (φ ⟨x, h1⟩).val ≠ v := (φ ⟨x, h1⟩).property
          simp only [h1, hne, ↓reduceDIte]
          exact congrArg Subtype.val (φ.symm_apply_apply ⟨x, h1⟩)
      right_inv := fun y ↦ by
        dsimp only
        by_cases h1 : y = v
        · subst h1
          simp only [↓reduceDIte]
        · have hne : (φ.symm ⟨y, h1⟩).val ≠ u := (φ.symm ⟨y, h1⟩).property
          simp only [h1, hne, ↓reduceDIte]
          exact congrArg Subtype.val (φ.apply_symm_apply ⟨y, h1⟩) }
  have hψ_u : ψ u = v := by
    change (if h : u = u then v else (φ ⟨u, h⟩).val) = v
    simp only [↓reduceDIte]
  have hψ_adj : ∀ {x y : Fin n}, x ≠ u → y ≠ u → (G.Adj (ψ x) (ψ y) ↔ G.Adj x y) := by
    intro x y hx hy
    change G.Adj (if hx' : x = u then v else (φ ⟨x, hx'⟩).val)
      (if hy' : y = u then v else (φ ⟨y, hy'⟩).val) ↔ G.Adj x y
    simp only [hx, hy, ↓reduceDIte]
    exact φ.map_rel_iff (a := ⟨x, hx⟩) (b := ⟨y, hy⟩)
  have hper := exists_iterate_eq_self ψ u
  let m₀ : ℕ := Nat.find hper
  have hm₀_pos : 0 < m₀ := (Nat.find_spec hper).1
  have hm₀_eq : ψ^[m₀] u = u := (Nat.find_spec hper).2
  have hm₀_min : ∀ m : ℕ, 0 < m → m < m₀ → ψ^[m] u ≠ u :=
    fun m hm1 hm2 h ↦ Nat.find_min hper hm2 ⟨hm1, h⟩
  have hm₀_ge2 : 2 ≤ m₀ := by
    by_contra! hlt
    have hm1 : m₀ = 1 := by omega
    have h1 : ψ u = u := by simpa [hm1] using hm₀_eq
    exact huv (hψ_u.symm.trans h1).symm
  let k : ℕ := m₀ - 1
  have hk_succ : k + 1 = m₀ := Nat.sub_add_cancel (by omega)
  let w : Fin (k + 1) → Fin n := fun i ↦ ψ^[i.val + 1] u
  have hw_0 : w 0 = v := by simp [w, hψ_u]
  have hw_last : w ⟨k, Nat.lt_succ_self k⟩ = u := by
    change ψ^[k + 1] u = u
    rw [hk_succ, hm₀_eq]
  have hw_ne_u : ∀ i : Fin (k + 1), i.val < k → w i ≠ u := by
    intro i hi
    exact hm₀_min (i.val + 1) (by omega) (by omega)
  have hw_step : ∀ (i : Fin (k + 1)) (hi : i.val < k),
      ψ (w i) = w ⟨i.val + 1, by omega⟩ := by
    intro i hi
    change ψ (ψ^[i.val + 1] u) = ψ^[i.val + 1 + 1] u
    rw [← Function.iterate_succ_apply' (f := ⇑ψ)]
  have hw_inj : Function.Injective w := by
    intro i j hij
    apply Fin.ext
    rcases lt_trichotomy i.val j.val with hlt | heq | hgt
    · have hdiff : ψ^[j.val - i.val] u = u := by
        have hsum : i.val + 1 + (j.val - i.val) = j.val + 1 := by omega
        have hR : ψ^[j.val + 1] u = ψ^[i.val + 1] (ψ^[j.val - i.val] u) := by
          rw [← hsum, Function.iterate_add_apply]
        have hiter : ψ^[i.val + 1] u = ψ^[i.val + 1] (ψ^[j.val - i.val] u) := hij.trans hR
        exact (ψ.injective.iterate (i.val + 1) hiter).symm
      exact absurd hdiff (hm₀_min (j.val - i.val) (by omega) (by omega))
    · exact heq
    · have hdiff : ψ^[i.val - j.val] u = u := by
        have hsum : j.val + 1 + (i.val - j.val) = i.val + 1 := by omega
        have hL : ψ^[i.val + 1] u = ψ^[j.val + 1] (ψ^[i.val - j.val] u) := by
          rw [← hsum, Function.iterate_add_apply]
        have hiter : ψ^[j.val + 1] (ψ^[i.val - j.val] u) = ψ^[j.val + 1] u := hL.symm.trans hij
        exact ψ.injective.iterate (j.val + 1) hiter
      exact absurd hdiff (hm₀_min (i.val - j.val) (by omega) (by omega))
  have htoep_nat : ∀ (mi : ℕ) (hmi : mi < k + 1) (j : Fin (k + 1)), mi ≤ j.val →
      (G.Adj (w ⟨mi, hmi⟩) (w j) ↔ G.Adj (w 0) (w ⟨j.val - mi, by omega⟩)) := by
    intro mi
    induction mi with
    | zero =>
      intro hmi j _
      have h0 : (⟨0, hmi⟩ : Fin (k + 1)) = 0 := rfl
      have hj : (⟨j.val - 0, by omega⟩ : Fin (k + 1)) = j := Fin.ext (by simp)
      rw [h0, hj]
    | succ mi ih =>
      intro hmi j hij
      let i' : Fin (k + 1) := ⟨mi, by omega⟩
      let j' : Fin (k + 1) := ⟨j.val - 1, by omega⟩
      have hi'_lt : i'.val < k := by dsimp [i']; omega
      have hj'_lt : j'.val < k := by dsimp [j']; omega
      have hi_eq : (⟨mi + 1, hmi⟩ : Fin (k + 1)) = ⟨i'.val + 1, by omega⟩ := rfl
      have hj_eq : j = ⟨j'.val + 1, by omega⟩ := Fin.ext (by dsimp [j']; omega)
      rw [hi_eq]
      nth_rw 1 [hj_eq]
      rw [← hw_step i' hi'_lt, ← hw_step j' hj'_lt,
        hψ_adj (hw_ne_u i' hi'_lt) (hw_ne_u j' hj'_lt), ih (by omega) j' (by dsimp [j']; omega)]
      have hdiff : (⟨j'.val - mi, by omega⟩ : Fin (k + 1)) =
          ⟨j.val - (mi + 1), by omega⟩ := Fin.ext (by dsimp [j']; omega)
      rw [hdiff]
  have hw_toep : ∀ i j : Fin (k + 1), i.val ≤ j.val →
      (G.Adj (w i) (w j) ↔ G.Adj (w 0) (w ⟨j.val - i.val, by omega⟩)) :=
    fun i j hij ↦ htoep_nat i.val i.isLt j hij
  let CSet : Set (Fin n) := (Set.range w)ᶜ
  let C := ↥CSet
  have hC_ne_u : ∀ c : C, c.val ≠ u := by
    intro c hc
    apply c.property
    exact ⟨⟨k, Nat.lt_succ_self k⟩, hw_last.trans hc.symm⟩
  have hψ_C : ∀ c : C, ψ c.val ∈ CSet := by
    rintro c ⟨i, hi⟩
    by_cases hi0 : i.val = 0
    · have hi_eq : i = 0 := Fin.ext hi0
      rw [hi_eq, hw_0, ← hψ_u] at hi
      exact hC_ne_u c (ψ.injective hi.symm)
    · let i' : Fin (k + 1) := ⟨i.val - 1, by omega⟩
      have hi'_lt : i'.val < k := by dsimp [i']; omega
      have hi_eq : i = ⟨i'.val + 1, by omega⟩ := Fin.ext (by dsimp [i']; omega)
      rw [hi_eq, ← hw_step i' hi'_lt] at hi
      exact c.property ⟨i', ψ.injective hi⟩
  have hψ_symm_C : ∀ c : C, ψ.symm c.val ∈ CSet := by
    rintro c ⟨i, hi⟩
    have hci : c.val = ψ (w i) := ψ.symm_apply_eq.mp hi.symm
    by_cases hik : i.val < k
    · rw [hw_step i hik] at hci
      exact c.property ⟨⟨i.val + 1, by omega⟩, hci.symm⟩
    · have hik_lt : i.val < k + 1 := i.isLt
      have hi_eq : i = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext (by dsimp; omega)
      rw [hi_eq, hw_last, hψ_u, ← hw_0] at hci
      exact c.property ⟨0, hci.symm⟩
  let σ : G.induce CSet ≃g G.induce CSet :=
    { toFun := fun c ↦ ⟨ψ c.val, hψ_C c⟩
      invFun := fun c ↦ ⟨ψ.symm c.val, hψ_symm_C c⟩
      left_inv := fun c ↦ Subtype.ext (ψ.symm_apply_apply c.val)
      right_inv := fun c ↦ Subtype.ext (ψ.apply_symm_apply c.val)
      map_rel_iff' := fun {c₁ c₂} ↦ hψ_adj (hC_ne_u c₁) (hC_ne_u c₂) }
  have hcross_nat : ∀ (mj : ℕ) (hmj : mj < k + 1) (c : C),
      G.Adj (w ⟨mj, hmj⟩) c.val ↔ G.Adj (w 0) ((σ.symm^[mj] c).val) := by
    intro mj
    induction mj with
    | zero =>
      intro hmj c
      have h0 : (⟨0, hmj⟩ : Fin (k + 1)) = 0 := rfl
      rw [h0]
      rfl
    | succ mj ih =>
      intro hmj c
      let j' : Fin (k + 1) := ⟨mj, by omega⟩
      have hj'_lt : j'.val < k := by dsimp [j']; omega
      let c' : C := σ.symm c
      have hc'_eq : ψ c'.val = c.val := by
        change ψ (ψ.symm c.val) = c.val
        exact ψ.apply_symm_apply c.val
      have hj_eq : (⟨mj + 1, hmj⟩ : Fin (k + 1)) = ⟨j'.val + 1, by omega⟩ := rfl
      rw [hj_eq, ← hw_step j' hj'_lt]
      nth_rw 1 [← hc'_eq]
      rw [hψ_adj (hw_ne_u j' hj'_lt) (hC_ne_u c'), ih (by omega) c',
        ← Function.iterate_succ_apply]
  have hcross : ∀ (j : Fin (k + 1)) (c : C),
      G.Adj (w j) c.val ↔ G.Adj (w 0) ((σ.symm^[j.val] c).val) :=
    fun j c ↦ hcross_nat j.val j.isLt c
  have hC_card : Fintype.card C ≤ 5 := by
    have hsum := Fintype.card_congr (sumComplEquiv w hw_inj)
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin] at hsum
    have hcongr : Fintype.card C = Fintype.card ↥(Set.range w)ᶜ :=
      Fintype.card_congr (Equiv.refl _)
    omega
  obtain ⟨τ₀, hτ₀_comm, hτ₀_adj⟩ :=
    exists_dihedral_reflection_le_five hC_card (G.induce CSet) σ (fun c ↦ G.Adj (w 0) c.val)
  let τ : G.induce CSet ≃g G.induce CSet := τ₀.trans (isoPow σ k)
  have hτ_comm : ∀ c : C, τ (σ c) = σ.symm (τ c) := by
    intro c
    change isoPow σ k (τ₀ (σ c)) = σ.symm (isoPow σ k (τ₀ c))
    rw [hτ₀_comm c]
    have hcomm_symm : ∀ (m : ℕ) (x : C), isoPow σ m (σ.symm x) = σ.symm (isoPow σ m x) := by
      intro m
      induction m with
      | zero => intro x; rfl
      | succ m ihm =>
        intro x
        rw [isoPow_succ, isoPow_succ, ihm x, σ.apply_symm_apply, σ.symm_apply_apply]
    exact hcomm_symm k (τ₀ c)
  have hτ_adj : ∀ c : C, G.Adj (w 0) c.val ↔ G.Adj (w 0) ((σ.symm^[k] (τ c)).val) := by
    intro c
    change G.Adj (w 0) c.val ↔ G.Adj (w 0) (σ.symm^[k] (isoPow σ k (τ₀ c))).val
    rw [iterate_iso_symm_apply σ k (τ₀ c)]
    exact hτ₀_adj c
  obtain ⟨ρ, hρ⟩ := palindromic_reversal_iso G w hw_inj hw_toep σ hcross τ hτ_comm hτ_adj
  rw [hw_0, hw_last] at hρ
  exact hnsim (isSimilar_symm (IsSimilar.mk ρ hρ))

/-- No finite simple graph on at most `7` vertices admits a pair of pseudosimilar vertices. -/
theorem not_isPseudosimilar_of_card_le_seven {V : Type*} [Finite V]
    (hV : Nat.card V ≤ 7) (G : SimpleGraph V) (u v : V) : ¬ G.IsPseudosimilar u v := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin V
  let instFin : Fintype V := Fintype.ofEquiv (Fin n) e.symm
  have hcard : Fintype.card V = n := (Fintype.card_congr e).trans (Fintype.card_fin n)
  have hn : n ≤ 7 := by
    rw [← hcard, ← Nat.card_eq_fintype_card]
    exact hV
  rw [(G.overFinIso hcard).isPseudosimilar_iff u v]
  exact not_isPseudosimilar_fin hn (G.overFin hcard)
    ((G.overFinIso hcard) u) ((G.overFinIso hcard) v)

/-- No vertex in a finite simple graph on at most `7` vertices has a pseudosimilar mate. -/
theorem not_hasPseudosimilarMate_of_card_le_seven {V : Type*} [Finite V]
    (hV : Nat.card V ≤ 7) (G : SimpleGraph V) (v : V) : ¬ G.HasPseudosimilarMate v := by
  rw [hasPseudosimilarMate_iff]
  rintro ⟨u, huv⟩
  exact not_isPseudosimilar_of_card_le_seven hV G u v huv

end SmallGraphsLowerBound

/-! ### Sharpness at Eight Vertices -/

section EightVertexWitness

private def hpDirEdge (i j : Fin 8) : Bool :=
  (i == 0 && (j == 1 || j == 2 || j == 3 || j == 5)) ||
  (i == 1 && (j == 3 || j == 4 || j == 6)) ||
  (i == 2 && (j == 3 || j == 7)) ||
  (i == 3 && j == 4) ||
  (i == 4 && j == 5) ||
  (i == 5 && j == 6) ||
  (i == 6 && j == 7)

/-- The `8`-vertex asymmetric simple graph of Harary--Palmer and Kimble--Schwenk--Stockmeyer
with pseudosimilar vertices `0` and `1`: vertex `0` is adjacent to `1, 2, 3, 5`, vertex `1` is
adjacent to `0, 3, 4, 6`, and `2 - 3 - 4 - 5 - 6 - 7 - 2` forms an induced `6`-cycle. -/
def hararyPalmerEightGraph : SimpleGraph (Fin 8) where
  Adj i j := (hpDirEdge i j || hpDirEdge j i) = true
  symm := ⟨fun i j h ↦ (Bool.or_comm _ _).trans h⟩
  loopless := ⟨fun i h ↦ by fin_cases i <;> revert h <;> decide⟩

/-- Explicit adjacency formula for `hararyPalmerEightGraph`. -/
theorem hararyPalmerEightGraph_def (i j : Fin 8) :
    hararyPalmerEightGraph.Adj i j ↔
      (((i == 0 && (j == 1 || j == 2 || j == 3 || j == 5)) ||
        (i == 1 && (j == 3 || j == 4 || j == 6)) ||
        (i == 2 && (j == 3 || j == 7)) ||
        (i == 3 && j == 4) ||
        (i == 4 && j == 5) ||
        (i == 5 && j == 6) ||
        (i == 6 && j == 7)) ||
       ((j == 0 && (i == 1 || i == 2 || i == 3 || i == 5)) ||
        (j == 1 && (i == 3 || i == 4 || i == 6)) ||
        (j == 2 && (i == 3 || i == 7)) ||
        (j == 3 && i == 4) ||
        (j == 4 && i == 5) ||
        (j == 5 && i == 6) ||
        (j == 6 && i == 7))) = true := by
  rfl

/-- Decidable adjacency relation for `hararyPalmerEightGraph`. -/
instance instDecidableRelHararyPalmerEightGraphAdj :
    DecidableRel hararyPalmerEightGraph.Adj := fun i j ↦
  decidable_of_iff _ (hararyPalmerEightGraph_def i j).symm

private def hpDelMap (i : Fin 8) : Fin 8 :=
  match i with
  | 0 => 1
  | 1 => 0
  | 2 => 7
  | 3 => 2
  | 4 => 3
  | 5 => 4
  | 6 => 5
  | 7 => 6

private def hpDelInv (i : Fin 8) : Fin 8 :=
  match i with
  | 0 => 1
  | 1 => 0
  | 2 => 3
  | 3 => 4
  | 4 => 5
  | 5 => 6
  | 6 => 7
  | 7 => 2

private lemma hpDelMap_inv : ∀ i : Fin 8, hpDelInv (hpDelMap i) = i := by decide

private lemma hpDelInv_map : ∀ i : Fin 8, hpDelMap (hpDelInv i) = i := by decide

private lemma hpDelMap_ne_one : ∀ i : Fin 8, i ≠ 0 → hpDelMap i ≠ 1 := by decide

private lemma hpDelInv_ne_zero : ∀ i : Fin 8, i ≠ 1 → hpDelInv i ≠ 0 := by decide

private lemma hpDelMap_adj : ∀ i j : Fin 8, i ≠ 0 → j ≠ 0 →
    (hararyPalmerEightGraph.Adj (hpDelMap i) (hpDelMap j) ↔
      hararyPalmerEightGraph.Adj i j) := by
  decide

private lemma hp_deg_0 : hararyPalmerEightGraph.degree 0 = 4 := by decide

private lemma hp_deg_1 : hararyPalmerEightGraph.degree 1 = 4 := by decide

private lemma hp_deg_3 : hararyPalmerEightGraph.degree 3 = 4 := by decide

private lemma hp_deg_7 : hararyPalmerEightGraph.degree 7 = 2 := by decide

private lemma hp_eq_7_of_deg_2 :
    ∀ x : Fin 8, hararyPalmerEightGraph.degree x = 2 → x = 7 := by
  decide

private lemma hp_mem_N7 :
    ∀ x : Fin 8, hararyPalmerEightGraph.Adj 7 x → x = 2 ∨ x = 6 := by
  decide

private lemma hp_adj_7_2 : hararyPalmerEightGraph.Adj 7 2 := by decide

private lemma hp_adj_7_6 : hararyPalmerEightGraph.Adj 7 6 := by decide

private lemma hp_adj_2_0 : hararyPalmerEightGraph.Adj 2 0 := by decide

private lemma hp_adj_2_3 : hararyPalmerEightGraph.Adj 2 3 := by decide

private lemma hp_N6_deg4 :
    ∀ x : Fin 8, hararyPalmerEightGraph.Adj 6 x → hararyPalmerEightGraph.degree x = 4 → x = 1 := by
  decide

private lemma hp_mem_N6 :
    ∀ x : Fin 8, hararyPalmerEightGraph.Adj 6 x → x = 1 ∨ x = 5 ∨ x = 7 := by
  decide

private lemma hp_adj_6_1 : hararyPalmerEightGraph.Adj 6 1 := by decide

private lemma hp_adj_6_5 : hararyPalmerEightGraph.Adj 6 5 := by decide

private lemma hp_N5_deg4 :
    ∀ x : Fin 8, hararyPalmerEightGraph.Adj 5 x → hararyPalmerEightGraph.degree x = 4 → x = 0 := by
  decide

private lemma hp_mem_N5 :
    ∀ x : Fin 8, hararyPalmerEightGraph.Adj 5 x → x = 0 ∨ x = 4 ∨ x = 6 := by
  decide

private lemma hp_adj_5_0 : hararyPalmerEightGraph.Adj 5 0 := by decide

private lemma hp_adj_5_4 : hararyPalmerEightGraph.Adj 5 4 := by decide

private lemma hp_eq_3_of_ne :
    ∀ x : Fin 8, x ≠ 0 → x ≠ 1 → x ≠ 2 → x ≠ 4 → x ≠ 5 → x ≠ 6 → x ≠ 7 → x = 3 := by
  intro x
  fin_cases x <;> simp

/-- The `8`-vertex graph `hararyPalmerEightGraph` is asymmetric (`|Aut(G)| = 1`). -/
theorem hararyPalmerEightGraph_isAsymmetric :
    PaperLib.SimpleGraph.IsAsymmetric hararyPalmerEightGraph := by
  rw [isAsymmetric_iff]
  refine ⟨fun φ ψ ↦ ?_⟩
  suffices h : ∀ θ : hararyPalmerEightGraph ≃g hararyPalmerEightGraph, θ = Iso.refl by
    rw [h φ, h ψ]
  intro θ
  have h7 : θ 7 = 7 :=
    hp_eq_7_of_deg_2 (θ 7) ((θ.degree_eq 7).trans hp_deg_7)
  have h2_or : θ 2 = 2 ∨ θ 2 = 6 :=
    hp_mem_N7 (θ 2) (h7 ▸ θ.map_rel_iff.mpr hp_adj_7_2)
  have h2 : θ 2 = 2 := by
    rcases h2_or with h22 | h26
    · exact h22
    · have h01 : θ 0 = 1 :=
        hp_N6_deg4 (θ 0) (h26 ▸ θ.map_rel_iff.mpr hp_adj_2_0)
          ((θ.degree_eq 0).trans hp_deg_0)
      have h31 : θ 3 = 1 :=
        hp_N6_deg4 (θ 3) (h26 ▸ θ.map_rel_iff.mpr hp_adj_2_3)
          ((θ.degree_eq 3).trans hp_deg_3)
      exact absurd (θ.injective (h01.trans h31.symm)) (by decide)
  have h6 : θ 6 = 6 := by
    have h6_or := hp_mem_N7 (θ 6) (h7 ▸ θ.map_rel_iff.mpr hp_adj_7_6)
    rcases h6_or with h62 | h66
    · exact absurd (θ.injective (h62.trans h2.symm)) (by decide)
    · exact h66
  have h1 : θ 1 = 1 :=
    hp_N6_deg4 (θ 1) (h6 ▸ θ.map_rel_iff.mpr hp_adj_6_1)
      ((θ.degree_eq 1).trans hp_deg_1)
  have h5 : θ 5 = 5 := by
    have h5_or := hp_mem_N6 (θ 5) (h6 ▸ θ.map_rel_iff.mpr hp_adj_6_5)
    rcases h5_or with h51 | h55 | h57
    · exact absurd (θ.injective (h51.trans h1.symm)) (by decide)
    · exact h55
    · exact absurd (θ.injective (h57.trans h7.symm)) (by decide)
  have h0 : θ 0 = 0 :=
    hp_N5_deg4 (θ 0) (h5 ▸ θ.map_rel_iff.mpr hp_adj_5_0)
      ((θ.degree_eq 0).trans hp_deg_0)
  have h4 : θ 4 = 4 := by
    have h4_or := hp_mem_N5 (θ 4) (h5 ▸ θ.map_rel_iff.mpr hp_adj_5_4)
    rcases h4_or with h40 | h44 | h46
    · exact absurd (θ.injective (h40.trans h0.symm)) (by decide)
    · exact h44
    · exact absurd (θ.injective (h46.trans h6.symm)) (by decide)
  have h3 : θ 3 = 3 :=
    hp_eq_3_of_ne (θ 3)
      (fun h ↦ absurd (θ.injective (h.trans h0.symm)) (by decide))
      (fun h ↦ absurd (θ.injective (h.trans h1.symm)) (by decide))
      (fun h ↦ absurd (θ.injective (h.trans h2.symm)) (by decide))
      (fun h ↦ absurd (θ.injective (h.trans h4.symm)) (by decide))
      (fun h ↦ absurd (θ.injective (h.trans h5.symm)) (by decide))
      (fun h ↦ absurd (θ.injective (h.trans h6.symm)) (by decide))
      (fun h ↦ absurd (θ.injective (h.trans h7.symm)) (by decide))
  refine RelIso.ext fun x ↦ ?_
  fin_cases x <;> assumption

/-- Vertices `0` and `1` are pseudosimilar in `hararyPalmerEightGraph`. -/
theorem hararyPalmerEightGraph_isPseudosimilar :
    hararyPalmerEightGraph.IsPseudosimilar 0 1 := by
  refine hararyPalmerEightGraph_isAsymmetric.isPseudosimilar (by decide) (IsRemovalSimilar.mk ?_)
  exact
    { toFun := fun x ↦ ⟨hpDelMap x.val, hpDelMap_ne_one x.val x.property⟩
      invFun := fun y ↦ ⟨hpDelInv y.val, hpDelInv_ne_zero y.val y.property⟩
      left_inv := fun x ↦ Subtype.ext (hpDelMap_inv x.val)
      right_inv := fun y ↦ Subtype.ext (hpDelInv_map y.val)
      map_rel_iff' := fun {x y} ↦ hpDelMap_adj x.val y.val x.property y.property }

/-- Vertex `0` has a pseudosimilar mate in `hararyPalmerEightGraph`. -/
theorem hararyPalmerEightGraph_hasPseudosimilarMate :
    hararyPalmerEightGraph.HasPseudosimilarMate 0 :=
  HasPseudosimilarMate.mk hararyPalmerEightGraph_isPseudosimilar.symm

end EightVertexWitness

end SimpleGraph
