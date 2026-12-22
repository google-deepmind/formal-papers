module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Matching
public import Mathlib.LinearAlgebra.Matrix.Permanent

import Mathlib.Analysis.MeanInequalities

/-!
# Brégman–Minc Permanent and Bipartite Matching Bounds

This module proves the **Brégman–Minc theorem** via Radhakrishnan's multiplicative averaging
argument, together with `[0, 1]`-bounded matrix permanent bounds, bipartite bijection and perfect
matching bounds, general-base (`b > 1`) and natural-logarithm forms, and sharpness witnesses.

## Main declarations

- `Real.bregmanWeight`: guarded Brégman weight `(d!)^{1/d}` for `d > 0` and `0` at `d = 0`, with
  `bregmanWeight_def`, `bregmanWeight_zero`, `bregmanWeight_of_pos`, `bregmanWeight_nonneg`,
  `bregmanWeight_pos`, `bregmanWeight_pos_iff`, `bregmanWeight_one`, `bregmanWeight_two`,
  `log_bregmanWeight_of_pos`, `logb_bregmanWeight_of_pos`.
- `Matrix.rowSupportCard`, `Matrix.colSupportCard`: nonzero entry counts per row and column.
- `Equiv.card_subtype_le_prod_bregmanWeight`: Radhakrishnan bijection bound for a relation.
- `Matrix.permanent_le_prod_bregmanWeight_rowSupportCard`,
  `Matrix.permanent_le_prod_bregmanWeight_colSupportCard`,
  `Matrix.map_permanent_le_prod_bregmanWeight_rowSupportCard`,
  `Matrix.map_permanent_le_prod_bregmanWeight_colSupportCard`,
  `Matrix.nat_permanent_le_prod_bregmanWeight_rowSupportCard`,
  `Matrix.int_permanent_le_prod_bregmanWeight_rowSupportCard`: Brégman–Minc permanent bounds.
- `SimpleGraph.card_bipartiteEquiv_le_prod_bregmanWeight`,
  `SimpleGraph.log_card_bipartiteEquiv_le_sum_log_factorial_div`,
  `SimpleGraph.logb_card_bipartiteEquiv_le_sum_logb_factorial_div`,
  `SimpleGraph.card_perfectMatching_le_prod_bregmanWeight`,
  `SimpleGraph.log_card_perfectMatching_le_sum_log_factorial_div`,
  `SimpleGraph.logb_card_perfectMatching_le_sum_logb_factorial_div`: bipartite matching bounds.
- `SimpleGraph.card_bipartiteEquiv_completeBipartiteGraph_eq_prod_bregmanWeight`,
  `SimpleGraph.exists_bipartite_card_bipartiteEquiv_lt_prod_bregmanWeight`: equality on `K_{d,d}`
  (`d ≥ 1`) and strict inequality on `P_4`.
-/

@[expose] public section

open Equiv Finset

namespace Real

section BregmanWeight

/-- Guarded Brégman weight `(d!)^{1/d}` for `d > 0`, defined to be `0` at `d = 0` so that
zero-degree rows or vertices contribute `0` rather than `(0! : ℝ) ^ (1 / 0) = 1`. -/
noncomputable def bregmanWeight (d : ℕ) : ℝ :=
  if d = 0 then 0 else (d.factorial : ℝ) ^ (1 / (d : ℝ))

lemma bregmanWeight_def (d : ℕ) :
    bregmanWeight d = if d = 0 then 0 else (d.factorial : ℝ) ^ (1 / (d : ℝ)) := rfl

@[simp] lemma bregmanWeight_zero : bregmanWeight 0 = 0 := by simp [bregmanWeight]

lemma bregmanWeight_of_pos {d : ℕ} (hd : 0 < d) :
    bregmanWeight d = (d.factorial : ℝ) ^ (1 / (d : ℝ)) := by simp [bregmanWeight, hd.ne']

lemma bregmanWeight_nonneg (d : ℕ) : 0 ≤ bregmanWeight d := by
  by_cases hd : d = 0
  · simp [hd]
  · rw [bregmanWeight_of_pos (Nat.pos_of_ne_zero hd)]; positivity

lemma bregmanWeight_pos {d : ℕ} (hd : 0 < d) : 0 < bregmanWeight d := by
  rw [bregmanWeight_of_pos hd]
  exact Real.rpow_pos_of_pos (Nat.cast_pos.mpr (Nat.factorial_pos d)) _

lemma bregmanWeight_pos_iff {d : ℕ} : 0 < bregmanWeight d ↔ 0 < d :=
  ⟨fun h ↦ Nat.pos_of_ne_zero fun hd ↦ by simp [hd] at h, bregmanWeight_pos⟩

@[simp] lemma bregmanWeight_one : bregmanWeight 1 = 1 := by simp [bregmanWeight_of_pos Nat.one_pos]

@[simp] lemma bregmanWeight_two : bregmanWeight 2 = Real.sqrt 2 := by
  rw [bregmanWeight_of_pos (by decide : 0 < 2), Nat.factorial_two, Nat.cast_two, Real.sqrt_eq_rpow]

/-- Natural logarithm of the Brégman weight at a positive degree `d`. -/
lemma log_bregmanWeight_of_pos {d : ℕ} (hd : 0 < d) :
    Real.log (bregmanWeight d) = Real.log (d.factorial : ℝ) / (d : ℝ) := by
  rw [bregmanWeight_of_pos hd, Real.log_rpow (Nat.cast_pos.mpr (Nat.factorial_pos d)),
    one_div, inv_mul_eq_div]

/-- Base-`b` logarithm of the Brégman weight at a positive degree `d`. -/
lemma logb_bregmanWeight_of_pos (b : ℝ) {d : ℕ} (hd : 0 < d) :
    Real.logb b (bregmanWeight d) = Real.logb b (d.factorial : ℝ) / (d : ℝ) := by
  rw [bregmanWeight_of_pos hd,
    Real.logb_rpow_eq_mul_logb_of_pos (Nat.cast_pos.mpr (Nat.factorial_pos d)),
    one_div, inv_mul_eq_div]

end BregmanWeight

end Real

section RadhakrishnanCore

private lemma card_pow_card_le_image_card_pow_mul_prod_fiber {α β : Type*} [DecidableEq β]
    (T : Finset α) (f : α → β) :
    (T.card : ℝ) ^ T.card ≤ ((T.image f).card : ℝ) ^ T.card *
      ∏ b ∈ T.image f, ((T.filter fun s ↦ f s = b).card : ℝ) ^
        (T.filter fun s ↦ f s = b).card := by
  by_cases hT : T.Nonempty
  · let B := T.image f
    let c : β → ℕ := fun b ↦ (T.filter fun s ↦ f s = b).card
    have hTpos : (0 : ℝ) < T.card := Nat.cast_pos.mpr (card_pos.mpr hT)
    have hcpos : ∀ b ∈ B, (0 : ℝ) < c b := fun b hb ↦ by
      rcases mem_image.mp hb with ⟨s, hs, rfl⟩
      exact Nat.cast_pos.mpr (card_pos.mpr ⟨s, mem_filter.mpr ⟨hs, rfl⟩⟩)
    have hsum : ∑ b ∈ B, (c b : ℝ) = T.card := by exact_mod_cast (card_eq_sum_card_image f T).symm
    let w : β → ℝ := fun b ↦ (c b : ℝ) / (T.card : ℝ)
    let z : β → ℝ := fun b ↦ ((c b : ℝ))⁻¹
    have hamgm := Real.geom_mean_le_arith_mean_weighted B w z (fun _ _ ↦ by positivity)
      (by rw [← sum_div, hsum, div_self hTpos.ne']) (fun _ _ ↦ by positivity)
    have hrhs : ∑ b ∈ B, w b * z b = (B.card : ℝ) / (T.card : ℝ) := by
      calc ∑ b ∈ B, w b * z b = ∑ _b ∈ B, (T.card : ℝ)⁻¹ := sum_congr rfl fun b hb ↦ by
              dsimp [w, z]
              rw [div_eq_mul_inv, mul_right_comm, mul_inv_cancel₀ (hcpos b hb).ne', one_mul]
        _ = (B.card : ℝ) / (T.card : ℝ) := by simp [div_eq_mul_inv]
    have hpow := pow_le_pow_left₀
      (prod_nonneg fun b _ ↦ Real.rpow_nonneg (by positivity : 0 ≤ z b) _) (hrhs ▸ hamgm) T.card
    have hlhs : (∏ b ∈ B, z b ^ w b) ^ T.card = (∏ b ∈ B, (c b : ℝ) ^ c b)⁻¹ := by
      rw [← prod_pow, ← prod_inv_distrib]
      refine prod_congr rfl fun b _ ↦ ?_
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      dsimp [w, z]; rw [div_mul_cancel₀ _ hTpos.ne', Real.rpow_natCast, inv_pow]
    rwa [hlhs, div_pow, inv_eq_one_div,
      div_le_div_iff₀ (prod_pos fun b hb ↦ pow_pos (hcpos b hb) _) (pow_pos hTpos _),
      one_mul] at hpow
  · rw [not_nonempty_iff_eq_empty.mp hT]; simp

private noncomputable def remChoicesRel {N : ℕ} (R : Fin N → Fin N → Prop)
    (σ τ : Perm (Fin N)) (k : Fin N) : ℕ := by
  classical exact (univ.filter fun m : Fin N ↦ k ≤ m ∧ R (τ k) (σ (τ m))).card

private lemma card_pow_card_le_prod_remChoicesRel_aux {N : ℕ} (R : Fin N → Fin N → Prop)
    (τ : Perm (Fin N)) (r : ℕ) (hr : r ≤ N) (T : Finset (Perm (Fin N)))
    (hTS : ∀ σ ∈ T, ∀ i : Fin N, R i (σ i))
    (hagree : ∀ σ₁ ∈ T, ∀ σ₂ ∈ T, ∀ m : Fin N, (m : ℕ) < N - r → σ₁ (τ m) = σ₂ (τ m)) :
    (T.card : ℝ) ^ T.card ≤
      ∏ σ ∈ T, ∏ m ∈ univ.filter (fun m : Fin N ↦ N - r ≤ (m : ℕ)),
        (remChoicesRel R σ τ m : ℝ) := by
  induction r generalizing T with
  | zero =>
    have hle1 : T.card ≤ 1 := card_le_one.mpr fun σ₁ hσ₁ σ₂ hσ₂ ↦ Equiv.ext fun i ↦ by
      obtain ⟨m, rfl⟩ := τ.surjective i; exact hagree σ₁ hσ₁ σ₂ hσ₂ m (by simp)
    have hpow1 : (T.card : ℝ) ^ T.card = 1 := by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle1 with h | h <;> simp [h]
    rw [hpow1, show univ.filter (fun m : Fin N ↦ N - 0 ≤ (m : ℕ)) = ∅ by ext; simp]; simp
  | succ r ih =>
    let k : ℕ := N - (r + 1)
    let k₀ : Fin N := ⟨k, by omega⟩
    let f : Perm (Fin N) → Fin N := fun σ ↦ σ (τ k₀)
    have himg : ((T.image f).card : ℝ) ^ T.card ≤ ∏ σ ∈ T, (remChoicesRel R σ τ k₀ : ℝ) := by
      rw [← prod_const]
      refine prod_le_prod₀ (fun _ _ ↦ by positivity) fun σ hσ ↦ Nat.cast_le.mpr ?_
      classical
      unfold remChoicesRel
      refine card_le_card_of_injOn (fun b ↦ τ.symm (σ.symm b)) (fun b hb ↦ ?_)
        (fun _ _ _ _ h ↦ σ.symm.injective (τ.symm.injective h))
      rcases mem_image.mp (mem_coe.mp hb) with ⟨σ', hσ', rfl⟩
      refine mem_coe.mpr (mem_filter.mpr ⟨mem_univ _, ?_, by simpa [f] using hTS σ' hσ' (τ k₀)⟩)
      by_contra! hlt
      have heq := hagree σ' hσ' σ hσ (τ.symm (σ.symm (σ' (τ k₀)))) hlt
      simp only [apply_symm_apply] at heq
      exact hlt.ne (by simpa using congrArg τ.symm (σ'.injective heq))
    have hfib : ∏ b ∈ T.image f,
        ((T.filter fun σ ↦ f σ = b).card : ℝ) ^ (T.filter fun σ ↦ f σ = b).card ≤
        ∏ σ ∈ T, ∏ m ∈ univ.filter (fun m : Fin N ↦ N - r ≤ (m : ℕ)),
          (remChoicesRel R σ τ m : ℝ) := by
      rw [← prod_fiberwise_of_maps_to (g := f) (fun _ hσ ↦ mem_image_of_mem f hσ)]
      refine prod_le_prod₀ (fun _ _ ↦ by positivity) fun b _ ↦
        ih (by omega) (T.filter fun σ ↦ f σ = b)
          (fun σ hσ ↦ hTS σ (mem_of_mem_filter _ hσ)) fun σ₁ hσ₁ σ₂ hσ₂ m hm ↦ ?_
      rw [mem_filter] at hσ₁ hσ₂
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ (by omega : (m : ℕ) < k + 1)) with hlt | heq
      · exact hagree σ₁ hσ₁.1 σ₂ hσ₂.1 m hlt
      · have hmk : m = k₀ := Fin.ext heq; rw [hmk]; exact hσ₁.2.trans hσ₂.2.symm
    have hmul := mul_le_mul himg hfib (prod_nonneg fun _ _ ↦ by positivity)
      (prod_nonneg fun _ _ ↦ by positivity)
    rw [← prod_mul_distrib] at hmul
    refine (card_pow_card_le_image_card_pow_mul_prod_fiber T f).trans
      (hmul.trans (le_of_eq (prod_congr rfl fun σ _ ↦ ?_)))
    have hfilt : univ.filter (fun m : Fin N ↦ k ≤ (m : ℕ)) =
        insert k₀ (univ.filter (fun m : Fin N ↦ N - r ≤ (m : ℕ))) := by
      ext m; simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff, k₀, k]; omega
    rw [hfilt, prod_insert (by simp only [mem_filter, mem_univ, true_and, not_le, k₀, k]; omega)]

private lemma prod_card_filter_le_eq_factorial {α : Type*} [LinearOrder α] (D : Finset α) :
    (∏ x ∈ D, (D.filter fun y ↦ x ≤ y).card) = D.card.factorial := by
  generalize hn : D.card = n
  induction n generalizing D with
  | zero => rw [card_eq_zero.mp hn]; rfl
  | succ n ih =>
    have hDne : D.Nonempty := card_pos.mp (hn ▸ Nat.succ_pos n)
    let a := D.min' hDne
    have ha : a ∈ D := D.min'_mem hDne
    rw [← prod_erase_mul _ _ ha, mul_comm, filter_true_of_mem (fun y hy ↦ D.min'_le y hy), hn]
    have hpe : (∏ x ∈ D.erase a, (D.filter fun y ↦ x ≤ y).card) =
        ∏ x ∈ D.erase a, ((D.erase a).filter fun y ↦ x ≤ y).card := by
      refine prod_congr rfl fun x hx ↦ congrArg card (by
        ext y; simp only [mem_filter, mem_erase, ne_eq]
        refine ⟨fun ⟨hyD, hxy⟩ ↦ ⟨⟨?_, hyD⟩, hxy⟩, fun ⟨⟨_, h⟩, hxy⟩ ↦ ⟨h, hxy⟩⟩
        rintro rfl
        exact (mem_erase.mp hx).1 (le_antisymm hxy (D.min'_le x (mem_of_mem_erase hx))))
    rw [hpe, ih (D.erase a) (by rw [card_erase_of_mem ha, hn, Nat.add_sub_cancel]),
      Nat.factorial_succ]

private lemma prod_remChoicesRel_eq_bregmanWeight_pow {N : ℕ} (R : Fin N → Fin N → Prop)
    [DecidableRel R] {σ : Perm (Fin N)} (hσ : ∀ i : Fin N, R i (σ i)) (i : Fin N) :
    (∏ τ : Perm (Fin N), (remChoicesRel R σ τ (τ.symm i) : ℝ)) =
      Real.bregmanWeight (univ.filter fun j : Fin N ↦ R i j).card ^
        Fintype.card (Perm (Fin N)) := by
  let C := univ.filter fun l : Fin N ↦ R i (σ l)
  let d := (univ.filter fun j : Fin N ↦ R i j).card
  have hiC : i ∈ C := mem_filter.mpr ⟨mem_univ i, hσ i⟩
  have hCcard : C.card = d := by
    simp only [C, d, ← Fintype.card_subtype]
    exact Fintype.card_congr (Equiv.subtypeEquiv σ fun _ ↦ Iff.rfl)
  have hdposNat : 0 < d := hCcard ▸ card_pos.mpr ⟨i, hiC⟩
  have hbij : (∏ τ : Perm (Fin N), remChoicesRel R σ τ (τ.symm i)) =
      ∏ π : Perm (Fin N), (C.filter fun l ↦ π i ≤ π l).card := by
    refine Fintype.prod_bijective (·⁻¹) inv_involutive.bijective _ _ fun τ ↦ ?_
    classical
    unfold remChoicesRel; rw [filter_filter]; simp only [← Fintype.card_subtype]
    exact Fintype.card_congr (Equiv.subtypeEquiv τ fun _ ↦ by simp [and_comm])
  have heq : ∀ c ∈ C, (∏ π : Perm (Fin N), (C.filter fun l ↦ π i ≤ π l).card) =
      ∏ π : Perm (Fin N), (C.filter fun l ↦ π c ≤ π l).card := fun c hc ↦ by
    have hswap : ∀ l ∈ C, swap i c l ∈ C := fun l hl ↦ by
      by_cases hli : l = i
      · rwa [hli, swap_apply_left]
      · by_cases hlc : l = c
        · rwa [hlc, swap_apply_right]
        · rwa [swap_apply_of_ne_of_ne hli hlc]
    refine Fintype.prod_bijective (fun π ↦ π * swap i c)
      (Group.mulRight_bijective (swap i c)) _ _ fun π ↦ ?_
    simp only [Perm.mul_apply, swap_apply_right]
    refine card_bij (fun l _ ↦ swap i c l)
      (fun l hl ↦ by
        rw [mem_filter] at hl ⊢; exact ⟨hswap l hl.1, by simpa only [swap_apply_self] using hl.2⟩)
      (fun _ _ _ _ h ↦ (swap i c).injective h)
      (fun l hl ↦ ⟨swap i c l, by rw [mem_filter] at hl ⊢; exact ⟨hswap l hl.1, hl.2⟩,
        swap_apply_self i c l⟩)
  have hnat : (∏ τ : Perm (Fin N), remChoicesRel R σ τ (τ.symm i)) ^ d =
      d.factorial ^ Fintype.card (Perm (Fin N)) := by
    rw [hbij, ← hCcard, ← prod_const, prod_congr rfl heq, prod_comm]
    have hfac : ∀ π : Perm (Fin N),
        (∏ c ∈ C, (C.filter fun l ↦ π c ≤ π l).card) = C.card.factorial := fun π ↦ by
      have h := prod_card_filter_le_eq_factorial (C.map π.toEmbedding)
      rw [card_map, prod_map] at h; rw [← h]
      exact prod_congr rfl fun c _ ↦ by
        simp only [Equiv.toEmbedding_apply, filter_map, card_map, Function.comp_def]
    rw [prod_congr rfl fun π _ ↦ hfac π]; simp
  have hreal : ((∏ τ : Perm (Fin N), (remChoicesRel R σ τ (τ.symm i) : ℝ)) ^ d) =
      ((d.factorial : ℝ) ^ Fintype.card (Perm (Fin N))) := by exact_mod_cast hnat
  have hrpow := congrArg (fun x : ℝ ↦ x ^ (1 / (d : ℝ))) hreal
  rw [← Real.rpow_natCast, ← Real.rpow_mul (prod_nonneg fun _ _ ↦ Nat.cast_nonneg _),
    mul_one_div_cancel (Nat.cast_ne_zero.mpr hdposNat.ne'), Real.rpow_one, ← Real.rpow_natCast,
    ← Real.rpow_mul (Nat.cast_nonneg _), mul_comm _ (1 / (d : ℝ)),
    Real.rpow_mul (Nat.cast_nonneg _), Real.rpow_natCast] at hrpow
  rwa [Real.bregmanWeight_of_pos hdposNat]

private lemma card_perm_rel_le_prod_bregmanWeight_fin {N : ℕ} (R : Fin N → Fin N → Prop)
    [DecidableRel R] :
    ((univ.filter fun σ : Perm (Fin N) ↦ ∀ i : Fin N, R i (σ i)).card : ℝ) ≤
      ∏ i : Fin N, Real.bregmanWeight (univ.filter fun j : Fin N ↦ R i j).card := by
  let S := univ.filter fun σ : Perm (Fin N) ↦ ∀ i : Fin N, R i (σ i)
  let B : ℝ := ∏ i : Fin N, Real.bregmanWeight (univ.filter fun j : Fin N ↦ R i j).card
  have hBnonneg : 0 ≤ B := prod_nonneg fun _ _ ↦ Real.bregmanWeight_nonneg _
  by_cases hS : S.Nonempty
  · have hstep : ∀ τ : Perm (Fin N),
        (S.card : ℝ) ^ S.card ≤ ∏ σ ∈ S, ∏ k : Fin N, (remChoicesRel R σ τ k : ℝ) := fun τ ↦ by
      have h := card_pow_card_le_prod_remChoicesRel_aux R τ N le_rfl S
        (fun σ hσ ↦ (mem_filter.mp hσ).2) (fun _ _ _ _ m hm ↦ by omega)
      rwa [show univ.filter (fun m : Fin N ↦ N - N ≤ (m : ℕ)) = univ by ext; simp] at h
    have hprod_le : (((S.card : ℝ) ^ S.card) ^ Fintype.card (Perm (Fin N))) ≤
        (B ^ S.card) ^ Fintype.card (Perm (Fin N)) := by
      calc (((S.card : ℝ) ^ S.card) ^ Fintype.card (Perm (Fin N)))
          = ∏ _τ : Perm (Fin N), (S.card : ℝ) ^ S.card := by simp
        _ ≤ ∏ τ : Perm (Fin N), ∏ σ ∈ S, ∏ k : Fin N, (remChoicesRel R σ τ k : ℝ) :=
            prod_le_prod₀ (fun _ _ ↦ by positivity) fun τ _ ↦ hstep τ
        _ = ∏ τ : Perm (Fin N), ∏ σ ∈ S, ∏ i : Fin N, (remChoicesRel R σ τ (τ.symm i) : ℝ) :=
            prod_congr rfl fun τ _ ↦ prod_congr rfl fun _ _ ↦
              Fintype.prod_equiv τ _ _ fun _ ↦ by simp
        _ = ∏ σ ∈ S, ∏ i : Fin N, ∏ τ : Perm (Fin N), (remChoicesRel R σ τ (τ.symm i) : ℝ) := by
            rw [prod_comm]; exact prod_congr rfl fun _ _ ↦ prod_comm
        _ = ∏ _σ ∈ S, ∏ i : Fin N,
              Real.bregmanWeight (univ.filter fun j : Fin N ↦ R i j).card ^
                Fintype.card (Perm (Fin N)) :=
            prod_congr rfl fun σ hσ ↦ prod_congr rfl fun i _ ↦
              prod_remChoicesRel_eq_bregmanWeight_pow R (mem_filter.mp hσ).2 i
        _ = (B ^ S.card) ^ Fintype.card (Perm (Fin N)) := by
            simp only [B, prod_const, ← prod_pow, ← pow_mul, mul_comm S.card]
    exact le_of_pow_le_pow_left₀ (card_pos.mpr hS).ne' hBnonneg
      (le_of_pow_le_pow_left₀ Fintype.card_ne_zero (pow_nonneg hBnonneg _) hprod_le)
  · change (S.card : ℝ) ≤ B; rw [not_nonempty_iff_eq_empty.mp hS]; simpa using hBnonneg

end RadhakrishnanCore

namespace Equiv

/-- **Brégman–Minc Theorem (bijection form)**: for any relation `R : α → β → Prop` between finite
types `α` and `β`, the number of bijections `f : α ≃ β` satisfying `∀ a, R a (f a)` is at most
`∏ a : α, Real.bregmanWeight (univ.filter fun b : β ↦ R a b).card`. -/
theorem card_subtype_le_prod_bregmanWeight {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (R : α → β → Prop) [DecidableRel R] :
    (Fintype.card {f : α ≃ β // ∀ a : α, R a (f a)} : ℝ) ≤
      ∏ a : α, Real.bregmanWeight (univ.filter fun b : β ↦ R a b).card := by
  by_cases hcard : Fintype.card α = Fintype.card β
  · obtain ⟨eα⟩ := Fintype.truncEquivFin α; obtain ⟨eβ⟩ := Fintype.truncEquivFin β
    let eβ' : β ≃ Fin (Fintype.card α) := eβ.trans (finCongr hcard.symm)
    let R' : Fin (Fintype.card α) → Fin (Fintype.card α) → Prop :=
      fun i j ↦ R (eα.symm i) (eβ'.symm j)
    have hcard_eq : Fintype.card {f : α ≃ β // ∀ a : α, R a (f a)} =
        (univ.filter fun σ : Perm (Fin (Fintype.card α)) ↦ ∀ i, R' i (σ i)).card := by
      rw [← Fintype.card_subtype]
      refine Fintype.card_congr (Equiv.subtypeEquiv
        ⟨fun f ↦ (eα.symm.trans f).trans eβ', fun σ ↦ (eα.trans σ).trans eβ'.symm,
         fun f ↦ by ext a; simp, fun σ ↦ by ext i; simp⟩ fun f ↦
        ⟨fun hf i ↦ by simpa [R'] using hf (eα.symm i),
         fun hf a ↦ by simpa [R'] using hf (eα a)⟩)
    have hprod_eq :
        (∏ i : Fin (Fintype.card α),
          Real.bregmanWeight (univ.filter fun j : Fin (Fintype.card α) ↦ R' i j).card) =
        ∏ a : α, Real.bregmanWeight (univ.filter fun b : β ↦ R a b).card := by
      refine Fintype.prod_equiv eα.symm _ _ fun i ↦ congrArg Real.bregmanWeight ?_
      simp only [← Fintype.card_subtype]
      exact Fintype.card_congr (Equiv.subtypeEquiv eβ'.symm fun _ ↦ Iff.rfl)
    rw [hcard_eq, ← hprod_eq]; exact card_perm_rel_le_prod_bregmanWeight_fin R'
  · have : IsEmpty {f : α ≃ β // ∀ a : α, R a (f a)} :=
      ⟨fun ⟨f, _⟩ ↦ hcard (Fintype.card_congr f)⟩
    rw [Fintype.card_eq_zero, Nat.cast_zero]
    exact prod_nonneg fun _ _ ↦ Real.bregmanWeight_nonneg _

end Equiv

namespace Matrix

section SupportCard

variable {m n R : Type*}

/-- The number of nonzero entries in row `i` of a matrix `M`. -/
noncomputable def rowSupportCard [Fintype n] [Zero R] (M : Matrix m n R) (i : m) : ℕ := by
  classical exact (univ.filter fun j : n ↦ M i j ≠ 0).card

/-- The number of nonzero entries in column `j` of a matrix `M`. -/
noncomputable def colSupportCard [Fintype m] [Zero R] (M : Matrix m n R) (j : n) : ℕ := by
  classical exact (univ.filter fun i : m ↦ M i j ≠ 0).card

lemma rowSupportCard_def [Fintype n] [Zero R] (M : Matrix m n R) (i : m) :
    M.rowSupportCard i = by classical exact (univ.filter fun j : n ↦ M i j ≠ 0).card := rfl

lemma colSupportCard_def [Fintype m] [Zero R] (M : Matrix m n R) (j : n) :
    M.colSupportCard j = by classical exact (univ.filter fun i : m ↦ M i j ≠ 0).card := rfl

lemma rowSupportCard_eq_card_filter [Fintype n] [Zero R] [DecidableEq R]
    (M : Matrix m n R) (i : m) :
    M.rowSupportCard i = (univ.filter fun j : n ↦ M i j ≠ 0).card := by
  rw [rowSupportCard_def]; congr 1; ext j; simp

lemma colSupportCard_eq_card_filter [Fintype m] [Zero R] [DecidableEq R]
    (M : Matrix m n R) (j : n) :
    M.colSupportCard j = (univ.filter fun i : m ↦ M i j ≠ 0).card := by
  rw [colSupportCard_def]; congr 1; ext i; simp

@[simp] lemma colSupportCard_transpose [Fintype n] [Zero R] (M : Matrix m n R) (i : m) :
    Mᵀ.colSupportCard i = M.rowSupportCard i := rfl

@[simp] lemma rowSupportCard_transpose [Fintype m] [Zero R] (M : Matrix m n R) (j : n) :
    Mᵀ.rowSupportCard j = M.colSupportCard j := rfl

@[simp] lemma rowSupportCard_submatrix_equiv {m' n' : Type*} [Fintype n] [Fintype n'] [Zero R]
    (e₁ : m' ≃ m) (e₂ : n' ≃ n) (M : Matrix m n R) (i : m') :
    (M.submatrix e₁ e₂).rowSupportCard i = M.rowSupportCard (e₁ i) := by
  classical
  rw [rowSupportCard_eq_card_filter, rowSupportCard_eq_card_filter,
    ← Fintype.card_subtype, ← Fintype.card_subtype]
  exact Fintype.card_congr (Equiv.subtypeEquiv e₂ fun _ ↦ Iff.rfl)

@[simp] lemma colSupportCard_submatrix_equiv {m' n' : Type*} [Fintype m] [Fintype m'] [Zero R]
    (e₁ : m' ≃ m) (e₂ : n' ≃ n) (M : Matrix m n R) (j : n') :
    (M.submatrix e₁ e₂).colSupportCard j = M.colSupportCard (e₂ j) := by
  rw [← rowSupportCard_transpose, transpose_submatrix, rowSupportCard_submatrix_equiv,
    rowSupportCard_transpose]

end SupportCard

section BregmanPermanent

variable {n R : Type*} [Fintype n] [DecidableEq n]

/-- **Brégman–Minc Permanent Theorem (real `[0, 1]`-bounded row form)**: for any real matrix
`M : Matrix n n ℝ` with entries in `[0, 1]`,
`M.permanent ≤ ∏ i, Real.bregmanWeight (M.rowSupportCard i)`. -/
theorem permanent_le_prod_bregmanWeight_rowSupportCard {M : Matrix n n ℝ}
    (hM : ∀ i j, 0 ≤ M i j ∧ M i j ≤ 1) :
    M.permanent ≤ ∏ i : n, Real.bregmanWeight (M.rowSupportCard i) := by
  classical
  have hperm_le : M.permanent ≤ (Fintype.card {σ : Perm n // ∀ i : n, M i (σ i) ≠ 0} : ℝ) := by
    rw [← permanent_transpose, permanent, Fintype.card_subtype]
    have hsum : (∑ σ : Perm n, ∏ i : n, M i (σ i)) ≤
        ∑ σ : Perm n, if ∀ i : n, M i (σ i) ≠ 0 then (1 : ℝ) else 0 := by
      refine sum_le_sum fun σ _ ↦ ?_
      split_ifs with hσ
      · simpa using prod_le_prod₀ (s := univ) (fun i _ ↦ (hM i (σ i)).1) fun i _ ↦ (hM i (σ i)).2
      · push Not at hσ; rcases hσ with ⟨i, hi⟩; rw [prod_eq_zero (mem_univ i) hi]
    exact hsum.trans_eq (by rw [sum_boole])
  refine hperm_le.trans ?_
  have hbreg := Equiv.card_subtype_le_prod_bregmanWeight (fun i j : n ↦ M i j ≠ 0)
  exact hbreg.trans_eq (prod_congr rfl fun i _ ↦
    congrArg Real.bregmanWeight (M.rowSupportCard_eq_card_filter i).symm)

/-- **Brégman–Minc Permanent Theorem (real `[0, 1]`-bounded column form)**: for any real matrix
`M : Matrix n n ℝ` with entries in `[0, 1]`,
`M.permanent ≤ ∏ j, Real.bregmanWeight (M.colSupportCard j)`. -/
theorem permanent_le_prod_bregmanWeight_colSupportCard {M : Matrix n n ℝ}
    (hM : ∀ i j, 0 ≤ M i j ∧ M i j ≤ 1) :
    M.permanent ≤ ∏ j : n, Real.bregmanWeight (M.colSupportCard j) := by
  simpa [permanent_transpose] using
    permanent_le_prod_bregmanWeight_rowSupportCard (M := Mᵀ) fun i j ↦ hM j i

/-- **Brégman–Minc Permanent Theorem (semiring `{0, 1}`-matrix row form)**: for any `{0, 1}`-matrix
`M : Matrix n n R` over a commutative semiring `R` and any ring homomorphism `f : R →+* ℝ`,
`f M.permanent ≤ ∏ i, Real.bregmanWeight (M.rowSupportCard i)`. -/
theorem map_permanent_le_prod_bregmanWeight_rowSupportCard [CommSemiring R] (f : R →+* ℝ)
    {M : Matrix n n R} (hM : ∀ i j, M i j = 0 ∨ M i j = 1) :
    f M.permanent ≤ ∏ i : n, Real.bregmanWeight (M.rowSupportCard i) := by
  classical
  have hmap : f M.permanent = (M.map f).permanent := by simp [permanent, map_sum, map_prod]
  have hbounds : ∀ i j, 0 ≤ M.map f i j ∧ M.map f i j ≤ 1 := fun i j ↦ by
    rcases hM i j with h | h <;> simp [h]
  rw [hmap]
  refine (permanent_le_prod_bregmanWeight_rowSupportCard hbounds).trans
    (prod_le_prod₀ (fun _ _ ↦ Real.bregmanWeight_nonneg _) fun i _ ↦ ?_)
  by_cases h1 : (1 : R) = 0
  · have hzero : (M.map f).rowSupportCard i = 0 := by
      rw [rowSupportCard_eq_card_filter, card_eq_zero, filter_eq_empty_iff]
      intro j _; rcases hM i j with h | h <;> simp [h, h1]
    rw [hzero, Real.bregmanWeight_zero]; exact Real.bregmanWeight_nonneg _
  · have heq : (M.map f).rowSupportCard i = M.rowSupportCard i := by
      rw [rowSupportCard_eq_card_filter, rowSupportCard_eq_card_filter]
      congr 1; ext j; rw [mem_filter, mem_filter]
      rcases hM i j with h | h <;> simp [h, h1]
    rw [heq]

/-- **Brégman–Minc Permanent Theorem (semiring `{0, 1}`-matrix column form)**: for any
`{0, 1}`-matrix `M : Matrix n n R` over a commutative semiring `R` and any ring homomorphism
`f : R →+* ℝ`, `f M.permanent ≤ ∏ j, Real.bregmanWeight (M.colSupportCard j)`. -/
theorem map_permanent_le_prod_bregmanWeight_colSupportCard [CommSemiring R] (f : R →+* ℝ)
    {M : Matrix n n R} (hM : ∀ i j, M i j = 0 ∨ M i j = 1) :
    f M.permanent ≤ ∏ j : n, Real.bregmanWeight (M.colSupportCard j) := by
  simpa [permanent_transpose] using
    map_permanent_le_prod_bregmanWeight_rowSupportCard f (M := Mᵀ) fun i j ↦ hM j i

/-- **Brégman–Minc Permanent Theorem (`ℕ` `{0, 1}`-matrix row form)**: for any `{0, 1}`-matrix
`M : Matrix n n ℕ`, `(M.permanent : ℝ) ≤ ∏ i, Real.bregmanWeight (M.rowSupportCard i)`. -/
theorem nat_permanent_le_prod_bregmanWeight_rowSupportCard {M : Matrix n n ℕ}
    (hM : ∀ i j, M i j = 0 ∨ M i j = 1) :
    (M.permanent : ℝ) ≤ ∏ i : n, Real.bregmanWeight (M.rowSupportCard i) := by
  simpa using map_permanent_le_prod_bregmanWeight_rowSupportCard (Nat.castRingHom ℝ) hM

/-- **Brégman–Minc Permanent Theorem (`ℤ` `{0, 1}`-matrix row form)**: for any `{0, 1}`-matrix
`M : Matrix n n ℤ`, `(M.permanent : ℝ) ≤ ∏ i, Real.bregmanWeight (M.rowSupportCard i)`. -/
theorem int_permanent_le_prod_bregmanWeight_rowSupportCard {M : Matrix n n ℤ}
    (hM : ∀ i j, M i j = 0 ∨ M i j = 1) :
    (M.permanent : ℝ) ≤ ∏ i : n, Real.bregmanWeight (M.rowSupportCard i) := by
  simpa using map_permanent_le_prod_bregmanWeight_rowSupportCard (Int.castRingHom ℝ) hM

end BregmanPermanent

end Matrix

namespace SimpleGraph

section BipartiteBregman

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Brégman's Theorem (bipartite bijection form)**: for a finite simple graph `G` bipartite with
parts `X` and `Y`, the number of adjacency-preserving bijections `X ≃ Y` is at most
`∏ x ∈ X, Real.bregmanWeight (G.degree x)`. -/
theorem card_bipartiteEquiv_le_prod_bregmanWeight (G : SimpleGraph V) [DecidableRel G.Adj]
    {X Y : Finset V} (hbip : G.IsBipartiteWith (X : Set V) (Y : Set V)) :
    (Fintype.card {f : X ≃ Y // ∀ x : X, G.Adj x.val (f x).val} : ℝ) ≤
      ∏ x ∈ X, Real.bregmanWeight (G.degree x) := by
  have hdeg : ∀ x : X, (univ.filter fun y : Y ↦ G.Adj x.val y.val).card = G.degree x.val :=
    fun x ↦ by
    rw [← card_neighborFinset_eq_degree, isBipartiteWith_neighborFinset hbip x.property]
    refine card_bij (fun y _ ↦ y.val) (fun y hy ↦ mem_filter.mpr ⟨y.property, (mem_filter.mp hy).2⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h) fun w hw ↦ ?_
    rcases mem_filter.mp hw with ⟨hwY, hadj⟩
    exact ⟨⟨w, hwY⟩, mem_filter.mpr ⟨mem_univ _, hadj⟩, rfl⟩
  have hprod : (∏ x : X, Real.bregmanWeight (univ.filter fun y : Y ↦ G.Adj x.val y.val).card) =
      ∏ x ∈ X, Real.bregmanWeight (G.degree x) := by
    rw [prod_congr rfl fun x _ ↦ congrArg Real.bregmanWeight (hdeg x)]
    simpa using prod_coe_sort X (fun x ↦ Real.bregmanWeight (G.degree x))
  rw [← hprod]
  exact Equiv.card_subtype_le_prod_bregmanWeight (fun (x : X) (y : Y) ↦ G.Adj x.val y.val)

/-- **Brégman's Theorem (natural-logarithm bipartite bijection form)**: under positive matching
count, the natural logarithm of the bijection count is at most
`∑ x ∈ X, Real.log ((G.degree x).factorial : ℝ) / (G.degree x : ℝ)`. -/
theorem log_card_bipartiteEquiv_le_sum_log_factorial_div (G : SimpleGraph V) [DecidableRel G.Adj]
    {X Y : Finset V} (hbip : G.IsBipartiteWith (X : Set V) (Y : Set V))
    (hpos : 0 < Fintype.card {f : X ≃ Y // ∀ x : X, G.Adj x.val (f x).val}) :
    Real.log (Fintype.card {f : X ≃ Y // ∀ x : X, G.Adj x.val (f x).val} : ℝ) ≤
      ∑ x ∈ X, Real.log ((G.degree x).factorial : ℝ) / (G.degree x : ℝ) := by
  have hdeg : ∀ x ∈ X, 0 < G.degree x := fun x hx ↦ by
    obtain ⟨⟨f, hf⟩⟩ := Fintype.card_pos_iff.mp hpos
    rw [← G.card_neighborFinset_eq_degree]
    exact Finset.card_pos.mpr ⟨(f ⟨x, hx⟩).val, (G.mem_neighborFinset x _).mpr (hf ⟨x, hx⟩)⟩
  have hlog := Real.log_le_log (Nat.cast_pos.mpr hpos)
    (card_bipartiteEquiv_le_prod_bregmanWeight G hbip)
  have hprod_log : Real.log (∏ x ∈ X, Real.bregmanWeight (G.degree x)) =
      ∑ x ∈ X, Real.log ((G.degree x).factorial : ℝ) / (G.degree x : ℝ) := by
    rw [Real.log_prod fun x hx ↦ (Real.bregmanWeight_pos (hdeg x hx)).ne']
    exact sum_congr rfl fun x hx ↦ Real.log_bregmanWeight_of_pos (hdeg x hx)
  rwa [hprod_log] at hlog

/-- **Brégman's Theorem (logarithmic bipartite bijection form)**: for any logarithm base `b > 1`
and positive matching count, the base-`b` logarithm of the bijection count is at most
`∑ x ∈ X, Real.logb b ((G.degree x).factorial : ℝ) / (G.degree x : ℝ)`. -/
theorem logb_card_bipartiteEquiv_le_sum_logb_factorial_div (G : SimpleGraph V) [DecidableRel G.Adj]
    {X Y : Finset V} (hbip : G.IsBipartiteWith (X : Set V) (Y : Set V)) {b : ℝ} (hb : 1 < b)
    (hpos : 0 < Fintype.card {f : X ≃ Y // ∀ x : X, G.Adj x.val (f x).val}) :
    Real.logb b (Fintype.card {f : X ≃ Y // ∀ x : X, G.Adj x.val (f x).val} : ℝ) ≤
      ∑ x ∈ X, Real.logb b ((G.degree x).factorial : ℝ) / (G.degree x : ℝ) := by
  have hlogb_pos : 0 < Real.log b := Real.log_pos hb
  have h := div_le_div_of_nonneg_right
    (log_card_bipartiteEquiv_le_sum_log_factorial_div G hbip hpos) hlogb_pos.le
  rw [← Real.logb, sum_div] at h
  exact h.trans_eq (sum_congr rfl fun x _ ↦ by rw [div_right_comm, ← Real.logb])

private noncomputable def perfectMatchingEquivBipartiteEquiv (G : SimpleGraph V)
    {X Y : Finset V} (hbip : G.IsBipartiteWith (X : Set V) (Y : Set V)) (hcover : X ∪ Y = univ) :
    {M : Subgraph G // M.IsPerfectMatching} ≃ {f : X ≃ Y // ∀ x : X, G.Adj x.val (f x).val} := by
  classical
  have hdisj : Disjoint X Y := disjoint_coe.mp hbip.disjoint
  let toFun : {M : Subgraph G // M.IsPerfectMatching} →
      {f : X ≃ Y // ∀ x : X, G.Adj x.val (f x).val} := fun ⟨M, hM⟩ ↦ by
    have huniq := Subgraph.isPerfectMatching_iff.mp hM
    let fwd : X → Y := fun x ↦
      ⟨(huniq x.val).choose, hbip.mem_of_mem_adj x.property (M.adj_sub (huniq x.val).choose_spec.1)⟩
    let bwd : Y → X := fun y ↦
      ⟨(huniq y.val).choose,
        hbip.mem_of_mem_adj' y.property (M.adj_sub (huniq y.val).choose_spec.1).symm⟩
    refine ⟨⟨fwd, bwd, fun x ↦ Subtype.ext ?_, fun y ↦ Subtype.ext ?_⟩,
      fun x ↦ M.adj_sub (huniq x.val).choose_spec.1⟩
    · exact (huniq (fwd x).val).unique (huniq (fwd x).val).choose_spec.1
        (huniq x.val).choose_spec.1.symm
    · exact (huniq (bwd y).val).unique (huniq (bwd y).val).choose_spec.1
        (huniq y.val).choose_spec.1.symm
  let invFun : {f : X ≃ Y // ∀ x : X, G.Adj x.val (f x).val} →
      {M : Subgraph G // M.IsPerfectMatching} := fun ⟨f, hf⟩ ↦ by
    let M : Subgraph G :=
      { verts := Set.univ
        Adj := fun u v ↦ (∃ hu : u ∈ X, (f ⟨u, hu⟩).val = v) ∨ (∃ hv : v ∈ X, (f ⟨v, hv⟩).val = u)
        adj_sub := fun {u v} h ↦ h.elim (fun ⟨hu, heq⟩ ↦ heq ▸ hf ⟨u, hu⟩)
          (fun ⟨hv, heq⟩ ↦ heq ▸ (hf ⟨v, hv⟩).symm)
        edge_vert := fun _ ↦ Set.mem_univ _
        symm.symm := fun _ _ h ↦ h.symm }
    refine ⟨M, Subgraph.isPerfectMatching_iff.mpr fun v ↦ ?_⟩
    rcases mem_union.mp (hcover.symm ▸ mem_univ v) with hvX | hvY
    · refine ⟨(f ⟨v, hvX⟩).val, Or.inl ⟨hvX, rfl⟩, fun w hw ↦ ?_⟩
      rcases hw with ⟨_, rfl⟩ | ⟨hwX, heq⟩
      · rfl
      · exact False.elim (Finset.disjoint_left.mp hdisj hvX (heq ▸ (f ⟨w, hwX⟩).property))
    · refine ⟨(f.symm ⟨v, hvY⟩).val, Or.inr ⟨(f.symm ⟨v, hvY⟩).property, by simp⟩, fun w hw ↦ ?_⟩
      rcases hw with ⟨hvX, _⟩ | ⟨hwX, heq⟩
      · exact False.elim (Finset.disjoint_left.mp hdisj hvX hvY)
      · have hsub : f ⟨w, hwX⟩ = ⟨v, hvY⟩ := Subtype.ext heq
        exact congrArg Subtype.val (f.eq_symm_apply.mpr hsub)
  refine ⟨toFun, invFun, fun ⟨M, hM⟩ ↦ Subtype.ext ?_, fun ⟨f, hf⟩ ↦ Subtype.ext ?_⟩
  · apply Subgraph.ext hM.2.verts_eq_univ.symm; funext u v; apply propext
    have huniq := Subgraph.isPerfectMatching_iff.mp hM
    refine ⟨?_, fun huv ↦ ?_⟩
    · rintro (⟨_, rfl⟩ | ⟨_, rfl⟩)
      · exact (huniq u).choose_spec.1
      · exact (huniq v).choose_spec.1.symm
    · rcases hbip.mem_of_adj (M.adj_sub huv) with ⟨huX, _⟩ | ⟨_, hvX⟩
      · exact Or.inl ⟨huX, (huniq u).unique (huniq u).choose_spec.1 huv⟩
      · exact Or.inr ⟨hvX, (huniq v).unique (huniq v).choose_spec.1 huv.symm⟩
  · ext x; have huniq := Subgraph.isPerfectMatching_iff.mp (invFun ⟨f, hf⟩).property
    exact (huniq x.val).unique (huniq x.val).choose_spec.1 (Or.inl ⟨x.property, rfl⟩)

/-- **Brégman's Theorem (bipartite perfect-matching form)**: for a finite simple graph `G`
bipartite with parts `X` and `Y` covering `Finset.univ`, the number of perfect matchings of `G` is
at most `∏ x ∈ X, Real.bregmanWeight (G.degree x)`. -/
theorem card_perfectMatching_le_prod_bregmanWeight (G : SimpleGraph V) [DecidableRel G.Adj]
    {X Y : Finset V} (hbip : G.IsBipartiteWith (X : Set V) (Y : Set V))
    (hcover : X ∪ Y = univ) [Fintype {M : Subgraph G // M.IsPerfectMatching}] :
    (Fintype.card {M : Subgraph G // M.IsPerfectMatching} : ℝ) ≤
      ∏ x ∈ X, Real.bregmanWeight (G.degree x) := by
  rw [Fintype.card_congr (perfectMatchingEquivBipartiteEquiv G hbip hcover)]
  exact card_bipartiteEquiv_le_prod_bregmanWeight G hbip

/-- **Brégman's Theorem (natural-logarithm perfect-matching form)**: for a finite simple graph `G`
bipartite with parts `X` and `Y` covering `Finset.univ`, under positive matching count, the natural
logarithm of its perfect matching count is at most
`∑ x ∈ X, Real.log ((G.degree x).factorial : ℝ) / (G.degree x : ℝ)`. -/
theorem log_card_perfectMatching_le_sum_log_factorial_div (G : SimpleGraph V) [DecidableRel G.Adj]
    {X Y : Finset V} (hbip : G.IsBipartiteWith (X : Set V) (Y : Set V))
    (hcover : X ∪ Y = univ) [Fintype {M : Subgraph G // M.IsPerfectMatching}]
    (hpos : 0 < Fintype.card {M : Subgraph G // M.IsPerfectMatching}) :
    Real.log (Fintype.card {M : Subgraph G // M.IsPerfectMatching} : ℝ) ≤
      ∑ x ∈ X, Real.log ((G.degree x).factorial : ℝ) / (G.degree x : ℝ) := by
  have heq := Fintype.card_congr (perfectMatchingEquivBipartiteEquiv G hbip hcover)
  rw [heq] at hpos ⊢
  exact log_card_bipartiteEquiv_le_sum_log_factorial_div G hbip hpos

/-- **Brégman's Theorem (logarithmic perfect-matching form)**: for a finite simple graph `G`
bipartite with parts `X` and `Y` covering `Finset.univ`, any logarithm base `b > 1`, and positive
matching count, the base-`b` logarithm of its perfect matching count is at most
`∑ x ∈ X, Real.logb b ((G.degree x).factorial : ℝ) / (G.degree x : ℝ)`. -/
theorem logb_card_perfectMatching_le_sum_logb_factorial_div (G : SimpleGraph V) [DecidableRel G.Adj]
    {X Y : Finset V} (hbip : G.IsBipartiteWith (X : Set V) (Y : Set V))
    (hcover : X ∪ Y = univ) [Fintype {M : Subgraph G // M.IsPerfectMatching}]
    {b : ℝ} (hb : 1 < b)
    (hpos : 0 < Fintype.card {M : Subgraph G // M.IsPerfectMatching}) :
    Real.logb b (Fintype.card {M : Subgraph G // M.IsPerfectMatching} : ℝ) ≤
      ∑ x ∈ X, Real.logb b ((G.degree x).factorial : ℝ) / (G.degree x : ℝ) := by
  have heq := Fintype.card_congr (perfectMatchingEquivBipartiteEquiv G hbip hcover)
  rw [heq] at hpos ⊢
  exact logb_card_bipartiteEquiv_le_sum_logb_factorial_div G hbip hb hpos

end BipartiteBregman

section Sharpness

private instance (d : ℕ) : DecidableRel (completeBipartiteGraph (Fin d) (Fin d)).Adj := fun u v ↦ by
  cases u <;> cases v <;> simp only [completeBipartiteGraph_adj] <;> infer_instance

/-- **Sharpness of Brégman's bound on `K_{d,d}`**: for every `d ≥ 1`, the balanced complete
bipartite graph `completeBipartiteGraph (Fin d) (Fin d)` attains equality in Brégman's bound, with
both the matching count and the Brégman product equal to `d!`. -/
theorem card_bipartiteEquiv_completeBipartiteGraph_eq_prod_bregmanWeight {d : ℕ} (hd : 0 < d)
    [DecidableRel (completeBipartiteGraph (Fin d) (Fin d)).Adj] :
    let X : Finset (Fin d ⊕ Fin d) := univ.image Sum.inl
    let Y : Finset (Fin d ⊕ Fin d) := univ.image Sum.inr
    (Fintype.card
        {f : X ≃ Y // ∀ x : X, (completeBipartiteGraph (Fin d) (Fin d)).Adj x.val (f x).val} : ℝ) =
      ∏ x ∈ X, Real.bregmanWeight ((completeBipartiteGraph (Fin d) (Fin d)).degree x) := by
  intro X Y
  have hXcard : X.card = d := by
    rw [card_image_of_injective _ Sum.inl_injective, card_univ, Fintype.card_fin]
  have hYcard : Y.card = d := by
    rw [card_image_of_injective _ Sum.inr_injective, card_univ, Fintype.card_fin]
  have hlhs : Fintype.card
      {f : X ≃ Y // ∀ x : X, (completeBipartiteGraph (Fin d) (Fin d)).Adj x.val (f x).val} =
      d.factorial := by
    have hadj : ∀ (x : X) (y : Y), (completeBipartiteGraph (Fin d) (Fin d)).Adj x.val y.val := by
      rintro ⟨_, hx⟩ ⟨_, hy⟩
      rcases mem_image.mp hx with ⟨_, _, rfl⟩; rcases mem_image.mp hy with ⟨_, _, rfl⟩
      exact Or.inl ⟨rfl, rfl⟩
    have heq1 : Fintype.card
        {f : X ≃ Y // ∀ x : X, (completeBipartiteGraph (Fin d) (Fin d)).Adj x.val (f x).val} =
        Fintype.card (X ≃ Y) :=
      Fintype.card_congr ⟨Subtype.val, fun f ↦ ⟨f, fun x ↦ hadj x (f x)⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
    have eX : X ≃ Fin d := Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hXcard])
    have eY : Y ≃ Fin d := Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hYcard])
    rw [heq1, Fintype.card_congr (Equiv.equivCongr eX eY), Fintype.card_perm, Fintype.card_fin]
  have hdeg : ∀ x ∈ X, (completeBipartiteGraph (Fin d) (Fin d)).degree x = d := fun x hx ↦ by
    rcases mem_image.mp hx with ⟨i, _, rfl⟩
    rw [← card_neighborFinset_eq_degree,
      show (completeBipartiteGraph (Fin d) (Fin d)).neighborFinset (Sum.inl i) = Y by
        ext v; cases v <;> simp [Y], hYcard]
  have hrhs : (∏ x ∈ X, Real.bregmanWeight ((completeBipartiteGraph (Fin d) (Fin d)).degree x)) =
      (d.factorial : ℝ) := by
    rw [prod_congr rfl fun x hx ↦ congrArg Real.bregmanWeight (hdeg x hx), prod_const, hXcard,
      Real.bregmanWeight_of_pos hd, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _),
      one_div_mul_cancel (Nat.cast_ne_zero.mpr hd.ne'), Real.rpow_one]
  rw [hlhs, hrhs]

private def pathFourAdj : Fin 2 ⊕ Fin 2 → Fin 2 ⊕ Fin 2 → Prop
  | Sum.inl i, Sum.inr j => i.val ≤ j.val
  | Sum.inr j, Sum.inl i => i.val ≤ j.val
  | _, _ => False

private def pathFourGraph : SimpleGraph (Fin 2 ⊕ Fin 2) where
  Adj := pathFourAdj
  symm.symm u v h := by
    cases u <;> cases v
    · exact False.elim h
    · exact h
    · exact h
    · exact False.elim h
  loopless.irrefl u h := by cases u <;> exact h

private instance : DecidableRel pathFourGraph.Adj := fun u v ↦ by
  cases u <;> cases v <;> dsimp [pathFourGraph, pathFourAdj] <;> infer_instance

/-- **Strict inequality witness on `P_4`**: there exists a finite bipartite graph on `Fin 2 ⊕ Fin 2`
(the 4-vertex path `P_4`) with positive degrees and a unique perfect matching whose matching count
`1` is strictly less than its Brégman upper bound `√2`. -/
theorem exists_bipartite_card_bipartiteEquiv_lt_prod_bregmanWeight :
    ∃ (G : SimpleGraph (Fin 2 ⊕ Fin 2)) (_ : DecidableRel G.Adj),
      let X : Finset (Fin 2 ⊕ Fin 2) := univ.image Sum.inl
      let Y : Finset (Fin 2 ⊕ Fin 2) := univ.image Sum.inr
      G.IsBipartiteWith (X : Set (Fin 2 ⊕ Fin 2)) (Y : Set (Fin 2 ⊕ Fin 2)) ∧
        (Fintype.card {f : X ≃ Y // ∀ x : X, G.Adj x.val (f x).val} : ℝ) <
          ∏ x ∈ X, Real.bregmanWeight (G.degree x) := by
  refine ⟨pathFourGraph, inferInstance, ⟨?_, ?_⟩, ?_⟩
  · rw [Set.disjoint_left]; intro v hvX hvY
    rcases mem_image.mp (mem_coe.mp hvX) with ⟨_, _, hi⟩
    rcases mem_image.mp (mem_coe.mp hvY) with ⟨_, _, hj⟩
    exact Sum.inl_ne_inr (hi.trans hj.symm)
  · intro u v huv; cases u <;> cases v
    · exact False.elim huv
    · exact Or.inl ⟨mem_coe.mpr (mem_image_of_mem _ (mem_univ _)),
        mem_coe.mpr (mem_image_of_mem _ (mem_univ _))⟩
    · exact Or.inr ⟨mem_coe.mpr (mem_image_of_mem _ (mem_univ _)),
        mem_coe.mpr (mem_image_of_mem _ (mem_univ _))⟩
    · exact False.elim huv
  · let X : Finset (Fin 2 ⊕ Fin 2) := univ.image Sum.inl
    let Y : Finset (Fin 2 ⊕ Fin 2) := univ.image Sum.inr
    have hcard : Fintype.card {f : X ≃ Y // ∀ x : X, pathFourGraph.Adj x.val (f x).val} = 1 := by
      let f₀ : X ≃ Y :=
        ⟨fun x ↦ ⟨Sum.inr (match x.val with | Sum.inl i => i | Sum.inr j => j),
            mem_image_of_mem _ (mem_univ _)⟩,
         fun y ↦ ⟨Sum.inl (match y.val with | Sum.inl i => i | Sum.inr j => j),
            mem_image_of_mem _ (mem_univ _)⟩,
         fun ⟨_, hv⟩ ↦ by rcases mem_image.mp hv with ⟨_, _, rfl⟩; rfl,
         fun ⟨_, hv⟩ ↦ by rcases mem_image.mp hv with ⟨_, _, rfl⟩; rfl⟩
      refine Fintype.card_eq_one_iff.mpr
        ⟨⟨f₀, fun ⟨_, hv⟩ ↦ by rcases mem_image.mp hv with ⟨_, _, rfl⟩; exact le_rfl⟩,
          fun ⟨f, hf⟩ ↦ Subtype.ext ?_⟩
      have h1 : f ⟨Sum.inl 1, mem_image_of_mem _ (mem_univ _)⟩ =
          ⟨Sum.inr 1, mem_image_of_mem _ (mem_univ _)⟩ := by
        rcases mem_image.mp (f ⟨Sum.inl 1, mem_image_of_mem _ (mem_univ _)⟩).property with ⟨j, _,
          hj⟩
        have hadj1 := hf ⟨Sum.inl 1, mem_image_of_mem _ (mem_univ _)⟩; rw [← hj] at hadj1
        have hle : (1 : ℕ) ≤ j.val := hadj1
        have hj1 : j = 1 := Fin.ext (by omega)
        exact Subtype.ext (hj.symm.trans (by rw [hj1]))
      ext ⟨_, hv⟩; rcases mem_image.mp hv with ⟨i, _, rfl⟩; fin_cases i
      · rcases mem_image.mp (f ⟨Sum.inl 0, mem_image_of_mem _ (mem_univ _)⟩).property with ⟨j, _,
        hj⟩
        have hne : f ⟨Sum.inl 0, mem_image_of_mem _ (mem_univ _)⟩ ≠
            f ⟨Sum.inl 1, mem_image_of_mem _ (mem_univ _)⟩ := fun h ↦ by
          have := congrArg Subtype.val (f.injective h); simp at this
        have hjne : j ≠ 1 := fun hj1 ↦ hne (Subtype.ext (hj.symm.trans (by rw [hj1, h1])))
        have hj0 : j = 0 := Fin.ext (by omega)
        simpa [f₀, hj0] using hj.symm
      · simpa [f₀] using congrArg Subtype.val h1
    have hXpair : X = {Sum.inl 0, Sum.inl 1} := by
      ext v; cases v with | inl i => fin_cases i <;> simp [X] | inr _ => simp [X]
    have hdeg0 : pathFourGraph.degree (Sum.inl 0) = 2 := by
      rw [← card_neighborFinset_eq_degree,
        show pathFourGraph.neighborFinset (Sum.inl 0) = {Sum.inr 0, Sum.inr 1} by
          ext v; rw [mem_neighborFinset]; cases v with
          | inl _ => simp [pathFourGraph, pathFourAdj]
          | inr j => fin_cases j <;> simp [pathFourGraph, pathFourAdj], card_pair (by decide)]
    have hdeg1 : pathFourGraph.degree (Sum.inl 1) = 1 := by
      rw [← card_neighborFinset_eq_degree,
        show pathFourGraph.neighborFinset (Sum.inl 1) = {Sum.inr 1} by
          ext v; rw [mem_neighborFinset]; cases v with
          | inl _ => simp [pathFourGraph, pathFourAdj]
          | inr j => fin_cases j <;> simp [pathFourGraph, pathFourAdj], card_singleton]
    change (Fintype.card {f : X ≃ Y // ∀ x : X, pathFourGraph.Adj x.val (f x).val} : ℝ) <
      ∏ x ∈ X, Real.bregmanWeight (pathFourGraph.degree x)
    rw [hcard, hXpair, prod_pair (by decide), hdeg0, hdeg1, Real.bregmanWeight_two,
      Real.bregmanWeight_one, mul_one, Nat.cast_one]
    have hsq : (1 : ℝ) ^ 2 < (Real.sqrt 2) ^ 2 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
    nlinarith [Real.sqrt_nonneg 2]

end Sharpness

end SimpleGraph
