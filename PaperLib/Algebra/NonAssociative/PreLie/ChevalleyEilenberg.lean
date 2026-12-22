module

public import PaperLib.Algebra.NonAssociative.PreLie.GradedLie
public import PaperLib.Algebra.NonAssociative.PreLie.BlockUnshuffle

/-!
# Chevalley--Eilenberg Coboundary Formula for Degree-`1` Matsushima--Nijenhuis Brackets

This module establishes the explicit pointwise Chevalley--Eilenberg coboundary expansion for the
degree-`1` adjoint bracket `[ofBilin mul, P]` and its degree-`1` specialization
`[ofBilin mul₁, ofBilin mul₂]` in the Matsushima--Nijenhuis cochain complex over an arbitrary
commutative ring `R`.

## Main declarations

- `PreLie.mnBracket_ofBilin_apply`: explicit alternating-sum formula for
  `((-1)^p • mnBracket (PreLieCochain.ofBilin mul) P).apply xs z`.
- `PreLie.mnBracket_ofBilin_ofBilin_apply`: explicit `8`-term compatibility formula for
  `(mnBracket (PreLieCochain.ofBilin mul₁) (PreLieCochain.ofBilin mul₂)).apply xs z`.

## References

* Shanshan Liu, Liangyun Chen, *Deformations and abelian extensions of compatible pre-Lie
  algebras*, arXiv:2302.07178 (2023) (source licensed under CC BY 4.0).
-/

public section

namespace PreLie

private lemma negOnePow_even_mul_two (a : ℕ) : (-1 : ℤ) ^ (2 * a) = 1 := by
  rw [pow_mul]; norm_num

private lemma negOnePow_mod_two_eq {a b : ℕ} (h : a % 2 = b % 2) :
    (-1 : ℤ) ^ a = (-1 : ℤ) ^ b := by
  rw [← Nat.div_add_mod a 2, ← Nat.div_add_mod b 2, h, pow_add, pow_add,
    negOnePow_even_mul_two, negOnePow_even_mul_two]

/-! ### Chevalley--Eilenberg Coboundary Formula for Degree-`1` Brackets -/

section ChevalleyEilenberg

variable {R g : Type*} [CommRing R] [AddCommGroup g] [Module R g]

private lemma sum_unshuffle2_one_left {M : Type*} [AddCommGroup M] (p : ℕ)
    (F : Fin (p + 1) → (Fin p → Fin (p + 1)) → M) :
    (∑ σ ∈ unshuffle2Finset 1 p,
      (Equiv.Perm.sign σ : ℤ) •
        F (finCongr (Nat.add_comm 1 p) (σ 0))
          (fun k : Fin p ↦ finCongr (Nat.add_comm 1 p) (σ (Fin.natAdd 1 k)))) =
    ∑ i : Fin (p + 1), (-1 : ℤ) ^ (i : ℕ) • F i (fun k : Fin p ↦ i.succAbove k) := by
  let fc := finCongr (Nat.add_comm 1 p)
  refine Finset.sum_nbij (fun σ ↦ fc (σ 0))
    (fun _ _ ↦ Finset.mem_univ _)
    (fun σ₁ hσ₁ σ₂ hσ₂ h0 ↦ ?_)
    (fun i _ ↦ ?_)
    (fun σ hσ ↦ ?_)
  · rw [Finset.mem_coe, mem_unshuffle2Finset_iff, isUnshuffle2_def] at hσ₁ hσ₂
    have h0' : σ₁ 0 = σ₂ 0 := fc.injective h0
    have htail : (fun k : Fin p ↦ σ₁ (Fin.natAdd 1 k)) = (fun k : Fin p ↦ σ₂ (Fin.natAdd 1 k)) := by
      refine (hσ₁.2.range_inj_of_wellFoundedLT hσ₂.2).mp ?_
      ext w; simp only [Set.mem_range]
      refine ⟨fun ⟨k, hk⟩ ↦ ?_, fun ⟨k, hk⟩ ↦ ?_⟩
      · obtain ⟨x, hx⟩ := σ₂.surjective w
        obtain ⟨m, hm⟩ := x
        cases m with
        | zero =>
          exfalso
          have hx0 : (⟨0, hm⟩ : Fin (1 + p)) = 0 := Fin.ext rfl
          rw [hx0] at hx
          have h1 : σ₁ (Fin.natAdd 1 k) = σ₁ 0 := hk.trans (hx.symm.trans h0'.symm)
          have := congrArg Fin.val (σ₁.injective h1); simp at this
        | succ k' =>
          have hxk : (⟨k' + 1, hm⟩ : Fin (1 + p)) = Fin.natAdd 1 ⟨k', by omega⟩ :=
            Fin.ext (by simp; omega)
          rw [hxk] at hx
          exact ⟨⟨k', by omega⟩, hx⟩
      · obtain ⟨x, hx⟩ := σ₁.surjective w
        obtain ⟨m, hm⟩ := x
        cases m with
        | zero =>
          exfalso
          have hx0 : (⟨0, hm⟩ : Fin (1 + p)) = 0 := Fin.ext rfl
          rw [hx0] at hx
          have h1 : σ₂ (Fin.natAdd 1 k) = σ₂ 0 := hk.trans (hx.symm.trans h0')
          have := congrArg Fin.val (σ₂.injective h1); simp at this
        | succ k' =>
          have hxk : (⟨k' + 1, hm⟩ : Fin (1 + p)) = Fin.natAdd 1 ⟨k', by omega⟩ :=
            Fin.ext (by simp; omega)
          rw [hxk] at hx
          exact ⟨⟨k', by omega⟩, hx⟩
    refine Equiv.ext fun x ↦ ?_
    obtain ⟨m, hm⟩ := x
    cases m with
    | zero => exact h0'
    | succ k =>
      have hxk : (⟨k + 1, hm⟩ : Fin (1 + p)) = Fin.natAdd 1 ⟨k, by omega⟩ :=
        Fin.ext (by simp; omega)
      rw [hxk]
      exact congrFun htail ⟨k, by omega⟩
  · let σ : Equiv.Perm (Fin (1 + p)) := (Fin.cycleRange (fc.symm i))⁻¹
    have hσ0 : σ 0 = fc.symm i := cycleRange_inv_zero (fc.symm i)
    have hσk (k : Fin p) : σ (Fin.natAdd 1 k) = fc.symm (i.succAbove k) := by
      have h1 : (Fin.natAdd 1 k : Fin (1 + p)) = fc.symm k.succ := Fin.ext (by simp [fc]; omega)
      rw [show σ (Fin.natAdd 1 k) = (Fin.cycleRange (fc.symm i))⁻¹ (Fin.natAdd 1 k) from rfl,
        h1, cycleRange_inv_finCongr, cycleRange_inv_succ]
    refine ⟨σ, ?_, by simp [hσ0, fc]⟩
    rw [Finset.mem_coe, mem_unshuffle2Finset_iff, isUnshuffle2_def]
    refine ⟨fun a b hab ↦ by fin_cases a; fin_cases b; simp at hab, fun a b hab ↦ ?_⟩
    dsimp only
    rw [hσk a, hσk b, Fin.lt_def]
    exact i.strictMono_succAbove hab
  · rw [mem_unshuffle2Finset_iff, isUnshuffle2_def] at hσ
    let i := fc (σ 0)
    have hσ_eq : σ = (Fin.cycleRange (fc.symm i))⁻¹ := by
      have h0 : σ 0 = (Fin.cycleRange (fc.symm i))⁻¹ 0 := by
        rw [cycleRange_inv_zero]; simp [i]
      have htail : (fun k : Fin p ↦ σ (Fin.natAdd 1 k)) =
          (fun k : Fin p ↦ (Fin.cycleRange (fc.symm i))⁻¹ (Fin.natAdd 1 k)) := by
        refine (hσ.2.range_inj_of_wellFoundedLT ?_).mp ?_
        · intro a b hab
          have hk (u : Fin p) : (Fin.cycleRange (fc.symm i))⁻¹ (Fin.natAdd 1 u) =
              fc.symm (i.succAbove u) := by
            have h1 : (Fin.natAdd 1 u : Fin (1 + p)) = fc.symm u.succ :=
              Fin.ext (by simp [fc]; omega)
            rw [h1, cycleRange_inv_finCongr, cycleRange_inv_succ]
          dsimp only
          rw [hk a, hk b, Fin.lt_def]; exact i.strictMono_succAbove hab
        · ext w; simp only [Set.mem_range]
          refine ⟨fun ⟨k, hk⟩ ↦ ?_, fun ⟨k, hk⟩ ↦ ?_⟩
          · obtain ⟨x, hx⟩ := ((Fin.cycleRange (fc.symm i))⁻¹).surjective w
            obtain ⟨m, hm⟩ := x
            cases m with
            | zero =>
              exfalso
              have hx0 : (⟨0, hm⟩ : Fin (1 + p)) = 0 := Fin.ext rfl
              rw [hx0] at hx
              have h1 : σ (Fin.natAdd 1 k) = σ 0 := hk.trans (hx.symm.trans h0.symm)
              have := congrArg Fin.val (σ.injective h1); simp at this
            | succ k' =>
              have hxk : (⟨k' + 1, hm⟩ : Fin (1 + p)) = Fin.natAdd 1 ⟨k', by omega⟩ :=
                Fin.ext (by simp; omega)
              rw [hxk] at hx
              exact ⟨⟨k', by omega⟩, hx⟩
          · obtain ⟨x, hx⟩ := σ.surjective w
            obtain ⟨m, hm⟩ := x
            cases m with
            | zero =>
              exfalso
              have hx0 : (⟨0, hm⟩ : Fin (1 + p)) = 0 := Fin.ext rfl
              rw [hx0] at hx
              have h1 : (Fin.cycleRange (fc.symm i))⁻¹ (Fin.natAdd 1 k) =
                  (Fin.cycleRange (fc.symm i))⁻¹ 0 := hk.trans (hx.symm.trans h0)
              have := congrArg Fin.val (((Fin.cycleRange (fc.symm i))⁻¹).injective h1); simp at this
            | succ k' =>
              have hxk : (⟨k' + 1, hm⟩ : Fin (1 + p)) = Fin.natAdd 1 ⟨k', by omega⟩ :=
                Fin.ext (by simp; omega)
              rw [hxk] at hx
              exact ⟨⟨k', by omega⟩, hx⟩
      refine Equiv.ext fun x ↦ ?_
      obtain ⟨m, hm⟩ := x
      cases m with
      | zero => exact h0
      | succ k =>
        have hxk : (⟨k + 1, hm⟩ : Fin (1 + p)) = Fin.natAdd 1 ⟨k, by omega⟩ :=
          Fin.ext (by simp; omega)
        rw [hxk]
        exact congrFun htail ⟨k, by omega⟩
    have hsign : (Equiv.Perm.sign σ : ℤ) = (-1 : ℤ) ^ (i : ℕ) := by
      rw [hσ_eq, Equiv.Perm.sign_inv, sign_cycleRange_fin]; simp [i, fc]
    have htail_eq : (fun k : Fin p ↦ fc (σ (Fin.natAdd 1 k))) =
        (fun k : Fin p ↦ i.succAbove k) := by
      refine funext fun k ↦ ?_
      rw [hσ_eq]
      have h1 : (Fin.natAdd 1 k : Fin (1 + p)) = fc.symm k.succ := Fin.ext (by simp [fc]; omega)
      rw [h1, cycleRange_inv_finCongr, cycleRange_inv_succ, fc.apply_symm_apply]
    rw [hsign, htail_eq]

private lemma sum_unshuffle2_one_right {M : Type*} [AddCommGroup M] (p : ℕ)
    (F : (Fin p → Fin (p + 1)) → Fin (p + 1) → M) :
    (∑ σ ∈ unshuffle2Finset p 1,
      (Equiv.Perm.sign σ : ℤ) •
        F (fun k : Fin p ↦ σ (Fin.castAdd 1 k)) (σ (Fin.natAdd p 0))) =
    ∑ i : Fin (p + 1), ((-1 : ℤ) ^ (i : ℕ) * (-1 : ℤ) ^ p) •
      F (fun k : Fin p ↦ i.succAbove k) i := by
  have hswap := sum_unshuffle2_swap_blocks (M := M) p 1
    (fun f w ↦ F f (w 0))
  have hcast : Fin.castAdd p (0 : Fin 1) = (0 : Fin (1 + p)) := Fin.ext rfl
  simp only [mul_one, hcast] at hswap
  have hsmul : ∀ (c : ℤ) (s : Finset (Fin (p + 1))) (f : Fin (p + 1) → M),
      c • ∑ i ∈ s, f i = ∑ i ∈ s, c • f i := by
    intro c s f
    induction s using Finset.induction with
    | empty => simp
    | insert a s ha ih => simp [ha, ih, smul_add]
  rw [hswap, sum_unshuffle2_one_left p (fun i f ↦ F f i), hsmul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [smul_smul, mul_comm ((-1 : ℤ) ^ p)]

private lemma sum_unshuffle3_one_one_p {M : Type*} [AddCommGroup M] (p' : ℕ)
    (F : Fin (p' + 2) → Fin (p' + 2) → (Fin p' → Fin (p' + 2)) → M) :
    (∑ σ ∈ unshuffle3Finset 1 1 p',
      (Equiv.Perm.sign σ : ℤ) •
        F (finCongr (by omega : 1 + 1 + p' = p' + 2) (σ 0))
          (finCongr (by omega : 1 + 1 + p' = p' + 2) (σ 1))
          (fun k : Fin p' ↦ finCongr (by omega : 1 + 1 + p' = p' + 2) (σ (Fin.natAdd 2 k)))) =
    ∑ i : Fin (p' + 2), ∑ j : Fin (p' + 2),
      if hij : i < j then
        (-1 : ℤ) ^ ((i : ℕ) + (j : ℕ) + 1) •
          (F i j (fun k : Fin p' ↦ j.succAbove
            ((⟨(i : ℕ), Nat.lt_of_lt_of_le hij (Nat.le_of_lt_succ j.isLt)⟩ :
              Fin (p' + 1)).succAbove k)) -
           F j i (fun k : Fin p' ↦ j.succAbove
            ((⟨(i : ℕ), Nat.lt_of_lt_of_le hij (Nat.le_of_lt_succ j.isLt)⟩ :
              Fin (p' + 1)).succAbove k)))
      else 0 := by
  classical
  let fc : Fin (1 + 1 + p') ≃ Fin (p' + 2) := finCongr (by omega : 1 + 1 + p' = p' + 2)
  have hsplit :
      (∑ σ ∈ unshuffle3Finset 1 1 p',
        (Equiv.Perm.sign σ : ℤ) • F (fc (σ 0)) (fc (σ 1)) (fun k : Fin p' ↦ fc (σ (Fin.natAdd 2
          k)))) =
      (∑ σ ∈ (unshuffle3Finset 1 1 p').filter (fun σ ↦ σ 0 < σ 1),
        (Equiv.Perm.sign σ : ℤ) • F (fc (σ 0)) (fc (σ 1)) (fun k : Fin p' ↦ fc (σ (Fin.natAdd 2
          k)))) +
      (∑ σ ∈ (unshuffle3Finset 1 1 p').filter (fun σ ↦ ¬(σ 0 < σ 1)),
        (Equiv.Perm.sign σ : ℤ) • F (fc (σ 0)) (fc (σ 1)) (fun k : Fin p' ↦ fc (σ (Fin.natAdd 2
          k)))) :=
    (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  rw [hsplit]
  let sw01 : Equiv.Perm (Fin (1 + 1 + p')) := Equiv.swap 0 1
  have h01 : (0 : Fin (1 + 1 + p')) ≠ 1 := by
    intro h
    have hv := congrArg Fin.val h
    change 0 = 1 % (1 + 1 + p') at hv
    rw [Nat.mod_eq_of_lt (by omega)] at hv
    omega
  have hsw01_sign : (Equiv.Perm.sign sw01 : ℤ) = -1 := by
    rw [show sw01 = Equiv.swap (0 : Fin (1 + 1 + p')) 1 from rfl, Equiv.Perm.sign_swap h01]
    rfl
  have hne0 (u : Fin p') : Fin.natAdd (1 + 1) u ≠ 0 := by
    intro h; have hv := congrArg Fin.val h; simp at hv
  have hne1 (u : Fin p') : Fin.natAdd (1 + 1) u ≠ 1 := by
    intro h
    have hv := congrArg Fin.val h
    change 1 + 1 + u.val = 1 % (1 + 1 + p') at hv
    rw [Nat.mod_eq_of_lt (by omega)] at hv
    omega
  have hgt_eq :
      (∑ σ ∈ (unshuffle3Finset 1 1 p').filter (fun σ ↦ ¬(σ 0 < σ 1)),
        (Equiv.Perm.sign σ : ℤ) • F (fc (σ 0)) (fc (σ 1)) (fun k : Fin p' ↦ fc (σ (Fin.natAdd 2
          k)))) =
      ∑ σ ∈ (unshuffle3Finset 1 1 p').filter (fun σ ↦ σ 0 < σ 1),
        (Equiv.Perm.sign σ : ℤ) • (-F (fc (σ 1)) (fc (σ 0)) (fun k : Fin p' ↦ fc (σ (Fin.natAdd 2
          k)))) := by
    refine Finset.sum_nbij (fun σ ↦ σ * sw01)
      (fun σ hσ ↦ ?_) (fun σ₁ _ σ₂ _ h ↦ mul_right_cancel h)
      (fun τ hτ ↦ ⟨τ * sw01, ?_, by refine Equiv.ext fun x ↦ ?_; simp [sw01]⟩) (fun σ _ ↦ ?_)
    · rw [Finset.mem_filter, mem_unshuffle3Finset_iff, isUnshuffle3_def] at hσ
      rw [Finset.mem_filter, mem_unshuffle3Finset_iff, isUnshuffle3_def]
      have hne : σ 0 ≠ σ 1 := σ.injective.ne h01
      refine ⟨⟨fun a b hab ↦ by fin_cases a; fin_cases b; simp at hab,
        fun a b hab ↦ by fin_cases a; fin_cases b; simp at hab,
        fun a b hab ↦ ?_⟩, ?_⟩
      · have hk (u : Fin p') : (σ * sw01) (Fin.natAdd (1 + 1) u) = σ (Fin.natAdd (1 + 1) u) := by
          simp only [Equiv.Perm.coe_mul, Function.comp_apply, sw01,
            Equiv.swap_apply_of_ne_of_ne (hne0 u) (hne1 u)]
        dsimp only; rw [hk a, hk b]; exact hσ.1.2.2 hab
      · simp only [Equiv.Perm.coe_mul, Function.comp_apply, sw01, Equiv.swap_apply_left,
          Equiv.swap_apply_right]
        exact lt_of_le_of_ne (not_lt.mp hσ.2) hne.symm
    · rw [Finset.mem_coe, Finset.mem_filter, mem_unshuffle3Finset_iff, isUnshuffle3_def] at hτ
      rw [Finset.mem_coe, Finset.mem_filter, mem_unshuffle3Finset_iff, isUnshuffle3_def]
      refine ⟨⟨fun a b hab ↦ by fin_cases a; fin_cases b; simp at hab,
        fun a b hab ↦ by fin_cases a; fin_cases b; simp at hab,
        fun a b hab ↦ ?_⟩, ?_⟩
      · have hk (u : Fin p') : (τ * sw01) (Fin.natAdd (1 + 1) u) = τ (Fin.natAdd (1 + 1) u) := by
          simp only [Equiv.Perm.coe_mul, Function.comp_apply, sw01,
            Equiv.swap_apply_of_ne_of_ne (hne0 u) (hne1 u)]
        dsimp only; rw [hk a, hk b]; exact hτ.1.2.2 hab
      · simp only [Equiv.Perm.coe_mul, Function.comp_apply, sw01, Equiv.swap_apply_left,
          Equiv.swap_apply_right]
        exact not_lt.mpr (le_of_lt hτ.2)
    · have htail :
          (fun k : Fin p' ↦ fc ((σ * sw01) (Fin.natAdd 2 k))) =
            fun k : Fin p' ↦ fc (σ (Fin.natAdd 2 k)) :=
        funext fun k ↦ by
          simp only [Equiv.Perm.coe_mul, Function.comp_apply, sw01,
            Equiv.swap_apply_of_ne_of_ne (hne0 k) (hne1 k)]
      rw [htail, Equiv.Perm.sign_mul, Units.val_mul, hsw01_sign, mul_neg_one, neg_zsmul]
      simp only [Equiv.Perm.coe_mul, Function.comp_apply, sw01, Equiv.swap_apply_left,
        Equiv.swap_apply_right, smul_neg, neg_neg]
  rw [hgt_eq, ← Finset.sum_add_distrib]
  simp_rw [← smul_add, ← sub_eq_add_neg]
  have hRHS :
      (∑ i : Fin (p' + 2), ∑ j : Fin (p' + 2),
        if hij : i < j then
          (-1 : ℤ) ^ ((i : ℕ) + (j : ℕ) + 1) •
            (F i j (fun k : Fin p' ↦ j.succAbove
              ((⟨(i : ℕ), Nat.lt_of_lt_of_le hij (Nat.le_of_lt_succ j.isLt)⟩ :
                Fin (p' + 1)).succAbove k)) -
             F j i (fun k : Fin p' ↦ j.succAbove
              ((⟨(i : ℕ), Nat.lt_of_lt_of_le hij (Nat.le_of_lt_succ j.isLt)⟩ :
                Fin (p' + 1)).succAbove k)))
        else 0) =
      ∑ x ∈ (Finset.univ : Finset (Fin (p' + 2))).sigma
        (fun i ↦ Finset.univ.filter (fun j : Fin (p' + 2) ↦ i < j)),
        if hij : x.1 < x.2 then
          (-1 : ℤ) ^ ((x.1 : ℕ) + (x.2 : ℕ) + 1) •
            (F x.1 x.2 (fun k : Fin p' ↦ x.2.succAbove
              ((⟨(x.1 : ℕ), Nat.lt_of_lt_of_le hij (Nat.le_of_lt_succ x.2.isLt)⟩ :
                Fin (p' + 1)).succAbove k)) -
             F x.2 x.1 (fun k : Fin p' ↦ x.2.succAbove
              ((⟨(x.1 : ℕ), Nat.lt_of_lt_of_le hij (Nat.le_of_lt_succ x.2.isLt)⟩ :
                Fin (p' + 1)).succAbove k)))
        else 0 := by
    symm
    rw [Finset.sum_sigma]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs <;> rfl
  rw [hRHS]
  let emb : Fin (p' + 1) ↪ Fin (p' + 2) := ⟨Fin.succ, Fin.succ_injective _⟩
  have hnot : (0 : Fin (p' + 2)) ∉ Set.range emb := by
    rintro ⟨y, hy'⟩
    exact Fin.succ_ne_zero y hy'
  have h1eq : (1 : Fin (p' + 2)) = emb (0 : Fin (p' + 1)) :=
    Fin.ext (by change 1 % (p' + 2) = 1; rw [Nat.mod_eq_of_lt (by omega)])
  have hfc_zero : fc (0 : Fin (1 + 1 + p')) = (0 : Fin (p' + 2)) := Fin.ext rfl
  have hfc_one : fc (1 : Fin (1 + 1 + p')) = (1 : Fin (p' + 2)) :=
    Fin.ext (by
      change 1 % (2 + p') = 1 % (p' + 2)
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)])
  have hfc_natAdd (k : Fin p') : fc (Fin.natAdd 2 k) = emb k.succ :=
    Fin.ext (by simp [fc, emb])
  refine (Finset.sum_nbij
    (fun x : (i : Fin (p' + 2)) × Fin (p' + 2) ↦
      Equiv.permCongr fc.symm
        ((Fin.cycleRange x.1)⁻¹ *
          embedPerm emb
            (Fin.cycleRange (⟨x.2.val - 1, by have := x.2.isLt; omega⟩ : Fin (p' + 1)))⁻¹))
    (fun x hx ↦ ?_) (fun x hx y hy hxy ↦ ?_) (fun σ hσ ↦ ?_) (fun x hx ↦ ?_)).symm
  · rw [Finset.mem_sigma, Finset.mem_filter] at hx
    have hij : x.1 < x.2 := hx.2.2
    have hij' : (x.1 : ℕ) < (x.2 : ℕ) := hij
    let j' : Fin (p' + 1) := ⟨x.2.val - 1, by omega⟩
    let τ : Equiv.Perm (Fin (p' + 2)) :=
      (Fin.cycleRange x.1)⁻¹ * embedPerm emb (Fin.cycleRange j')⁻¹
    have h0 : τ 0 = x.1 := by
      simp only [τ, Equiv.Perm.coe_mul, Function.comp_apply,
        embedPerm_apply_not_mem emb _ hnot, cycleRange_inv_zero]
    have h1 : τ 1 = x.2 := by
      simp only [τ, Equiv.Perm.coe_mul, Function.comp_apply, h1eq, embedPerm_apply_image,
        cycleRange_inv_zero]
      change (Fin.cycleRange x.1)⁻¹ j'.succ = x.2
      rw [cycleRange_inv_succ,
        Fin.succAbove_of_le_castSucc x.1 j' (by simp [Fin.le_def, j']; omega)]
      exact Fin.ext (by simp [j']; omega)
    have hk (k : Fin p') : τ (emb k.succ) =
        x.2.succAbove ((⟨x.1.val, by omega⟩ : Fin (p' + 1)).succAbove k) := by
      simp only [τ, Equiv.Perm.coe_mul, Function.comp_apply, embedPerm_apply_image,
        cycleRange_inv_succ]
      change (Fin.cycleRange x.1)⁻¹ (j'.succAbove k).succ = _
      rw [cycleRange_inv_succ]
      refine Fin.ext ?_
      simp only [Fin.succAbove, Fin.lt_def]
      split_ifs <;> simp only [Fin.val_castSucc, Fin.val_succ, j'] at * <;> omega
    have hfc0 : fc ((Equiv.permCongr fc.symm τ) 0) = x.1 := by
      simp only [Equiv.permCongr_apply, fc.apply_symm_apply, Equiv.symm_symm, hfc_zero, h0]
    have hfc1 : fc ((Equiv.permCongr fc.symm τ) 1) = x.2 := by
      simp only [Equiv.permCongr_apply, fc.apply_symm_apply, Equiv.symm_symm, hfc_one, h1]
    have hfck (k : Fin p') : fc ((Equiv.permCongr fc.symm τ) (Fin.natAdd 2 k)) =
        x.2.succAbove ((⟨x.1.val, by omega⟩ : Fin (p' + 1)).succAbove k) := by
      simp only [Equiv.permCongr_apply, fc.apply_symm_apply, Equiv.symm_symm, hfc_natAdd, hk]
    rw [Finset.mem_filter, mem_unshuffle3Finset_iff, isUnshuffle3_def]
    refine ⟨⟨fun a b hab ↦ by fin_cases a; fin_cases b; simp at hab,
      fun a b hab ↦ by fin_cases a; fin_cases b; simp at hab,
      fun a b hab ↦ ?_⟩, ?_⟩
    · rw [Fin.lt_def]
      change (fc ((Equiv.permCongr fc.symm τ) (Fin.natAdd 2 a)) : ℕ) <
        (fc ((Equiv.permCongr fc.symm τ) (Fin.natAdd 2 b)) : ℕ)
      rw [← Fin.lt_def, hfck a, hfck b]
      exact x.2.strictMono_succAbove
        ((⟨x.1.val, by omega⟩ : Fin (p' + 1)).strictMono_succAbove hab)
    · rw [Fin.lt_def]
      change (fc ((Equiv.permCongr fc.symm τ) 0) : ℕ) <
        (fc ((Equiv.permCongr fc.symm τ) 1) : ℕ)
      rw [← Fin.lt_def, hfc0, hfc1]
      exact hij
  · rw [Finset.mem_coe, Finset.mem_sigma, Finset.mem_filter] at hx hy
    have hijx : (x.1 : ℕ) < (x.2 : ℕ) := hx.2.2
    have hijy : (y.1 : ℕ) < (y.2 : ℕ) := hy.2.2
    have hxy' := (Equiv.permCongr fc.symm).injective hxy
    have h0 := congrArg (fun τ : Equiv.Perm (Fin (p' + 2)) ↦ τ 0) hxy'
    have h1 := congrArg (fun τ : Equiv.Perm (Fin (p' + 2)) ↦ τ 1) hxy'
    simp only [Equiv.Perm.coe_mul, Function.comp_apply,
      embedPerm_apply_not_mem emb _ hnot, cycleRange_inv_zero] at h0
    simp only [Equiv.Perm.coe_mul, Function.comp_apply, h1eq, embedPerm_apply_image,
      cycleRange_inv_zero] at h1
    change (Fin.cycleRange x.1)⁻¹ (⟨x.2.val - 1, by have := x.2.isLt; omega⟩ : Fin (p' + 1)).succ =
        (Fin.cycleRange y.1)⁻¹ (⟨y.2.val - 1, by have := y.2.isLt; omega⟩ : Fin (p' + 1)).succ at h1
    rw [cycleRange_inv_succ, cycleRange_inv_succ,
      Fin.succAbove_of_le_castSucc x.1 _ (by simp [Fin.le_def]; omega),
      Fin.succAbove_of_le_castSucc y.1 _ (by simp [Fin.le_def]; omega)] at h1
    have h2 : x.2 = y.2 := by
      refine Fin.ext ?_; have := congrArg Fin.val h1; simp at this; omega
    exact Sigma.ext h0 (heq_of_eq h2)
  · rw [Finset.mem_coe, Finset.mem_filter, mem_unshuffle3Finset_iff, isUnshuffle3_def] at hσ
    let i := fc (σ 0); let j := fc (σ 1)
    have hij : i < j := by
      dsimp only [i, j]; rw [Fin.lt_def, finCongr_apply, finCongr_apply, ← Fin.lt_def]; exact hσ.2
    have hij' : (i : ℕ) < (j : ℕ) := hij
    let j' : Fin (p' + 1) := ⟨j.val - 1, by omega⟩
    let τ : Equiv.Perm (Fin (p' + 2)) :=
      (Fin.cycleRange i)⁻¹ * embedPerm emb (Fin.cycleRange j')⁻¹
    refine ⟨⟨i, j⟩, Finset.mem_coe.mpr (Finset.mem_sigma.mpr ⟨Finset.mem_univ _,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩⟩), ?_⟩
    have h0 : τ 0 = i := by
      simp [τ, embedPerm_apply_not_mem emb _ hnot]
    have h1 : τ 1 = j := by
      simp only [τ, Equiv.Perm.coe_mul, Function.comp_apply, h1eq, embedPerm_apply_image,
        cycleRange_inv_zero]
      change (Fin.cycleRange i)⁻¹ j'.succ = j
      rw [cycleRange_inv_succ,
        Fin.succAbove_of_le_castSucc i j' (by simp [Fin.le_def, j']; omega)]
      exact Fin.ext (by simp [j']; omega)
    have hfc_mono : StrictMono (fun k : Fin p' ↦ fc (σ (Fin.natAdd 2 k))) := by
      intro a b hab
      change (fc (σ (Fin.natAdd 2 a)) : ℕ) < (fc (σ (Fin.natAdd 2 b)) : ℕ)
      exact hσ.1.2.2 hab
    have htail : (fun k : Fin p' ↦ τ (emb k.succ)) =
        (fun k : Fin p' ↦ fc (σ (Fin.natAdd 2 k))) := by
      refine (StrictMono.range_inj_of_wellFoundedLT (fun a b hab ↦ ?_) hfc_mono).mp ?_
      · have hk (u : Fin p') : τ (emb u.succ) =
            j.succAbove ((⟨i.val, by omega⟩ : Fin (p' + 1)).succAbove u) := by
          simp only [τ, Equiv.Perm.coe_mul, Function.comp_apply, embedPerm_apply_image,
            cycleRange_inv_succ]
          change (Fin.cycleRange i)⁻¹ (j'.succAbove u).succ = _
          rw [cycleRange_inv_succ]; refine Fin.ext ?_
          simp only [Fin.succAbove, Fin.lt_def]
          split_ifs <;> simp only [Fin.val_castSucc, Fin.val_succ, j'] at * <;> omega
        rw [hk a, hk b]; exact j.strictMono_succAbove
          ((⟨i.val, by omega⟩ : Fin (p' + 1)).strictMono_succAbove hab)
      · ext w; simp only [Set.mem_range]
        refine ⟨fun ⟨k, hk⟩ ↦ ?_, fun ⟨k, hk⟩ ↦ ?_⟩
        · obtain ⟨x, hx⟩ := σ.surjective (fc.symm w)
          obtain ⟨m, hm⟩ := x
          cases m with
          | zero =>
            exfalso
            have hx0 : (⟨0, hm⟩ : Fin (1 + 1 + p')) = 0 := Fin.ext rfl
            rw [hx0] at hx
            have hw : w = i := by
              have := congrArg fc hx; simpa [i] using this.symm
            have h' : τ (emb k.succ) = τ 0 := hk.trans (hw.trans h0.symm)
            have hv := congrArg Fin.val (τ.injective h')
            change k.val + 1 + 1 = 0 at hv
            omega
          | succ m =>
            cases m with
            | zero =>
              exfalso
              have hx1 : (⟨1, hm⟩ : Fin (1 + 1 + p')) = 1 :=
                Fin.ext (by change 1 = 1 % (2 + p'); rw [Nat.mod_eq_of_lt (by omega)])
              rw [hx1] at hx
              have hw : w = j := by
                have := congrArg fc hx; simpa [j] using this.symm
              have h' : τ (emb k.succ) = τ 1 := hk.trans (hw.trans h1.symm)
              have hv := congrArg Fin.val (τ.injective h')
              change k.val + 1 + 1 = 1 % (p' + 2) at hv
              rw [Nat.mod_eq_of_lt (by omega)] at hv
              omega
            | succ k' =>
              refine ⟨⟨k', by omega⟩, ?_⟩
              have hxk : (⟨k' + 2, hm⟩ : Fin (1 + 1 + p')) = Fin.natAdd 2 ⟨k', by omega⟩ :=
                Fin.ext (by simp; omega)
              rw [hxk] at hx
              have := congrArg fc hx; simpa using this
        · obtain ⟨x, hx⟩ := τ.surjective w
          obtain ⟨m, hm⟩ := x
          cases m with
          | zero =>
            exfalso
            have hx0 : (⟨0, hm⟩ : Fin (p' + 2)) = 0 := Fin.ext rfl
            rw [hx0] at hx
            have hw : w = i := hx.symm.trans h0
            have h' : σ (Fin.natAdd 2 k) = σ 0 := fc.injective (hk.trans hw)
            have hv := congrArg Fin.val (σ.injective h'); simp at hv
          | succ m =>
            cases m with
            | zero =>
              exfalso
              have hx1 : (⟨1, hm⟩ : Fin (p' + 2)) = 1 :=
                Fin.ext (by change 1 = 1 % (p' + 2); rw [Nat.mod_eq_of_lt (by omega)])
              rw [hx1] at hx
              have hw : w = j := hx.symm.trans h1
              have h' : σ (Fin.natAdd 2 k) = σ 1 := fc.injective (hk.trans hw)
              have hv := congrArg Fin.val (σ.injective h')
              change 2 + k.val = 1 % (2 + p') at hv
              rw [Nat.mod_eq_of_lt (by omega)] at hv
              omega
            | succ k' =>
              refine ⟨⟨k', by omega⟩, ?_⟩
              have hxk : (⟨k' + 2, hm⟩ : Fin (p' + 2)) = emb (⟨k', by omega⟩ : Fin p').succ :=
                Fin.ext (by simp [emb])
              rw [hxk] at hx
              exact hx
    refine Equiv.ext fun x ↦ ?_
    obtain ⟨m, hm⟩ := x
    cases m with
    | zero =>
      have hx0 : (⟨0, hm⟩ : Fin (1 + 1 + p')) = 0 := Fin.ext rfl
      rw [hx0]; apply fc.injective
      simp only [Equiv.permCongr_apply, fc.apply_symm_apply, Equiv.symm_symm, hfc_zero]
      exact h0
    | succ m =>
      cases m with
      | zero =>
        have hx1 : (⟨1, hm⟩ : Fin (1 + 1 + p')) = 1 :=
          Fin.ext (by change 1 = 1 % (2 + p'); rw [Nat.mod_eq_of_lt (by omega)])
        rw [hx1]; apply fc.injective
        simp only [Equiv.permCongr_apply, fc.apply_symm_apply, Equiv.symm_symm, hfc_one]
        exact h1
      | succ k' =>
        have hxk : (⟨k' + 2, hm⟩ : Fin (1 + 1 + p')) = Fin.natAdd 2 ⟨k', by omega⟩ :=
          Fin.ext (by simp; omega)
        rw [hxk]; apply fc.injective
        simp only [Equiv.permCongr_apply, fc.apply_symm_apply, Equiv.symm_symm, hfc_natAdd]
        exact congrFun htail ⟨k', by omega⟩
  · rw [Finset.mem_sigma, Finset.mem_filter] at hx
    have hij := hx.2.2
    have hij' : (x.1 : ℕ) < (x.2 : ℕ) := hij
    let j' : Fin (p' + 1) := ⟨x.2.val - 1, by omega⟩
    let τ : Equiv.Perm (Fin (p' + 2)) :=
      (Fin.cycleRange x.1)⁻¹ * embedPerm emb (Fin.cycleRange j')⁻¹
    have h0 : τ 0 = x.1 := by
      simp only [τ, Equiv.Perm.coe_mul, Function.comp_apply,
        embedPerm_apply_not_mem emb _ hnot, cycleRange_inv_zero]
    have h1 : τ 1 = x.2 := by
      simp only [τ, Equiv.Perm.coe_mul, Function.comp_apply, h1eq, embedPerm_apply_image,
        cycleRange_inv_zero]
      change (Fin.cycleRange x.1)⁻¹ j'.succ = x.2
      rw [cycleRange_inv_succ,
        Fin.succAbove_of_le_castSucc x.1 j' (by simp [Fin.le_def, j']; omega)]
      exact Fin.ext (by simp [j']; omega)
    have hk (k : Fin p') : τ (emb k.succ) =
        x.2.succAbove ((⟨x.1.val, by omega⟩ : Fin (p' + 1)).succAbove k) := by
      simp only [τ, Equiv.Perm.coe_mul, Function.comp_apply, embedPerm_apply_image,
        cycleRange_inv_succ]
      change (Fin.cycleRange x.1)⁻¹ (j'.succAbove k).succ = _
      rw [cycleRange_inv_succ]; refine Fin.ext ?_
      simp only [Fin.succAbove, Fin.lt_def]
      split_ifs <;> simp only [Fin.val_castSucc, Fin.val_succ, j'] at * <;> omega
    have hfc0 : fc ((Equiv.permCongr fc.symm τ) 0) = x.1 := by
      simp only [Equiv.permCongr_apply, fc.apply_symm_apply, Equiv.symm_symm, hfc_zero, h0]
    have hfc1 : fc ((Equiv.permCongr fc.symm τ) 1) = x.2 := by
      simp only [Equiv.permCongr_apply, fc.apply_symm_apply, Equiv.symm_symm, hfc_one, h1]
    have hfck (k : Fin p') : fc ((Equiv.permCongr fc.symm τ) (Fin.natAdd 2 k)) =
        x.2.succAbove ((⟨x.1.val, by omega⟩ : Fin (p' + 1)).succAbove k) := by
      simp only [Equiv.permCongr_apply, fc.apply_symm_apply, Equiv.symm_symm, hfc_natAdd, hk]
    have hsign :
        (Equiv.Perm.sign (Equiv.permCongr fc.symm τ) : ℤ) =
        (-1 : ℤ) ^ ((x.1 : ℕ) + (x.2 : ℕ) + 1) := by
      rw [Equiv.Perm.sign_permCongr]
      simp only [τ, Equiv.Perm.sign_mul, Equiv.Perm.sign_inv, sign_embedPerm, Units.val_mul,
        sign_cycleRange_fin, j']
      rw [← pow_add]
      exact negOnePow_mod_two_eq (by omega)
    have hfun :
        (fun k : Fin p' ↦ fc ((Equiv.permCongr fc.symm τ) (Fin.natAdd 2 k))) =
          fun k : Fin p' ↦ x.2.succAbove
            ((⟨(x.1 : ℕ), Nat.lt_of_lt_of_le hij (Nat.le_of_lt_succ x.2.isLt)⟩ :
              Fin (p' + 1)).succAbove k) :=
      funext hfck
    dsimp only [τ, j'] at hfc0 hfc1 hfun hsign
    simp only [hij, ↓reduceDIte]
    rw [hfc0, hfc1, hfun, hsign]

private lemma apply_cons_sub {p : ℕ} (P : PreLieCochain R g g (p + 1)) (x y : g)
    (ys : Fin p → g) (z : g) :
    P.apply (Fin.cons (x - y) ys) z = P.apply (Fin.cons x ys) z - P.apply (Fin.cons y ys) z := by
  rw [sub_eq_add_neg, P.apply_cons_add, ← neg_one_smul R y, P.apply_cons_smul,
    neg_one_smul, sub_eq_add_neg]

/-- **Chevalley--Eilenberg coboundary formula** for the degree-`1` bracket `[ofBilin mul, P]`:
evaluates `((-1)^p • mnBracket (PreLieCochain.ofBilin mul) P)` at `(xs : Fin (p + 1) → g)` and
`z : g`. -/
theorem mnBracket_ofBilin_apply (mul : g →ₗ[R] g →ₗ[R] g) {p : ℕ}
    (P : PreLieCochain R g g p) (xs : Fin (p + 1) → g) (z : g) :
    (((-1 : ℤ) ^ p • mnBracket (PreLieCochain.ofBilin mul) P).domCongr
        (Nat.add_comm 1 p)).apply xs z =
      (∑ i : Fin (p + 1), (-1 : ℤ) ^ (i : ℕ) • mul (xs i) (P.apply (Fin.removeNth i xs) z)) +
      (∑ i : Fin (p + 1), (-1 : ℤ) ^ (i : ℕ) • mul (P.apply (Fin.removeNth i xs) (xs i)) z) -
      (∑ i : Fin (p + 1), (-1 : ℤ) ^ (i : ℕ) • P.apply (Fin.removeNth i xs) (mul (xs i) z)) +
      (match p, P, xs with
       | 0, _, _ => 0
       | p' + 1, P, xs =>
         ∑ i : Fin (p' + 2), ∑ j : Fin (p' + 2),
           if hij : i < j then
             (-1 : ℤ) ^ ((i : ℕ) + (j : ℕ)) •
               P.apply (Fin.cons (mul (xs i) (xs j) - mul (xs j) (xs i))
                 (Fin.removeNth
                   ⟨(i : ℕ), Nat.lt_of_lt_of_le hij (Nat.le_of_lt_succ j.isLt)⟩
                   (Fin.removeNth j xs))) z
           else 0) := by
  let π := PreLieCochain.ofBilin mul
  let ys := xs ∘ finCongr (Nat.add_comm 1 p)
  have hrem (i : Fin (p + 1)) : Fin.removeNth i xs = fun k ↦ xs (i.succAbove k) := rfl
  have h1 : (((-1 : ℤ) ^ p • mnBracket π P).domCongr (Nat.add_comm 1 p)).apply xs z =
      (-1 : ℤ) ^ p • (mnCircle1 π P).apply ys z +
      (mnCircle2 π P).apply ys z -
      (mnCircle1 P π).apply xs z -
      (-1 : ℤ) ^ p • (mnCircle2 P π).apply xs z := by
    simp only [PreLieCochain.domCongr_apply, PreLieCochain.zsmul_apply, mnBracket_apply,
      mnCircle_apply, smul_add, smul_sub, smul_smul, one_mul, mul_one]
    have hp2 : (-1 : ℤ) ^ p * (-1 : ℤ) ^ p = 1 := by
      rw [← pow_add, ← two_mul]; exact negOnePow_even_mul_two p
    rw [hp2, mul_one, one_smul, one_smul]
    have hys : ys ∘ finCongr (Nat.add_comm p 1) = xs := by ext k; simp [ys]
    rw [hys]
    dsimp only [ys]
    abel
  rw [h1]
  have ht2 : (mnCircle2 π P).apply ys z =
      ∑ i : Fin (p + 1), (-1 : ℤ) ^ (i : ℕ) • mul (xs i) (P.apply (Fin.removeNth i xs) z) := by
    rw [mnCircle2_apply]
    have h0 : Fin.castAdd p (0 : Fin 1) = (0 : Fin (1 + p)) := Fin.ext rfl
    simpa [π, ys, hrem, Units.smul_def, h0] using
      sum_unshuffle2_one_left p (fun i f ↦ mul (xs i) (P.apply (fun k ↦ xs (f k)) z))
  have ht4 : (-1 : ℤ) ^ p • (mnCircle2 P π).apply xs z =
      ∑ i : Fin (p + 1), (-1 : ℤ) ^ (i : ℕ) • P.apply (Fin.removeNth i xs) (mul (xs i) z) := by
    have hlhs :
        (∑ σ ∈ unshuffle2Finset p 1, (-1 : ℤ) ^ p • Equiv.Perm.sign σ •
          P.apply (fun i ↦ xs (σ (Fin.castAdd 1 i)))
            (π.apply (fun j ↦ xs (σ (Fin.natAdd p j))) z)) =
        (-1 : ℤ) ^ p • ∑ σ ∈ unshuffle2Finset p 1, (Equiv.Perm.sign σ : ℤ) •
          P.apply (fun k ↦ xs (σ (Fin.castAdd 1 k))) (mul (xs (σ (Fin.natAdd p 0))) z) := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      simp only [π, PreLieCochain.ofBilin_apply, Units.smul_def]
    rw [mnCircle2_apply, Finset.smul_sum, hlhs]
    have hsum := sum_unshuffle2_one_right p
      (fun f i ↦ P.apply (fun k ↦ xs (f k)) (mul (xs i) z))
    rw [hsum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [smul_smul, hrem]
    have hp2 : (-1 : ℤ) ^ p * ((-1 : ℤ) ^ (i : ℕ) * (-1 : ℤ) ^ p) = (-1 : ℤ) ^ (i : ℕ) := by
      calc
        (-1 : ℤ) ^ p * ((-1 : ℤ) ^ (i : ℕ) * (-1 : ℤ) ^ p) =
            (-1 : ℤ) ^ (i : ℕ) * ((-1 : ℤ) ^ p * (-1 : ℤ) ^ p) := by ring
        _ = (-1 : ℤ) ^ (i : ℕ) * 1 := by
            rw [← pow_add, ← two_mul, negOnePow_even_mul_two]
        _ = (-1 : ℤ) ^ (i : ℕ) := mul_one _
    rw [hp2]
  have ht1 : (-1 : ℤ) ^ p • (mnCircle1 π P).apply ys z =
      ∑ i : Fin (p + 1), (-1 : ℤ) ^ (i : ℕ) • mul (P.apply (Fin.removeNth i xs) (xs i)) z := by
    rw [mnCircle1_succ_apply, Finset.smul_sum]
    have hsum := sum_unshuffle2_one_right p
      (fun f i ↦ mul (P.apply (fun k ↦ xs (f k)) (xs i)) z)
    simp only [hrem]
    have hunsh : unshuffle3Finset p 1 0 = unshuffle2Finset p 1 := by
      ext σ
      simp only [mem_unshuffle3Finset_iff, isUnshuffle3_def, mem_unshuffle2Finset_iff,
        isUnshuffle2_def]
      exact ⟨fun ⟨h₁, h₂, _⟩ ↦ ⟨h₁, h₂⟩, fun ⟨h₁, h₂⟩ ↦ ⟨h₁, h₂, fun i ↦ Fin.elim0 i⟩⟩
    rw [hunsh]
    have hrew :
        (∑ σ ∈ unshuffle2Finset p 1,
          (-1 : ℤ) ^ p • ((Equiv.Perm.sign σ : ℤ) •
            π.apply (Fin.cons (P.apply (fun i ↦ (ys ∘ finCongr (by omega))
                (σ (Fin.castAdd 0 (Fin.castAdd 1 i))))
              ((ys ∘ finCongr (by omega)) (σ (Fin.castAdd 0 (Fin.natAdd p 0)))))
              (fun k ↦ (ys ∘ finCongr (by omega)) (σ (Fin.natAdd (p + 1) k)))) z)) =
        (-1 : ℤ) ^ p •
          ∑ σ ∈ unshuffle2Finset p 1, (Equiv.Perm.sign σ : ℤ) •
            mul (P.apply (fun k ↦ xs (σ (Fin.castAdd 1 k))) (xs (σ (Fin.natAdd p 0)))) z := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      simp only [π, PreLieCochain.ofBilin_apply, Fin.cons_zero]
      congr 2
    have hrew0 :
        (∑ σ ∈ unshuffle2Finset p 1,
          (-1 : ℤ) ^ p • (Equiv.Perm.sign σ •
            π.apply (Fin.cons (P.apply (fun i ↦ (ys ∘ finCongr (by omega))
                (σ (Fin.castAdd 0 (Fin.castAdd 1 i))))
              ((ys ∘ finCongr (by omega)) (σ (Fin.castAdd 0 (Fin.natAdd p 0)))))
              (fun k ↦ (ys ∘ finCongr (by omega)) (σ (Fin.natAdd (p + 1) k)))) z)) =
        (-1 : ℤ) ^ p •
          ∑ σ ∈ unshuffle2Finset p 1, (Equiv.Perm.sign σ : ℤ) •
            mul (P.apply (fun k ↦ xs (σ (Fin.castAdd 1 k))) (xs (σ (Fin.natAdd p 0)))) z := by
      simpa only [Units.smul_def] using hrew
    rw [hrew0, hsum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [smul_smul]
    have hp2 : (-1 : ℤ) ^ p * ((-1 : ℤ) ^ (i : ℕ) * (-1 : ℤ) ^ p) = (-1 : ℤ) ^ (i : ℕ) := by
      calc
        (-1 : ℤ) ^ p * ((-1 : ℤ) ^ (i : ℕ) * (-1 : ℤ) ^ p) =
            (-1 : ℤ) ^ (i : ℕ) * ((-1 : ℤ) ^ p * (-1 : ℤ) ^ p) := by ring
        _ = (-1 : ℤ) ^ (i : ℕ) * 1 := by
            rw [← pow_add, ← two_mul, negOnePow_even_mul_two]
        _ = (-1 : ℤ) ^ (i : ℕ) := mul_one _
    rw [hp2]
  have ht3 : -(mnCircle1 P π).apply xs z =
      (match p, P, xs with
       | 0, _, _ => 0
       | p' + 1, P, xs =>
         ∑ i : Fin (p' + 2), ∑ j : Fin (p' + 2),
           if hij : i < j then
             (-1 : ℤ) ^ ((i : ℕ) + (j : ℕ)) •
               P.apply (Fin.cons (mul (xs i) (xs j) - mul (xs j) (xs i))
                 (Fin.removeNth
                   ⟨(i : ℕ), Nat.lt_of_lt_of_le hij (Nat.le_of_lt_succ j.isLt)⟩
                   (Fin.removeNth j xs))) z
           else 0) := by
    cases p with
    | zero =>
      simp only [mnCircle1_zero_left, PreLieCochain.zero_apply, neg_zero]
    | succ p' =>
      rw [mnCircle1_succ_apply]
      have hsum := sum_unshuffle3_one_one_p p'
        (fun a b f ↦ P.apply (Fin.cons (mul (xs a) (xs b)) (fun k ↦ xs (f k))) z)
      have hc0 : Fin.castAdd p' (Fin.castAdd 1 (0 : Fin 1)) = (0 : Fin (1 + 1 + p')) :=
        Fin.ext rfl
      have hc1 : Fin.castAdd p' (Fin.natAdd 1 (0 : Fin 1)) = (1 : Fin (1 + 1 + p')) :=
        Fin.ext (by change 1 = 1 % (1 + 1 + p'); rw [Nat.mod_eq_of_lt (by omega)])
      have hrew :
          (∑ σ ∈ unshuffle3Finset 1 1 p', (Equiv.Perm.sign σ : ℤ) •
            P.apply (Fin.cons (π.apply (fun i ↦ (xs ∘ finCongr (by omega))
                (σ (Fin.castAdd p' (Fin.castAdd 1 i))))
              ((xs ∘ finCongr (by omega)) (σ (Fin.castAdd p' (Fin.natAdd 1 0)))))
              (fun k ↦ (xs ∘ finCongr (by omega)) (σ (Fin.natAdd (1 + 1) k)))) z) =
          ∑ σ ∈ unshuffle3Finset 1 1 p', (Equiv.Perm.sign σ : ℤ) •
            P.apply (Fin.cons
              (mul (xs (finCongr (by omega : 1 + 1 + p' = p' + 2) (σ 0)))
                (xs (finCongr (by omega : 1 + 1 + p' = p' + 2) (σ 1))))
              (fun k : Fin p' ↦ xs (finCongr (by omega : 1 + 1 + p' = p' + 2)
                (σ (Fin.natAdd 2 k))))) z := by
        refine Finset.sum_congr rfl fun σ _ ↦ ?_
        simp only [π, PreLieCochain.ofBilin_apply, hc0, hc1]
        rfl
      have hrew0 :
          (∑ σ ∈ unshuffle3Finset 1 1 p', Equiv.Perm.sign σ •
            P.apply (Fin.cons (π.apply (fun i ↦ (xs ∘ finCongr (by omega))
                (σ (Fin.castAdd p' (Fin.castAdd 1 i))))
              ((xs ∘ finCongr (by omega)) (σ (Fin.castAdd p' (Fin.natAdd 1 0)))))
              (fun k ↦ (xs ∘ finCongr (by omega)) (σ (Fin.natAdd (1 + 1) k)))) z) =
          ∑ σ ∈ unshuffle3Finset 1 1 p', (Equiv.Perm.sign σ : ℤ) •
            P.apply (Fin.cons
              (mul (xs (finCongr (by omega : 1 + 1 + p' = p' + 2) (σ 0)))
                (xs (finCongr (by omega : 1 + 1 + p' = p' + 2) (σ 1))))
              (fun k : Fin p' ↦ xs (finCongr (by omega : 1 + 1 + p' = p' + 2)
                (σ (Fin.natAdd 2 k))))) z := by
        simpa only [Units.smul_def] using hrew
      rw [hrew0, hsum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hij : i < j
      · simp only [hij, ↓reduceDIte, ← neg_zsmul, pow_succ, mul_neg_one, neg_neg,
          ← apply_cons_sub]
        rfl
      · simp only [hij, ↓reduceDIte, neg_zero]
  rw [ht1, ht2, sub_eq_add_neg _ ((mnCircle1 P π).apply xs z), ht3, ht4]
  abel

/-- Explicit pointwise formula for `mnBracket (ofBilin mul₁) (ofBilin mul₂)` at `(xs : Fin 2 → g)`
and `z : g`. -/
theorem mnBracket_ofBilin_ofBilin_apply (mul₁ mul₂ : g →ₗ[R] g →ₗ[R] g)
    (xs : Fin 2 → g) (z : g) :
    (mnBracket (PreLieCochain.ofBilin mul₁) (PreLieCochain.ofBilin mul₂)).apply xs z =
      mul₁ (mul₂ (xs 0) (xs 1)) z + mul₂ (mul₁ (xs 0) (xs 1)) z -
        mul₁ (xs 0) (mul₂ (xs 1) z) - mul₂ (xs 0) (mul₁ (xs 1) z) -
        mul₁ (mul₂ (xs 1) (xs 0)) z - mul₂ (mul₁ (xs 1) (xs 0)) z +
        mul₁ (xs 1) (mul₂ (xs 0) z) + mul₂ (xs 1) (mul₁ (xs 0) z) := by
  have h1 := mnBracket_ofBilin_apply mul₁ (PreLieCochain.ofBilin mul₂) xs z
  have hxs : xs ∘ finCongr (Nat.add_comm 1 1) = xs := by ext i; rfl
  have hsum2 (f : Fin (1 + 1) → g) : (∑ i : Fin (1 + 1), f i) = f 0 + f 1 :=
    Fin.sum_univ_two f
  have hs0 : (0 : Fin 2).succAbove 0 = 1 := rfl
  have hs1 : (1 : Fin 2).succAbove 0 = 0 := rfl
  have h00 : ¬((0 : Fin 2) < 0) := by decide
  have h01 : (0 : Fin 2) < 1 := by decide
  have h10 : ¬((1 : Fin 2) < 0) := by decide
  have h11 : ¬((1 : Fin 2) < 1) := by decide
  rw [PreLieCochain.domCongr_apply, hxs, PreLieCochain.zsmul_apply, pow_one,
    neg_one_zsmul] at h1
  simp only [hsum2, Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one,
    neg_one_zsmul, PreLieCochain.ofBilin_apply, Fin.removeNth, hs0, hs1, h00, h01, h10, h11,
    ↓reduceDIte, zero_add, add_zero, Fin.cons_zero, map_sub, LinearMap.sub_apply] at h1
  have hneg := congrArg Neg.neg h1
  rw [neg_neg] at hneg
  rw [hneg]; abel

end ChevalleyEilenberg

end PreLie
