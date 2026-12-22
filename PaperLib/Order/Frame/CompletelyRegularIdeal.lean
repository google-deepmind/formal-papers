module

public import PaperLib.Order.Frame.CompactRegular
public import Mathlib.CategoryTheory.Adjunction.Reflective

/-!
# Completely Regular Ideals and Coreflectivity of Compact Regular Frames

Defines the completely below relation `Order.CompletelyBelow`, proves Urysohn's lemma in compact
regular frames (`Order.RatherBelow.completelyBelow`), constructs the compact regular frame of
completely regular ideals `Order.CompletelyRegularIdeal L`, proves its universal property
(`Order.CompletelyRegularIdeal.liftCompactRegular`,
`Order.CompletelyRegularIdeal.liftCompactRegular_unique`), and establishes Banaschewski--Mulvey
coreflectivity of compact regular frames inside `Frm` (`Locale.instCoreflectiveKRFrm`).

## Main declarations

- `Order.CompletelyBelow`, `Order.RatherBelow.completelyBelow`: rational Urysohn interpolation
  relation and Urysohn's lemma for compact regular frames.
- `Order.CompletelyRegularIdeal`, `Order.CompletelyRegularIdeal.instOrderFrame`,
  `Order.CompletelyRegularIdeal.instIsCompactFrame`,
  `Order.CompletelyRegularIdeal.instIsRegularFrame`: completely regular ideal completion and
  its compact regular frame structure.
- `Order.CompletelyRegularIdeal.counitHom`, `Order.CompletelyRegularIdeal.liftCompactRegular`,
  `Order.CompletelyRegularIdeal.counitHom_comp_liftCompactRegular`,
  `Order.CompletelyRegularIdeal.liftCompactRegular_unique`: counit and universal property of the
  completely regular ideal frame.
- `Locale.krFrmCoreflector`, `Locale.krFrmCoreflectionAdj`, `Locale.instCoreflectiveKRFrm`:
  Banaschewski--Mulvey coreflectivity `KRFrmCat ⥤ Frm`.

## References

* Nick Bezhanishvili, Jim de Groot, Yde Venema, *Coalgebraic Geometric Logic: Basic Theory*,
  arXiv:1903.08837 (2019) (source licensed under CC BY 4.0).
-/

@[expose] public section

universe u

/-! ### Completely below relation and Urysohn rational scales -/

namespace Order

section CompletelyBelow

variable {L : Type*} [HeytingAlgebra L]

/-- In a Heyting algebra (and in particular a frame), `a` is *completely below* `b`
(`CompletelyBelow a b`) if there exists a rational interpolating family `f : ℚ → L` on `[0, 1]`
with `f 0 = a`, `f 1 = b`, and `RatherBelow (f p) (f q)` whenever `0 ≤ p < q ≤ 1`. -/
def CompletelyBelow (a b : L) : Prop :=
  ∃ f : ℚ → L, f 0 = a ∧ f 1 = b ∧
    ∀ ⦃p q : ℚ⦄, 0 ≤ p → p < q → q ≤ 1 → RatherBelow (f p) (f q)

/-- Unfolding equation for `Order.CompletelyBelow`. -/
theorem completelyBelow_def (a b : L) :
    CompletelyBelow a b = (∃ f : ℚ → L, f 0 = a ∧ f 1 = b ∧
      ∀ ⦃p q : ℚ⦄, 0 ≤ p → p < q → q ≤ 1 → RatherBelow (f p) (f q)) := rfl

/-- If `a` is completely below `b`, then `a` is rather below `b`. -/
theorem CompletelyBelow.ratherBelow {a b : L} (h : CompletelyBelow a b) : RatherBelow a b := by
  obtain ⟨f, h0, h1, hf⟩ := h
  simpa [h0, h1] using hf (p := 0) (q := 1) le_rfl zero_lt_one le_rfl

/-- If `a` is completely below `b`, then `a ≤ b`. -/
theorem CompletelyBelow.le {a b : L} (h : CompletelyBelow a b) : a ≤ b :=
  h.ratherBelow.le

/-- `⊥` is completely below every element `a : L`. -/
@[simp] theorem bot_completelyBelow (a : L) : CompletelyBelow (⊥ : L) a := by
  classical
  refine ⟨fun q ↦ if q < 1 then ⊥ else a, by simp, by simp, fun p q _ hpq hq ↦ ?_⟩
  have hp1 : p < 1 := lt_of_lt_of_le hpq hq
  simp [hp1]

/-- Every element `a : L` is completely below `⊤`. -/
@[simp] theorem completelyBelow_top (a : L) : CompletelyBelow a (⊤ : L) := by
  classical
  refine ⟨fun q ↦ if 0 < q then ⊤ else a, by simp, by simp, fun p q hp hpq _ ↦ ?_⟩
  have hq0 : 0 < q := lt_of_le_of_lt hp hpq
  simp [hq0]

/-- `Order.CompletelyBelow` is antitone in the left argument and monotone in the right argument. -/
theorem CompletelyBelow.mono {a' a b b' : L} (ha : a' ≤ a) (hab : CompletelyBelow a b)
    (hb : b ≤ b') : CompletelyBelow a' b' := by
  classical
  obtain ⟨f, h0, h1, hf⟩ := hab
  refine ⟨fun q ↦ if q = 0 then a' else if q = 1 then b' else f q, by simp, by simp, ?_⟩
  intro p q hp hpq hq
  have hp_le : (if p = 0 then a' else if p = 1 then b' else f p) ≤ f p := by
    split_ifs with h1p h2p
    · exact h1p ▸ h0 ▸ ha
    · exact False.elim (lt_irrefl 1 (h2p ▸ lt_of_lt_of_le hpq hq))
    · exact le_rfl
  have hq_le : f q ≤ (if q = 0 then a' else if q = 1 then b' else f q) := by
    split_ifs with h1q h2q
    · exact False.elim (lt_irrefl 0 (lt_of_le_of_lt hp (h1q ▸ hpq)))
    · exact h2q ▸ h1 ▸ hb
    · exact le_rfl
  exact (hf hp hpq hq).mono hp_le hq_le

/-- Binary joins on the left preserve `Order.CompletelyBelow`. -/
theorem CompletelyBelow.sup_left {a₁ a₂ b : L} (h₁ : CompletelyBelow a₁ b)
    (h₂ : CompletelyBelow a₂ b) : CompletelyBelow (a₁ ⊔ a₂) b := by
  obtain ⟨f₁, h10, h11, hf₁⟩ := h₁
  obtain ⟨f₂, h20, h21, hf₂⟩ := h₂
  refine ⟨fun q ↦ f₁ q ⊔ f₂ q, by simp [h10, h20], by simp [h11, h21], fun p q hp hpq hq ↦ ?_⟩
  exact ((hf₁ hp hpq hq).mono le_rfl le_sup_left).sup_left
    ((hf₂ hp hpq hq).mono le_rfl le_sup_right)

/-- Binary meets on the right preserve `Order.CompletelyBelow`. -/
theorem CompletelyBelow.inf_right {a b₁ b₂ : L} (h₁ : CompletelyBelow a b₁)
    (h₂ : CompletelyBelow a b₂) : CompletelyBelow a (b₁ ⊓ b₂) := by
  obtain ⟨f₁, h10, h11, hf₁⟩ := h₁
  obtain ⟨f₂, h20, h21, hf₂⟩ := h₂
  refine ⟨fun q ↦ f₁ q ⊓ f₂ q, by simp [h10, h20], by simp [h11, h21], fun p q hp hpq hq ↦ ?_⟩
  exact ((hf₁ hp hpq hq).mono inf_le_left le_rfl).inf_right
    ((hf₂ hp hpq hq).mono inf_le_right le_rfl)

/-- Binary joins preserve `Order.CompletelyBelow`. -/
theorem CompletelyBelow.sup {a₁ b₁ a₂ b₂ : L} (h₁ : CompletelyBelow a₁ b₁)
    (h₂ : CompletelyBelow a₂ b₂) : CompletelyBelow (a₁ ⊔ a₂) (b₁ ⊔ b₂) :=
  (h₁.mono le_rfl le_sup_left).sup_left (h₂.mono le_rfl le_sup_right)

/-- Binary meets preserve `Order.CompletelyBelow`. -/
theorem CompletelyBelow.inf {a₁ b₁ a₂ b₂ : L} (h₁ : CompletelyBelow a₁ b₁)
    (h₂ : CompletelyBelow a₂ b₂) : CompletelyBelow (a₁ ⊓ a₂) (b₁ ⊓ b₂) :=
  (h₁.mono inf_le_left le_rfl).inf_right (h₂.mono inf_le_right le_rfl)

/-- Interpolation property for `Order.CompletelyBelow`. -/
theorem CompletelyBelow.exists_between {a b : L} (h : CompletelyBelow a b) :
    ∃ c : L, CompletelyBelow a c ∧ CompletelyBelow c b := by
  obtain ⟨f, h0, h1, hf⟩ := h
  refine ⟨f (1 / 2), ⟨fun q ↦ f (q / 2), by simp [h0], by simp, fun p q hp hpq hq ↦ ?_⟩,
    ⟨fun q ↦ f ((1 + q) / 2), by simp, by norm_num; exact h1, fun p q hp hpq hq ↦ ?_⟩⟩
  · exact hf (by linarith) (by linarith) (by linarith)
  · exact hf (by linarith) (by linarith) (by linarith)

/-- Pseudocomplementation reverses `Order.CompletelyBelow`. -/
theorem CompletelyBelow.compl {L' : Type*} [Order.Frame L'] {a b : L'} (h : CompletelyBelow a b) :
    CompletelyBelow bᶜ aᶜ := by
  obtain ⟨f, h0, h1, hf⟩ := h
  refine ⟨fun q ↦ (f (1 - q))ᶜ, by simp [h1], by simp [h0], fun p q hp hpq hq ↦ ?_⟩
  exact RatherBelow.compl (hf (by linarith) (by linarith) (by linarith))

end CompletelyBelow

end Order

namespace FrameHom

/-- Frame homomorphisms preserve `Order.CompletelyBelow`. -/
theorem map_completelyBelow {L M : Type*} [Order.Frame L] [Order.Frame M] (f : FrameHom L M)
    {a b : L} (h : Order.CompletelyBelow a b) : Order.CompletelyBelow (f a) (f b) := by
  obtain ⟨g, h0, h1, hg⟩ := h
  exact ⟨fun q ↦ f (g q), by simp [h0], by simp [h1],
    fun p q hp hpq hq ↦ f.map_ratherBelow (hg hp hpq hq)⟩

end FrameHom

namespace Order

section CompactRegularUrysohn

variable {L : Type*} [Order.Frame L]

/-- Interpolation property for `Order.RatherBelow` in a compact regular frame. -/
theorem RatherBelow.exists_between [IsCompactFrame L] [IsRegularFrame L] {a b : L}
    (h : RatherBelow a b) : ∃ c : L, RatherBelow a c ∧ RatherBelow c b := by
  let S : Set L := (aᶜ ⊔ ·) '' {w : L | RatherBelow w b}
  have hS_ne : S.Nonempty := ⟨aᶜ ⊔ ⊥, ⊥, bot_ratherBelow b, rfl⟩
  have hS_dir : DirectedOn (· ≤ ·) S := by
    rintro _ ⟨w₁, hw₁, rfl⟩ _ ⟨w₂, hw₂, rfl⟩
    exact ⟨aᶜ ⊔ (w₁ ⊔ w₂), ⟨w₁ ⊔ w₂, hw₁.sup_left hw₂, rfl⟩,
      sup_le_sup_left le_sup_left _, sup_le_sup_left le_sup_right _⟩
  have hS_sup : sSup S = ⊤ := by
    refine top_unique ?_
    calc (⊤ : L) = aᶜ ⊔ b := h.symm
      _ = aᶜ ⊔ sSup {w : L | RatherBelow w b} := by rw [← IsRegularFrame.eq_sSup_ratherBelow b]
      _ ≤ sSup S := sup_le (le_sup_left.trans (le_sSup ⟨⊥, bot_ratherBelow b, rfl⟩))
        (sSup_le fun w hw ↦ le_sup_right.trans (le_sSup ⟨w, hw, rfl⟩))
  obtain ⟨_, ⟨c, hc, rfl⟩, htop_le⟩ :=
    IsCompactFrame.isCompactElement_top S (sSup S) hS_ne hS_dir (isLUB_sSup S) hS_sup.symm.le
  exact ⟨c, top_unique htop_le, hc⟩

private noncomputable def midRB [IsCompactFrame L] [IsRegularFrame L] (x y : L) : L := by
  classical
  exact if h : RatherBelow x y then Classical.choose (RatherBelow.exists_between h) else x

private lemma midRB_spec [IsCompactFrame L] [IsRegularFrame L] {x y : L} (h : RatherBelow x y) :
    RatherBelow x (midRB x y) ∧ RatherBelow (midRB x y) y := by
  classical
  simpa [midRB, h] using Classical.choose_spec (RatherBelow.exists_between h)

private lemma midRB_self [IsCompactFrame L] [IsRegularFrame L] (x : L) : midRB x x = x := by
  classical
  by_cases h : RatherBelow x x
  · have hsp := midRB_spec h
    exact le_antisymm hsp.2.le hsp.1.le
  · simp [midRB, h]

private noncomputable def dyadicScale [IsCompactFrame L] [IsRegularFrame L] (a b : L) :
    ℕ → ℕ → L
  | 0, k => if k = 0 then a else b
  | n + 1, k =>
    if k % 2 = 0 then dyadicScale a b n (k / 2)
    else midRB (dyadicScale a b n (k / 2)) (dyadicScale a b n (k / 2 + 1))

private lemma dyadicScale_zero_eq [IsCompactFrame L] [IsRegularFrame L] (a b : L) (n : ℕ) :
    dyadicScale a b n 0 = a := by
  induction n with
  | zero => simp [dyadicScale]
  | succ n ih => simp [dyadicScale, ih]

private lemma dyadicScale_even [IsCompactFrame L] [IsRegularFrame L] (a b : L) (n k : ℕ) :
    dyadicScale a b (n + 1) (2 * k) = dyadicScale a b n k := by
  simp [dyadicScale]

private lemma dyadicScale_ge [IsCompactFrame L] [IsRegularFrame L] (a b : L)
    (n k : ℕ) (hk : 2 ^ n ≤ k) : dyadicScale a b n k = b := by
  induction n generalizing k with
  | zero =>
    have hk0 : k ≠ 0 := by omega
    simp [dyadicScale, hk0]
  | succ n ih =>
    have hk2 : 2 ^ n ≤ k / 2 := by rw [pow_succ'] at hk; omega
    rw [dyadicScale, ih (k / 2) hk2, ih (k / 2 + 1) (by omega), midRB_self]
    simp

private lemma dyadicScale_step [IsCompactFrame L] [IsRegularFrame L] {a b : L}
    (hab : RatherBelow a b) (n k : ℕ) (hk : k < 2 ^ n) :
    RatherBelow (dyadicScale a b n k) (dyadicScale a b n (k + 1)) := by
  induction n generalizing k with
  | zero =>
    have hk0 : k = 0 := by omega
    subst hk0; simpa [dyadicScale] using hab
  | succ n ih =>
    have hk2 : k / 2 < 2 ^ n := by rw [pow_succ'] at hk; omega
    have hmid := ih (k / 2) hk2
    by_cases heven : k % 2 = 0
    · have hodd : (k + 1) % 2 ≠ 0 := by omega
      have hdiv : (k + 1) / 2 = k / 2 := by omega
      rw [dyadicScale, dyadicScale]
      simp only [heven, hodd, ↓reduceIte, hdiv]
      exact (midRB_spec hmid).1
    · have hev : (k + 1) % 2 = 0 := by omega
      have hdiv : (k + 1) / 2 = k / 2 + 1 := by omega
      rw [dyadicScale, dyadicScale]
      simp only [heven, hev, ↓reduceIte, hdiv]
      exact (midRB_spec hmid).2

private lemma dyadicScale_mono [IsCompactFrame L] [IsRegularFrame L] {a b : L}
    (hab : RatherBelow a b) (n : ℕ) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    dyadicScale a b n k₁ ≤ dyadicScale a b n k₂ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  clear hk
  induction m with
  | zero => simp
  | succ m ih =>
    refine ih.trans ?_
    by_cases hlt : k₁ + m < 2 ^ n
    · exact (dyadicScale_step hab n (k₁ + m) hlt).le
    · rw [← Nat.add_assoc, dyadicScale_ge a b n (k₁ + m) (by omega),
        dyadicScale_ge a b n (k₁ + m + 1) (by omega)]

private lemma dyadicScale_scale [IsCompactFrame L] [IsRegularFrame L] (a b : L) (n m k : ℕ) :
    dyadicScale a b (n + m) (2 ^ m * k) = dyadicScale a b n k := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [← Nat.add_assoc, pow_succ', mul_assoc, dyadicScale_even, ih]

/-- Urysohn's lemma in compact regular frames: `RatherBelow a b` implies `CompletelyBelow a b`. -/
theorem RatherBelow.completelyBelow [IsCompactFrame L] [IsRegularFrame L] {a b : L}
    (h : RatherBelow a b) : CompletelyBelow a b := by
  let f : ℚ → L := fun q ↦
    ⨆ n : ℕ, ⨆ k : ℕ, ⨆ (_ : k ≤ 2 ^ n ∧ (k : ℚ) / 2 ^ n ≤ q), dyadicScale a b n k
  refine ⟨f, ?_, ?_, ?_⟩
  · refine le_antisymm (iSup₂_le fun n k ↦ iSup_le fun ⟨_, hkq⟩ ↦ ?_) ?_
    · have hk0 : k = 0 := by
        have hpow : (0 : ℚ) < (2 : ℚ) ^ n := by positivity
        have hkn : (k : ℚ) ≤ 0 := (div_nonpos_iff.mp hkq).elim (fun ⟨_, h2⟩ ↦ by linarith)
          (fun ⟨h1, _⟩ ↦ h1)
        exact Nat.cast_eq_zero.mp (le_antisymm hkn (Nat.cast_nonneg k))
      subst hk0; rw [dyadicScale_zero_eq]
    · calc a = dyadicScale a b 0 0 := (dyadicScale_zero_eq a b 0).symm
        _ ≤ f 0 := le_iSup (fun _ : 0 ≤ 2 ^ 0 ∧ ((0 : ℕ) : ℚ) / 2 ^ 0 ≤ 0 ↦
            dyadicScale a b 0 0) ⟨by norm_num, by norm_num⟩ |>.trans
            (le_iSup₂ (f := fun (n k : ℕ) ↦
              ⨆ (_ : k ≤ 2 ^ n ∧ (k : ℚ) / 2 ^ n ≤ 0), dyadicScale a b n k) 0 0)
  · refine le_antisymm (iSup₂_le fun n k ↦ iSup_le fun ⟨hk, _⟩ ↦ ?_) ?_
    · exact (dyadicScale_mono h n hk).trans (dyadicScale_ge a b n (2 ^ n) le_rfl).le
    · calc b = dyadicScale a b 0 1 := by simp [dyadicScale]
        _ ≤ f 1 := le_iSup (fun _ : 1 ≤ 2 ^ 0 ∧ ((1 : ℕ) : ℚ) / 2 ^ 0 ≤ 1 ↦
            dyadicScale a b 0 1) ⟨by norm_num, by norm_num⟩ |>.trans (le_iSup₂ (f := fun (n k : ℕ) ↦
            ⨆ (_ : k ≤ 2 ^ n ∧ (k : ℚ) / 2 ^ n ≤ 1), dyadicScale a b n k) 0 1)
  · intro p q hp hpq hq
    obtain ⟨n, hn⟩ := exists_nat_gt (2 / (q - p))
    have hn' : (2 : ℚ) / (q - p) < (2 : ℚ) ^ n := by
      have : (n : ℚ) < (2 : ℚ) ^ n := by exact_mod_cast Nat.lt_two_pow_self
      exact hn.trans this
    have hmul : (2 : ℚ) < (q - p) * (2 : ℚ) ^ n := by
      have hqp : 0 < q - p := sub_pos.mpr hpq
      exact (div_lt_iff₀' hqp).mp hn'
    let k : ℕ := ⌊p * (2 : ℚ) ^ n⌋₊ + 1
    have hk_p : p < (k : ℚ) / (2 : ℚ) ^ n := by
      have h2 : (0 : ℚ) < (2 : ℚ) ^ n := by positivity
      rw [lt_div_iff₀ h2]
      push_cast [k]
      exact Nat.lt_floor_add_one (p * (2 : ℚ) ^ n)
    have hk_floor : (k : ℚ) ≤ p * (2 : ℚ) ^ n + 1 := by
      have hnonneg : 0 ≤ p * (2 : ℚ) ^ n := mul_nonneg hp (by positivity)
      have hle := Nat.floor_le hnonneg
      push_cast [k]
      linarith
    have hk1_q : ((k + 1 : ℕ) : ℚ) / (2 : ℚ) ^ n < q := by
      have h2 : (0 : ℚ) < (2 : ℚ) ^ n := by positivity
      rw [div_lt_iff₀ h2]
      push_cast
      linarith
    have hk1_le : k + 1 ≤ 2 ^ n := by
      have h1 : ((k + 1 : ℕ) : ℚ) / (2 : ℚ) ^ n < 1 := hk1_q.trans_le hq
      have h2 : (0 : ℚ) < (2 : ℚ) ^ n := by positivity
      have h3 : ((k + 1 : ℕ) : ℚ) < ((2 ^ n : ℕ) : ℚ) := by
        have := (div_lt_one h2).mp h1
        simpa using this
      exact le_of_lt (Nat.cast_lt.mp h3)
    have hfp : f p ≤ dyadicScale a b n k := by
      refine iSup₂_le fun n' k' ↦ iSup_le fun ⟨hk', hk'p⟩ ↦ ?_
      let N := max n n'
      have h1 : n ≤ N := le_max_left n n'
      have h2 : n' ≤ N := le_max_right n n'
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le h1
      obtain ⟨d', hd'⟩ := Nat.exists_eq_add_of_le h2
      have hN1 : dyadicScale a b n k = dyadicScale a b N (2 ^ d * k) := by
        rw [hd, dyadicScale_scale]
      have hN2 : dyadicScale a b n' k' = dyadicScale a b N (2 ^ d' * k') := by
        rw [hd', dyadicScale_scale]
      have hk_cmp : (k' : ℚ) / (2 : ℚ) ^ n' < (k : ℚ) / (2 : ℚ) ^ n := hk'p.trans_lt hk_p
      have hk_nat : 2 ^ d' * k' ≤ 2 ^ d * k := by
        have hqpow : ((2 ^ d' * k' : ℕ) : ℚ) < ((2 ^ d * k : ℕ) : ℚ) := by
          have hposN : (0 : ℚ) < (2 : ℚ) ^ N := by positivity
          rw [← div_lt_div_iff_of_pos_right hposN]
          have eq1 : ((2 ^ d' * k' : ℕ) : ℚ) / (2 : ℚ) ^ N = (k' : ℚ) / (2 : ℚ) ^ n' := by
            rw [hd', pow_add]; push_cast; field_simp
          have eq2 : ((2 ^ d * k : ℕ) : ℚ) / (2 : ℚ) ^ N = (k : ℚ) / (2 : ℚ) ^ n := by
            rw [hd, pow_add]; push_cast; field_simp
          rwa [eq1, eq2]
        exact le_of_lt (Nat.cast_lt.mp hqpow)
      rw [hN1, hN2]
      exact dyadicScale_mono h N hk_nat
    have hfq : dyadicScale a b n (k + 1) ≤ f q :=
      le_iSup (fun _ : k + 1 ≤ 2 ^ n ∧ ((k + 1 : ℕ) : ℚ) / 2 ^ n ≤ q ↦
        dyadicScale a b n (k + 1)) ⟨hk1_le, hk1_q.le⟩ |>.trans (le_iSup₂ (f := fun (n' k' : ℕ) ↦
          ⨆ (_ : k' ≤ 2 ^ n' ∧ (k' : ℚ) / 2 ^ n' ≤ q), dyadicScale a b n' k') n (k + 1))
    exact (dyadicScale_step h n k (by omega)).mono hfp hfq

end CompactRegularUrysohn

/-! ### Completely regular ideals and coreflectivity of compact regular frames -/

/-- A *completely regular ideal* of a frame `L` is an order ideal `I` such that every element
`x ∈ I` is completely below some element `y ∈ I`. -/
structure CompletelyRegularIdeal (L : Type u) [Order.Frame L] where
  /-- Underlying subset of `L`. -/
  carrier : Set L
  /-- Nonemptiness. -/
  nonempty' : carrier.Nonempty
  /-- Downward closure. -/
  lower' : IsLowerSet carrier
  /-- Upward directedness. -/
  directed' : DirectedOn (· ≤ ·) carrier
  /-- Complete regularity condition: every element lies completely below another element in `I`. -/
  completelyBelow' : ∀ ⦃x : L⦄, x ∈ carrier → ∃ y ∈ carrier, CompletelyBelow x y

namespace CompletelyRegularIdeal

section Lattice

variable {L : Type u} [Order.Frame L]

instance instSetLike : SetLike (CompletelyRegularIdeal L) L where
  coe I := I.carrier
  coe_injective I J h := by cases I; cases J; congr

@[ext] lemma ext {I J : CompletelyRegularIdeal L} (h : ∀ a, a ∈ I ↔ a ∈ J) : I = J :=
  SetLike.ext h

lemma lower (I : CompletelyRegularIdeal L) : IsLowerSet (I : Set L) := I.lower'

lemma nonempty (I : CompletelyRegularIdeal L) : (I : Set L).Nonempty := I.nonempty'

lemma directed (I : CompletelyRegularIdeal L) : DirectedOn (· ≤ ·) (I : Set L) := I.directed'

lemma exists_completelyBelow (I : CompletelyRegularIdeal L) {x : L} (hx : x ∈ I) :
    ∃ y ∈ I, CompletelyBelow x y := I.completelyBelow' hx

@[simp] lemma bot_mem (I : CompletelyRegularIdeal L) : (⊥ : L) ∈ I :=
  I.lower bot_le I.nonempty.some_mem

lemma sup_mem {I : CompletelyRegularIdeal L} {a b : L} (ha : a ∈ I) (hb : b ∈ I) : a ⊔ b ∈ I :=
  let ⟨_, hz, ha', hb'⟩ := I.directed a ha b hb
  I.lower (sup_le ha' hb') hz

private lemma finset_sup_mem {I : CompletelyRegularIdeal L} {s : Finset L} (hs : ∀ a ∈ s, a ∈ I) :
    s.sup id ∈ I := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s _ ih =>
    rw [Finset.sup_insert, id_eq]
    exact sup_mem (hs a (Finset.mem_insert_self a s))
      (ih fun b hb ↦ hs b (Finset.mem_insert_of_mem hb))

instance instCompleteLattice : CompleteLattice (CompletelyRegularIdeal L) :=
  let sSupCRI (𝒮 : Set (CompletelyRegularIdeal L)) : CompletelyRegularIdeal L :=
    { carrier := {x : L | ∃ s : Finset L, (∀ a ∈ s, ∃ I ∈ 𝒮, a ∈ I) ∧ x ≤ s.sup id}
      nonempty' := ⟨⊥, ∅, by simp, by simp⟩
      lower' := fun _ _ hxy ⟨s, hs, hy⟩ ↦ ⟨s, hs, hxy.trans hy⟩
      directed' := by
        classical
        rintro x₁ ⟨s₁, hs₁, hx₁⟩ x₂ ⟨s₂, hs₂, hx₂⟩
        refine ⟨x₁ ⊔ x₂, ⟨s₁ ∪ s₂, fun a ha ↦ (Finset.mem_union.mp ha).elim (hs₁ a) (hs₂ a),
          by rw [Finset.sup_union]; exact sup_le_sup hx₁ hx₂⟩, le_sup_left, le_sup_right⟩
      completelyBelow' := by
        classical
        rintro x ⟨s, hs, hxs⟩
        have hstep : ∀ t : Finset L, (∀ a ∈ t, ∃ I ∈ 𝒮, a ∈ I) →
            ∃ t' : Finset L, (∀ a ∈ t', ∃ I ∈ 𝒮, a ∈ I) ∧
              CompletelyBelow (t.sup id) (t'.sup id) := by
          intro t
          induction t using Finset.induction_on with
          | empty => intro _; exact ⟨∅, by simp, by simp⟩
          | insert a t _ ih =>
            intro ht
            obtain ⟨I, hI, haI⟩ := ht a (Finset.mem_insert_self a t)
            obtain ⟨b, hbI, hab⟩ := I.exists_completelyBelow haI
            obtain ⟨t', ht', htt'⟩ := ih fun z hz ↦ ht z (Finset.mem_insert_of_mem hz)
            refine ⟨insert b t', fun z hz ↦ ?_, ?_⟩
            · rcases Finset.mem_insert.mp hz with rfl | hzt'
              · exact ⟨I, hI, hbI⟩
              · exact ht' z hzt'
            · rw [Finset.sup_insert, Finset.sup_insert, id_eq, id_eq]
              exact hab.sup htt'
        obtain ⟨s', hs', hss'⟩ := hstep s hs
        exact ⟨s'.sup id, ⟨s', hs', le_rfl⟩, hss'.mono hxs le_rfl⟩ }
  { le I J := ∀ ⦃x⦄, x ∈ I → x ∈ J
    le_refl _ _ hx := hx
    le_trans _ _ _ h₁ h₂ _ hx := h₂ (h₁ hx)
    le_antisymm _ _ h₁ h₂ := SetLike.ext fun _ ↦ ⟨@h₁ _, @h₂ _⟩
    bot :=
      { carrier := {⊥}
        nonempty' := ⟨⊥, rfl⟩
        lower' := fun _ _ h hb ↦ le_bot_iff.mp (h.trans (Set.mem_singleton_iff.mp hb).le)
        directed' := fun _ ha _ hb ↦ ⟨⊥, rfl, (Set.mem_singleton_iff.mp ha).le,
          (Set.mem_singleton_iff.mp hb).le⟩
        completelyBelow' := fun _ hx ↦ by
          rcases Set.mem_singleton_iff.mp hx with rfl
          exact ⟨⊥, rfl, bot_completelyBelow ⊥⟩ }
    bot_le I _ hx := (Set.mem_singleton_iff.mp hx) ▸ I.bot_mem
    top :=
      { carrier := Set.univ
        nonempty' := ⟨⊤, trivial⟩
        lower' := isLowerSet_univ
        directed' := directedOn_univ
        completelyBelow' := fun x _ ↦ ⟨⊤, trivial, completelyBelow_top x⟩ }
    le_top _ _ _ := trivial
    inf I J :=
      { carrier := (I : Set L) ∩ J
        nonempty' := ⟨⊥, I.bot_mem, J.bot_mem⟩
        lower' := I.lower.inter J.lower
        directed' := fun a ha b hb ↦ ⟨a ⊔ b, ⟨sup_mem ha.1 hb.1, sup_mem ha.2 hb.2⟩,
          le_sup_left, le_sup_right⟩
        completelyBelow' := fun x ⟨hxI, hxJ⟩ ↦ by
          obtain ⟨y₁, hy₁, h₁⟩ := I.exists_completelyBelow hxI
          obtain ⟨y₂, hy₂, h₂⟩ := J.exists_completelyBelow hxJ
          exact ⟨y₁ ⊓ y₂, ⟨I.lower inf_le_left hy₁, J.lower inf_le_right hy₂⟩, h₁.inf_right h₂⟩ }
    inf_le_left _ _ _ hx := hx.1
    inf_le_right _ _ _ hx := hx.2
    le_inf _ _ _ h₁ h₂ _ hx := ⟨h₁ hx, h₂ hx⟩
    sup I J :=
      { carrier := {x : L | ∃ a ∈ I, ∃ b ∈ J, x ≤ a ⊔ b}
        nonempty' := ⟨⊥, ⊥, I.bot_mem, ⊥, J.bot_mem, by simp⟩
        lower' := fun _ _ hxy ⟨a, ha, b, hb, hy⟩ ↦ ⟨a, ha, b, hb, hxy.trans hy⟩
        directed' := fun x₁ ⟨a₁, ha₁, b₁, hb₁, hx₁⟩ x₂ ⟨a₂, ha₂, b₂, hb₂, hx₂⟩ ↦
          ⟨a₁ ⊔ a₂ ⊔ (b₁ ⊔ b₂), ⟨a₁ ⊔ a₂, sup_mem ha₁ ha₂, b₁ ⊔ b₂, sup_mem hb₁ hb₂, le_rfl⟩,
            hx₁.trans (sup_le_sup le_sup_left le_sup_left),
            hx₂.trans (sup_le_sup le_sup_right le_sup_right)⟩
        completelyBelow' := fun x ⟨a, ha, b, hb, hx⟩ ↦ by
          obtain ⟨a', ha', haa'⟩ := I.exists_completelyBelow ha
          obtain ⟨b', hb', hbb'⟩ := J.exists_completelyBelow hb
          exact ⟨a' ⊔ b', ⟨a', ha', b', hb', le_rfl⟩, (haa'.sup hbb').mono hx le_rfl⟩ }
    le_sup_left _ J a ha := ⟨a, ha, ⊥, J.bot_mem, le_sup_left⟩
    le_sup_right I _ b hb := ⟨⊥, I.bot_mem, b, hb, le_sup_right⟩
    sup_le := fun _ _ K hI hJ _ ⟨_, ha, _, hb, hx⟩ ↦ K.lower hx (sup_mem (hI ha) (hJ hb))
    sSup := sSupCRI
    isLUB_sSup 𝒮 :=
      ⟨fun I hI x hx ↦ ⟨{x}, fun _ ha ↦ (Finset.mem_singleton.mp ha) ▸ ⟨I, hI, hx⟩, by simp⟩,
       fun K hK _ ⟨s, hs, hxs⟩ ↦ by
         refine K.lower hxs (finset_sup_mem fun a ha ↦ ?_)
         obtain ⟨I, hI, haI⟩ := hs a ha
         exact hK hI haI⟩
    sInf 𝒮 := sSupCRI {I | ∀ J ∈ 𝒮, ∀ ⦃x⦄, x ∈ I → x ∈ J}
    isGLB_sInf 𝒮 :=
      ⟨fun J hJ x ⟨s, hs, hxs⟩ ↦ by
         refine J.lower hxs (finset_sup_mem fun a ha ↦ ?_)
         obtain ⟨I, hI, haI⟩ := hs a ha
         exact hI J hJ haI,
       fun I hI x hx ↦ ⟨{x}, fun _ ha ↦ (Finset.mem_singleton.mp ha) ▸ ⟨I, hI, hx⟩, by simp⟩⟩ }

instance instInhabited : Inhabited (CompletelyRegularIdeal L) := ⟨⊥⟩

lemma le_def {I J : CompletelyRegularIdeal L} : I ≤ J ↔ ∀ ⦃x⦄, x ∈ I → x ∈ J := Iff.rfl

@[simp] lemma mem_bot {x : L} : x ∈ (⊥ : CompletelyRegularIdeal L) ↔ x = ⊥ := Set.mem_singleton_iff

@[simp] lemma mem_top (x : L) : x ∈ (⊤ : CompletelyRegularIdeal L) := trivial

@[simp] lemma mem_inf {I J : CompletelyRegularIdeal L} {x : L} : x ∈ I ⊓ J ↔ x ∈ I ∧ x ∈ J :=
  Iff.rfl

@[simp] lemma mem_sup {I J : CompletelyRegularIdeal L} {x : L} :
    x ∈ I ⊔ J ↔ ∃ a ∈ I, ∃ b ∈ J, x ≤ a ⊔ b := Iff.rfl

lemma mem_sSup_iff {𝒮 : Set (CompletelyRegularIdeal L)} {x : L} :
    x ∈ sSup 𝒮 ↔ ∃ s : Finset L, (∀ a ∈ s, ∃ I ∈ 𝒮, a ∈ I) ∧ x ≤ s.sup id := Iff.rfl

/-- Frame structure on `Order.CompletelyRegularIdeal L`. -/
instance instOrderFrame : Order.Frame (CompletelyRegularIdeal L) :=
  Order.Frame.ofMinimalAxioms
    { inf_sSup_le_iSup_inf := fun J 𝒮 ↦ le_def.mpr fun x ⟨hxJ, hxS⟩ ↦ by
        obtain ⟨s, hs, hxs⟩ := mem_sSup_iff.mp hxS
        have hdist : x ≤ s.sup (fun a ↦ x ⊓ a) :=
          (le_inf le_rfl hxs).trans_eq (s.sup_inf_distrib_left id x)
        refine (⨆ I ∈ 𝒮, J ⊓ I).lower hdist ?_
        clear hxs hdist
        classical
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s _ ih =>
          rw [Finset.sup_insert]
          obtain ⟨I, hI, haI⟩ := hs a (Finset.mem_insert_self a s)
          exact sup_mem (le_def.mp (le_biSup (fun K ↦ J ⊓ K) hI) ⟨J.lower inf_le_left hxJ,
            I.lower inf_le_right haI⟩) (ih fun b hb ↦ hs b (Finset.mem_insert_of_mem hb)) }

private lemma exists_mem_of_directedOn {𝒮 : Set (CompletelyRegularIdeal L)} (hne : 𝒮.Nonempty)
    (hdir : DirectedOn (· ≤ ·) 𝒮) :
    ∀ t : Finset L, (∀ a ∈ t, ∃ I ∈ 𝒮, a ∈ I) → ∃ I ∈ 𝒮, ∀ a ∈ t, a ∈ I := by
  classical
  intro t
  induction t using Finset.induction_on with
  | empty => intro _; obtain ⟨I, hI⟩ := hne; exact ⟨I, hI, by simp⟩
  | insert a t _ ih =>
    intro ht
    obtain ⟨I₁, hI₁, ha₁⟩ := ht a (Finset.mem_insert_self a t)
    obtain ⟨I₂, hI₂, ht₂⟩ := ih fun b hb ↦ ht b (Finset.mem_insert_of_mem hb)
    obtain ⟨I, hI, h1, h2⟩ := hdir I₁ hI₁ I₂ hI₂
    refine ⟨I, hI, fun b hb ↦ ?_⟩
    rcases Finset.mem_insert.mp hb with rfl | hbt
    · exact le_def.mp h1 ha₁
    · exact le_def.mp h2 (ht₂ b hbt)

/-- Compactness of `Order.CompletelyRegularIdeal L`. -/
instance instIsCompactFrame : IsCompactFrame (CompletelyRegularIdeal L) where
  isCompactElement_top D u hne hdir hlub hu := by
    have htop : (⊤ : L) ∈ sSup D := le_def.mp (hlub.sSup_eq ▸ hu) (mem_top ⊤)
    obtain ⟨s, hs, hstop⟩ := mem_sSup_iff.mp htop
    obtain ⟨I, hID, hsI⟩ := exists_mem_of_directedOn hne hdir s hs
    exact ⟨I, hID, le_def.mpr fun x _ ↦ I.lower le_top (I.lower hstop (finset_sup_mem hsI))⟩

/-- Joins of nonempty directed families in `Order.CompletelyRegularIdeal L` are unions. -/
theorem mem_sSup_of_directedOn {𝒮 : Set (CompletelyRegularIdeal L)} (hne : 𝒮.Nonempty)
    (hdir : DirectedOn (· ≤ ·) 𝒮) {x : L} : x ∈ sSup 𝒮 ↔ ∃ I ∈ 𝒮, x ∈ I := by
  refine ⟨fun hx ↦ ?_, fun ⟨I, hI, hx⟩ ↦ le_def.mp (le_sSup hI) hx⟩
  obtain ⟨s, hs, hxs⟩ := mem_sSup_iff.mp hx
  obtain ⟨I, hI𝒮, hsI⟩ := exists_mem_of_directedOn hne hdir s hs
  exact ⟨I, hI𝒮, I.lower hxs (finset_sup_mem hsI)⟩

/-- The principal completely regular ideal `{x : L | CompletelyBelow x a}` below `a : L`. -/
def crPrincipal (a : L) : CompletelyRegularIdeal L where
  carrier := {x : L | CompletelyBelow x a}
  nonempty' := ⟨⊥, bot_completelyBelow a⟩
  lower' := fun _ _ hxy hy ↦ hy.mono hxy le_rfl
  directed' := fun _ hx _ hy ↦ ⟨_ ⊔ _, hx.sup_left hy, le_sup_left, le_sup_right⟩
  completelyBelow' := fun _ hx ↦
    let ⟨c, hxc, hca⟩ := CompletelyBelow.exists_between hx
    ⟨c, hca, hxc⟩

@[simp] lemma mem_crPrincipal {a x : L} : x ∈ crPrincipal a ↔ CompletelyBelow x a := Iff.rfl

theorem crPrincipal_mono : Monotone (crPrincipal (L := L)) :=
  fun _ _ hab ↦ le_def.mpr fun _ hx ↦ hx.mono le_rfl hab

/-- If `x ≺≺ y` in `L`, then `crPrincipal x ≺ crPrincipal y` in `CompletelyRegularIdeal L`. -/
theorem ratherBelow_crPrincipal_of_completelyBelow {x y : L} (h : CompletelyBelow x y) :
    RatherBelow (crPrincipal x) (crPrincipal y) := by
  rw [ratherBelow_iff_exists]
  obtain ⟨z₁, hxz₁, hz₁y⟩ := h.exists_between
  obtain ⟨z₂, hz₁z₂, hz₂y⟩ := hz₁y.exists_between
  refine ⟨crPrincipal (xᶜ), ?_, ?_⟩
  · ext t
    simp only [mem_inf, mem_crPrincipal, mem_bot]
    exact ⟨fun ⟨htx, htxc⟩ ↦ le_bot_iff.mp ((le_inf htx.le htxc.le).trans inf_compl_eq_bot.le),
      fun h0 ↦ h0 ▸ ⟨bot_completelyBelow _, bot_completelyBelow _⟩⟩
  · refine eq_top_iff.mpr (le_def.mpr fun t _ ↦ ?_)
    refine mem_sup.mpr ⟨z₁ᶜ, hxz₁.compl, z₂, hz₂y, ?_⟩
    have htop : z₁ᶜ ⊔ z₂ = ⊤ := hz₁z₂.ratherBelow
    rw [htop]
    exact le_top

/-- Regularity of `Order.CompletelyRegularIdeal L`. -/
instance instIsRegularFrame : IsRegularFrame (CompletelyRegularIdeal L) where
  eq_sSup_ratherBelow I := by
    refine le_antisymm ?_ (sSup_le fun _ h ↦ h.le)
    rw [le_def]
    intro x hxI
    obtain ⟨y, hyI, hxy⟩ := I.exists_completelyBelow hxI
    obtain ⟨z, hxz, hzy⟩ := hxy.exists_between
    have hcr_rb : RatherBelow (crPrincipal z) (crPrincipal y) :=
      ratherBelow_crPrincipal_of_completelyBelow hzy
    have hcr_le : crPrincipal y ≤ I := fun w hw ↦ I.lower hw.le hyI
    have hrb : RatherBelow (crPrincipal z) I := hcr_rb.mono le_rfl hcr_le
    exact le_def.mp (le_sSup hrb) (mem_crPrincipal.mpr hxz)

end Lattice

/-- Canonical counit frame homomorphism `Order.CompletelyRegularIdeal L → L`, `I ↦ sSup I`. -/
def counitHom (L : Type u) [Order.Frame L] : FrameHom (CompletelyRegularIdeal L) L where
  toFun I := sSup (I : Set L)
  map_inf' I J := by
    refine le_antisymm
      (le_inf (sSup_le_sSup Set.inter_subset_left) (sSup_le_sSup Set.inter_subset_right)) ?_
    rw [sSup_inf_eq]
    refine iSup₂_le fun a haI ↦ ?_
    rw [inf_sSup_eq]
    refine iSup₂_le fun b hbJ ↦ ?_
    exact le_sSup (⟨I.lower inf_le_left haI, J.lower inf_le_right hbJ⟩ :
      a ⊓ b ∈ (I ⊓ J : CompletelyRegularIdeal L))
  map_top' := eq_top_iff.mpr (le_sSup (SetLike.mem_coe.mpr (mem_top (⊤ : L))))
  map_sSup' 𝒮 := by
    refine le_antisymm (sSup_le fun x hx ↦ ?_) (sSup_le ?_)
    · obtain ⟨s, hs, hxs⟩ := mem_sSup_iff.mp hx
      refine hxs.trans ?_
      clear hxs
      classical
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s _ ih =>
        rw [Finset.sup_insert, id_eq]
        obtain ⟨I, hI𝒮, haI⟩ := hs a (Finset.mem_insert_self a s)
        exact sup_le ((le_sSup haI).trans (le_sSup ⟨I, hI𝒮, rfl⟩))
          (ih fun b hb ↦ hs b (Finset.mem_insert_of_mem hb))
    · rintro _ ⟨I, hI𝒮, rfl⟩
      exact sSup_le_sSup fun _ ha ↦ le_def.mp (le_sSup hI𝒮) ha

@[simp] theorem counitHom_apply {L : Type u} [Order.Frame L] (I : CompletelyRegularIdeal L) :
    counitHom L I = sSup (I : Set L) := rfl

section Universal

variable {L M : Type u} [Order.Frame L] [Order.Frame M] [IsCompactFrame M] [IsRegularFrame M]

/-- Completely regular ideal associated to `m : M` under a frame homomorphism
`f : FrameHom M L`. -/
def liftCompactRegularObj (f : FrameHom M L) (m : M) : CompletelyRegularIdeal L where
  carrier := {x : L | ∃ a : M, RatherBelow a m ∧ x ≤ f a}
  nonempty' := ⟨⊥, ⊥, bot_ratherBelow m, bot_le⟩
  lower' := fun _ _ hxy ⟨a, ham, hya⟩ ↦ ⟨a, ham, hxy.trans hya⟩
  directed' := fun _ ⟨a₁, h₁, hx₁⟩ _ ⟨a₂, h₂, hx₂⟩ ↦
    ⟨f (a₁ ⊔ a₂), ⟨a₁ ⊔ a₂, h₁.sup_left h₂, le_rfl⟩,
      hx₁.trans (OrderHomClass.mono f le_sup_left),
      hx₂.trans (OrderHomClass.mono f le_sup_right)⟩
  completelyBelow' := by
    rintro x ⟨a, ham, hxa⟩
    obtain ⟨b, hab, hbm⟩ := RatherBelow.exists_between ham
    have hcb : CompletelyBelow a b := hab.completelyBelow
    exact ⟨f b, ⟨b, hbm, le_rfl⟩, (f.map_completelyBelow hcb).mono hxa le_rfl⟩

@[simp] lemma mem_liftCompactRegularObj {f : FrameHom M L} {m : M} {x : L} :
    x ∈ liftCompactRegularObj f m ↔ ∃ a : M, RatherBelow a m ∧ x ≤ f a := Iff.rfl

/-- Universal lift of any frame homomorphism `f : FrameHom M L` from a compact regular frame `M`
into `Order.CompletelyRegularIdeal L`. -/
def liftCompactRegular (f : FrameHom M L) : FrameHom M (CompletelyRegularIdeal L) where
  toFun := liftCompactRegularObj f
  map_inf' m₁ m₂ := by
    ext x
    simp only [mem_inf, mem_liftCompactRegularObj]
    refine ⟨fun ⟨a, ha, hxa⟩ ↦ ⟨⟨a, ha.mono le_rfl inf_le_left, hxa⟩,
      ⟨a, ha.mono le_rfl inf_le_right, hxa⟩⟩, ?_⟩
    rintro ⟨⟨a₁, h₁, hx₁⟩, ⟨a₂, h₂, hx₂⟩⟩
    exact ⟨a₁ ⊓ a₂, h₁.inf h₂, by rw [map_inf]; exact le_inf hx₁ hx₂⟩
  map_top' := by
    ext x
    simp only [mem_top, mem_liftCompactRegularObj, iff_true]
    exact ⟨⊤, ratherBelow_top ⊤, by rw [map_top]; exact le_top⟩
  map_sSup' S := by
    ext x
    rw [mem_liftCompactRegularObj, mem_sSup_iff]
    constructor
    · rintro ⟨a, haS, hxa⟩
      let T : Set M := {b : M | ∃ s ∈ S, RatherBelow b s}
      have hcov : aᶜ ⊔ sSup T = ⊤ := by
        have hsub : sSup S ≤ sSup T := sSup_le fun s hs ↦ by
          rw [IsRegularFrame.eq_sSup_ratherBelow s]
          exact sSup_le fun b hb ↦ le_sSup ⟨s, hs, hb⟩
        exact top_unique ((haS.symm.le).trans (sup_le_sup_left hsub _))
      obtain ⟨F, hFT, hFtop⟩ := isCompactFrame_iff_exists_finset_sup_eq_top.mp inferInstance
        (insert aᶜ T) (by rw [sSup_insert, hcov])
      classical
      let F_T : Finset M := F.filter (· ∈ T)
      have hFT_sub : (F_T : Set M) ⊆ T := fun b hb ↦ (Finset.mem_filter.mp hb).2
      have htop_le : (⊤ : M) ≤ aᶜ ⊔ F_T.sup id := by
        rw [← hFtop]
        refine Finset.sup_le fun u hu ↦ ?_
        rcases hFT hu with rfl | huT
        · exact le_sup_left
        · exact le_sup_of_le_right (Finset.le_sup (f := id) (Finset.mem_filter.mpr ⟨hu, huT⟩))
      have ha_le : a ≤ F_T.sup id := by
        calc a = a ⊓ ⊤ := (inf_top_eq a).symm
          _ ≤ a ⊓ (aᶜ ⊔ F_T.sup id) := inf_le_inf_left a htop_le
          _ = a ⊓ F_T.sup id := by rw [inf_sup_left, inf_compl_eq_bot, bot_sup_eq]
          _ ≤ F_T.sup id := inf_le_right
      refine ⟨F_T.image f, fun y hy ↦ ?_, ?_⟩
      · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hy
        obtain ⟨m, hmS, hbm⟩ := hFT_sub hb
        exact ⟨liftCompactRegularObj f m, ⟨m, hmS, rfl⟩, ⟨b, hbm, le_rfl⟩⟩
      · calc x ≤ f a := hxa
          _ ≤ f (F_T.sup id) := OrderHomClass.mono f ha_le
          _ = F_T.sup (f ∘ id) := map_finset_sup f F_T id
          _ = (F_T.image f).sup id := by rw [Finset.sup_image]; rfl
    · rintro ⟨s, hs, hxs⟩
      classical
      have hex : ∀ t : Finset L, (∀ y ∈ t, ∃ I ∈ liftCompactRegularObj f '' S, y ∈ I) →
          ∃ a : M, RatherBelow a (sSup S) ∧ t.sup id ≤ f a := by
        intro t
        induction t using Finset.induction_on with
        | empty => intro _; exact ⟨⊥, bot_ratherBelow (sSup S), by simp⟩
        | insert y t _ ih =>
          intro ht
          obtain ⟨_, ⟨m, hmS, rfl⟩, a₁, ha₁m, hya₁⟩ := ht y (Finset.mem_insert_self y t)
          obtain ⟨a₂, ha₂S, hta₂⟩ := ih fun z hz ↦ ht z (Finset.mem_insert_of_mem hz)
          refine ⟨a₁ ⊔ a₂, (ha₁m.mono le_rfl (le_sSup hmS)).sup_left ha₂S, ?_⟩
          rw [Finset.sup_insert, id_eq, map_sup]
          exact sup_le_sup hya₁ hta₂
      obtain ⟨a, haS, hsa⟩ := hex s hs
      exact ⟨a, haS, hxs.trans hsa⟩

@[simp] theorem liftCompactRegular_apply (f : FrameHom M L) (m : M) :
    liftCompactRegular f m = liftCompactRegularObj f m := rfl

/-- Composition with the counit recovers `f`. -/
@[simp] theorem counitHom_comp_liftCompactRegular (f : FrameHom M L) :
    (counitHom L).comp (liftCompactRegular f) = f := by
  ext m
  refine le_antisymm ?_ ?_
  · refine sSup_le ?_
    rintro x hx
    obtain ⟨a, ham, hxa⟩ := (mem_liftCompactRegularObj (f := f)).mp hx
    exact hxa.trans (OrderHomClass.mono f ham.le)
  · have hm : m = sSup {a : M | RatherBelow a m} := IsRegularFrame.eq_sSup_ratherBelow m
    conv_lhs => rw [hm, map_sSup]
    refine sSup_le ?_
    rintro _ ⟨a, ha, rfl⟩
    exact le_sSup (SetLike.mem_coe.mpr (⟨a, ha, le_rfl⟩ : f a ∈ liftCompactRegularObj f m))

/-- Uniqueness of the universal lift into `Order.CompletelyRegularIdeal L`. -/
theorem liftCompactRegular_unique (f : FrameHom M L)
    (g : FrameHom M (CompletelyRegularIdeal L)) (hg : (counitHom L).comp g = f) :
    g = liftCompactRegular f := by
  ext m x
  rw [liftCompactRegular_apply, mem_liftCompactRegularObj]
  constructor
  · intro hxm
    have hm : m = sSup {a : M | RatherBelow a m} := IsRegularFrame.eq_sSup_ratherBelow m
    have hx_sup : x ∈ sSup (g '' {a : M | RatherBelow a m}) := by
      have hgm : g m = sSup (g '' {a : M | RatherBelow a m}) := by
        conv_lhs => rw [hm, map_sSup]
      rwa [← hgm]
    have hne : (g '' {a : M | RatherBelow a m}).Nonempty :=
      ⟨g ⊥, ⊥, bot_ratherBelow m, rfl⟩
    have hdir : DirectedOn (· ≤ ·) (g '' {a : M | RatherBelow a m}) := by
      rintro _ ⟨a₁, ha₁, rfl⟩ _ ⟨a₂, ha₂, rfl⟩
      exact ⟨g (a₁ ⊔ a₂), ⟨a₁ ⊔ a₂, ha₁.sup_left ha₂, rfl⟩,
        OrderHomClass.mono g le_sup_left, OrderHomClass.mono g le_sup_right⟩
    obtain ⟨_, ⟨a, ha, rfl⟩, hxa⟩ := (mem_sSup_of_directedOn hne hdir).mp hx_sup
    refine ⟨a, ha, ?_⟩
    have hfa : counitHom L (g a) = f a := DFunLike.congr_fun hg a
    rw [← hfa, counitHom_apply]
    exact le_sSup (SetLike.mem_coe.mpr hxa)
  · rintro ⟨a, ham, hxa⟩
    have htop : g aᶜ ⊔ g m = ⊤ := by rw [← map_sup, ham, map_top]
    have htop_mem : (⊤ : L) ∈ g aᶜ ⊔ g m := htop ▸ mem_top ⊤
    obtain ⟨u, hu, v, hv, huv⟩ := mem_sup.mp htop_mem
    have hu_le : u ≤ f aᶜ := by
      have hfac : counitHom L (g aᶜ) = f aᶜ := DFunLike.congr_fun hg aᶜ
      rw [← hfac, counitHom_apply]
      exact le_sSup (SetLike.mem_coe.mpr hu)
    have hinf_bot : f a ⊓ u = ⊥ := le_bot_iff.mp <| calc
      f a ⊓ u ≤ f a ⊓ f aᶜ := inf_le_inf_left _ hu_le
      _ = f (a ⊓ aᶜ) := (map_inf f a aᶜ).symm
      _ = ⊥ := by rw [inf_compl_eq_bot, map_bot]
    have hle_v : f a ≤ v := calc
      f a = f a ⊓ ⊤ := (inf_top_eq (f a)).symm
      _ = f a ⊓ (u ⊔ v) := by rw [eq_top_iff.mpr huv]
      _ = (f a ⊓ u) ⊔ (f a ⊓ v) := inf_sup_left (f a) u v
      _ = f a ⊓ v := by rw [hinf_bot, bot_sup_eq]
      _ ≤ v := inf_le_right
    exact (g m).lower (hxa.trans hle_v) hv

end Universal

end CompletelyRegularIdeal

end Order

namespace Locale

open CategoryTheory Order

/-- Coreflector functor `Frm.{u} ⥤ KRFrmCat.{u}` taking each frame `L` to its frame of completely
regular ideals `Order.CompletelyRegularIdeal L`. -/
noncomputable def krFrmCoreflector : Frm.{u} ⥤ KRFrmCat.{u} where
  obj L := ⟨Frm.of (CompletelyRegularIdeal L), inferInstance, inferInstance⟩
  map {L₁ L₂} f := ObjectProperty.homMk (Frm.ofHom (CompletelyRegularIdeal.liftCompactRegular
    (f.hom.comp (CompletelyRegularIdeal.counitHom L₁))))
  map_id L := by
    apply ObjectProperty.hom_ext
    apply ConcreteCategory.hom_ext
    intro m
    have huniq := CompletelyRegularIdeal.liftCompactRegular_unique
      (((𝟙 L : L ⟶ L).hom).comp (CompletelyRegularIdeal.counitHom L))
      (FrameHom.id (CompletelyRegularIdeal L)) (by ext I; rfl)
    exact DFunLike.congr_fun huniq.symm m
  map_comp {L₁ L₂ L₃} f g := by
    apply ObjectProperty.hom_ext
    apply ConcreteCategory.hom_ext
    intro m
    let ψ := ((f ≫ g).hom.comp (CompletelyRegularIdeal.counitHom L₁))
    let lhs : FrameHom (CompletelyRegularIdeal L₁) (CompletelyRegularIdeal L₃) :=
      (CompletelyRegularIdeal.liftCompactRegular
        (g.hom.comp (CompletelyRegularIdeal.counitHom L₂))).comp
        (CompletelyRegularIdeal.liftCompactRegular
          (f.hom.comp (CompletelyRegularIdeal.counitHom L₁)))
    have huniq := CompletelyRegularIdeal.liftCompactRegular_unique ψ lhs (by
      ext I
      have hg := DFunLike.congr_fun
        (CompletelyRegularIdeal.counitHom_comp_liftCompactRegular
          (g.hom.comp (CompletelyRegularIdeal.counitHom L₂)))
        (CompletelyRegularIdeal.liftCompactRegular
          (f.hom.comp (CompletelyRegularIdeal.counitHom L₁)) I)
      have hf := DFunLike.congr_fun
        (CompletelyRegularIdeal.counitHom_comp_liftCompactRegular
          (f.hom.comp (CompletelyRegularIdeal.counitHom L₁))) I
      simp only [FrameHom.comp_apply] at hg hf
      change CompletelyRegularIdeal.counitHom L₃
        ((CompletelyRegularIdeal.liftCompactRegular
          (g.hom.comp (CompletelyRegularIdeal.counitHom L₂)))
          ((CompletelyRegularIdeal.liftCompactRegular
            (f.hom.comp (CompletelyRegularIdeal.counitHom L₁))) I)) =
        (g.hom (f.hom (CompletelyRegularIdeal.counitHom L₁ I)))
      rw [hg, hf])
    exact DFunLike.congr_fun huniq.symm m

/-- Coreflection adjunction `KRFrmProp.ι ⊣ krFrmCoreflector`. -/
noncomputable def krFrmCoreflectionAdj : KRFrmProp.{u}.ι ⊣ krFrmCoreflector.{u} :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun M L ↦
        let _ : IsCompactFrame M.obj := M.property.1
        let _ : IsRegularFrame M.obj := M.property.2
        let _ : IsCompactFrame (KRFrmProp.ι.obj M) := M.property.1
        let _ : IsRegularFrame (KRFrmProp.ι.obj M) := M.property.2
        { toFun := fun f ↦ ObjectProperty.homMk
            (X := M) (Y := krFrmCoreflector.obj L)
            (ConcreteCategory.ofHom (C := Frm) (CompletelyRegularIdeal.liftCompactRegular f.hom))
          invFun := fun g ↦ ConcreteCategory.ofHom (C := Frm)
            ((CompletelyRegularIdeal.counitHom L).comp g.hom.hom)
          left_inv := fun f ↦ by
            apply ConcreteCategory.hom_ext
            exact DFunLike.congr_fun
              (CompletelyRegularIdeal.counitHom_comp_liftCompactRegular f.hom)
          right_inv := fun g ↦ by
            apply ObjectProperty.hom_ext
            apply ConcreteCategory.hom_ext
            have huniq := CompletelyRegularIdeal.liftCompactRegular_unique
              ((CompletelyRegularIdeal.counitHom L).comp g.hom.hom) g.hom.hom rfl
            exact DFunLike.congr_fun huniq.symm }
      homEquiv_naturality_left_symm := fun f g ↦ by
        apply ConcreteCategory.hom_ext
        intro x
        rfl
      homEquiv_naturality_right := fun {M L₁ L₂} f g ↦ by
        let _ : IsCompactFrame M.obj := M.property.1
        let _ : IsRegularFrame M.obj := M.property.2
        let _ : IsCompactFrame (KRFrmProp.ι.obj M) := M.property.1
        let _ : IsRegularFrame (KRFrmProp.ι.obj M) := M.property.2
        apply ObjectProperty.hom_ext
        apply ConcreteCategory.hom_ext
        intro m
        let φ : FrameHom M.obj L₂ := (f ≫ g).hom
        let rhs : FrameHom M.obj (CompletelyRegularIdeal L₂) :=
          (CompletelyRegularIdeal.liftCompactRegular
            (g.hom.comp (CompletelyRegularIdeal.counitHom L₁))).comp
            (CompletelyRegularIdeal.liftCompactRegular f.hom)
        have huniq := CompletelyRegularIdeal.liftCompactRegular_unique φ rhs (by
          ext x
          have hg := DFunLike.congr_fun
            (CompletelyRegularIdeal.counitHom_comp_liftCompactRegular
              (g.hom.comp (CompletelyRegularIdeal.counitHom L₁)))
            (CompletelyRegularIdeal.liftCompactRegular f.hom x)
          have hf := DFunLike.congr_fun
            (CompletelyRegularIdeal.counitHom_comp_liftCompactRegular f.hom) x
          simp only [FrameHom.comp_apply] at hg hf
          dsimp only [rhs, φ]
          simp only [FrameHom.comp_apply]
          rw [hg, hf]
          rfl)
        exact DFunLike.congr_fun huniq.symm m }

/-- Compact regular frames form a coreflective full subcategory of `Frm`. -/
noncomputable instance instCoreflectiveKRFrm : Coreflective KRFrmProp.{u}.ι where
  R := krFrmCoreflector
  adj := krFrmCoreflectionAdj

end Locale
