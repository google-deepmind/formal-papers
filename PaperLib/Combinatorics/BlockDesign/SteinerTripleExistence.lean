module

public import PaperLib.Combinatorics.BlockDesign.SteinerTriple

/-!
# Bose's Construction and Existence of Steiner Triple Systems of Order `6k + 3`

Explicit construction due to Bose establishing the existence of Steiner triple systems
(`IsSteinerTriple`) of every order `n ≡ 3 [MOD 6]`. Given `k : ℕ`, the ground set
`ZMod (2 * k + 1) × Fin 3` carries the Bose midpoint operation `SteinerTriple.boseMidpoint`,
vertical blocks `SteinerTriple.boseVerticalBlock`, and slant blocks `SteinerTriple.boseSlantBlock`
forming the Bose block family `SteinerTriple.boseBlocks`. Transporting along cardinality
equivalences yields existence on arbitrary finite types and `Fin n` whenever `n % 6 = 3`,
alongside `[Nontrivial]` witnesses at order `9` (`12` blocks) and nonexistence at order `6`.

## Main declarations

- `SteinerTriple.boseMidpoint`, `SteinerTriple.boseMidpoint_def`,
  `SteinerTriple.boseMidpoint_comm`, `SteinerTriple.two_mul_boseMidpoint`,
  `SteinerTriple.boseMidpoint_self`, `SteinerTriple.boseMidpoint_eq_iff`,
  `SteinerTriple.boseMidpoint_ne_left_of_ne`: midpoint operation `(x + y) * (k + 1)` in
  `ZMod (2 * k + 1)` and its algebraic characterization.
- `SteinerTriple.boseVerticalBlock`, `SteinerTriple.boseVerticalBlock_def`,
  `SteinerTriple.mem_boseVerticalBlock_iff`, `SteinerTriple.card_boseVerticalBlock`,
  `SteinerTriple.boseSlantBlock`, `SteinerTriple.boseSlantBlock_def`,
  `SteinerTriple.boseSlantBlock_comm`, `SteinerTriple.mem_boseSlantBlock_iff`,
  `SteinerTriple.card_boseSlantBlock_of_ne`: vertical and slant `3`-element blocks in
  `ZMod (2 * k + 1) × Fin 3`.
- `SteinerTriple.boseBlocks`, `SteinerTriple.boseBlocks_def`,
  `SteinerTriple.mem_boseBlocks_iff`, `SteinerTriple.instIsSteinerTripleBoseBlocks`,
  `SteinerTriple.card_boseBlocks`: Bose block family, proof of `IsSteinerTriple`, and exact block
  count `(2 * k + 1) * (3 * k + 1)`.
- `SteinerTriple.exists_isSteinerTriple_of_mod_six_eq_three`,
  `SteinerTriple.exists_isSteinerTriple_fin_of_mod_six_eq_three`,
  `SteinerTriple.exists_nontrivial_boseBlocks`,
  `SteinerTriple.not_exists_isSteinerTriple_fin_six`: general existence for orders congruent to `3`
  modulo `6`, `[Nontrivial]` order-`9` witness, and nonexistence at order `6`.

## References

* Kristóf Bérczi, Endre Boros, Kazuhisa Makino, *Matroid Horn functions*, arXiv:2301.06642
  (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Finset

namespace SteinerTriple

section BoseMidpoint

/-- Bose midpoint operation on `ZMod (2 * k + 1)`, multiplying `x + y` by the modular inverse
`k + 1` of `2` modulo `2 * k + 1`. -/
def boseMidpoint (k : ℕ) (x y : ZMod (2 * k + 1)) : ZMod (2 * k + 1) :=
  (x + y) * ((k + 1 : ℕ) : ZMod (2 * k + 1))

/-- Definitional unfolding of `SteinerTriple.boseMidpoint`. -/
lemma boseMidpoint_def (k : ℕ) (x y : ZMod (2 * k + 1)) :
    boseMidpoint k x y = (x + y) * ((k + 1 : ℕ) : ZMod (2 * k + 1)) := rfl

private lemma two_mul_natCast_succ (k : ℕ) :
    (2 : ZMod (2 * k + 1)) * ((k + 1 : ℕ) : ZMod (2 * k + 1)) = 1 := by
  calc (2 : ZMod (2 * k + 1)) * ((k + 1 : ℕ) : ZMod (2 * k + 1))
      = (((2 * k + 1) + 1 : ℕ) : ZMod (2 * k + 1)) := by norm_cast
    _ = ((2 * k + 1 : ℕ) : ZMod (2 * k + 1)) + 1 := by push_cast; rfl
    _ = 1 := by rw [ZMod.natCast_self, zero_add]

/-- Commutativity of `SteinerTriple.boseMidpoint`. -/
lemma boseMidpoint_comm (k : ℕ) (x y : ZMod (2 * k + 1)) :
    boseMidpoint k x y = boseMidpoint k y x := by
  rw [boseMidpoint_def, boseMidpoint_def, add_comm x y]

/-- Doubling `SteinerTriple.boseMidpoint k x y` recovers `x + y`. -/
lemma two_mul_boseMidpoint (k : ℕ) (x y : ZMod (2 * k + 1)) :
    2 * boseMidpoint k x y = x + y := by
  rw [boseMidpoint_def]
  calc 2 * ((x + y) * ((k + 1 : ℕ) : ZMod (2 * k + 1)))
      = (x + y) * (2 * ((k + 1 : ℕ) : ZMod (2 * k + 1))) := by ring
    _ = (x + y) * 1 := by rw [two_mul_natCast_succ]
    _ = x + y := mul_one _

/-- Idempotence of `SteinerTriple.boseMidpoint`: `boseMidpoint k x x = x`. -/
@[simp, grind =] lemma boseMidpoint_self (k : ℕ) (x : ZMod (2 * k + 1)) :
    boseMidpoint k x x = x := by
  rw [boseMidpoint_def]
  calc (x + x) * ((k + 1 : ℕ) : ZMod (2 * k + 1))
      = x * (2 * ((k + 1 : ℕ) : ZMod (2 * k + 1))) := by ring
    _ = x * 1 := by rw [two_mul_natCast_succ]
    _ = x := mul_one _

/-- Characterization of `SteinerTriple.boseMidpoint k x y = z` as `x + y = 2 * z`. -/
lemma boseMidpoint_eq_iff (k : ℕ) (x y z : ZMod (2 * k + 1)) :
    boseMidpoint k x y = z ↔ x + y = 2 * z := by
  constructor
  · intro h
    rw [← h, two_mul_boseMidpoint]
  · intro h
    rw [boseMidpoint_def, h]
    calc (2 * z) * ((k + 1 : ℕ) : ZMod (2 * k + 1))
        = z * (2 * ((k + 1 : ℕ) : ZMod (2 * k + 1))) := by ring
      _ = z * 1 := by rw [two_mul_natCast_succ]
      _ = z := mul_one _

/-- For distinct `x ≠ y` in `ZMod (2 * k + 1)`, `boseMidpoint k x y ≠ x`. -/
lemma boseMidpoint_ne_left_of_ne {k : ℕ} {x y : ZMod (2 * k + 1)} (hxy : x ≠ y) :
    boseMidpoint k x y ≠ x := by
  intro h
  rw [boseMidpoint_eq_iff, two_mul x] at h
  exact hxy (add_left_cancel h).symm

end BoseMidpoint

section BoseBlocks

/-- Vertical block `{(x, 0), (x, 1), (x, 2)}` at `x : ZMod (2 * k + 1)`. -/
def boseVerticalBlock (k : ℕ) (x : ZMod (2 * k + 1)) :
    Finset (ZMod (2 * k + 1) × Fin 3) :=
  {(x, 0), (x, 1), (x, 2)}

/-- Definitional unfolding of `SteinerTriple.boseVerticalBlock`. -/
lemma boseVerticalBlock_def (k : ℕ) (x : ZMod (2 * k + 1)) :
    boseVerticalBlock k x = {(x, 0), (x, 1), (x, 2)} := rfl

/-- Membership characterization for `SteinerTriple.boseVerticalBlock`. -/
@[simp, grind =] lemma mem_boseVerticalBlock_iff {k : ℕ} {x : ZMod (2 * k + 1)}
    {p : ZMod (2 * k + 1) × Fin 3} :
    p ∈ boseVerticalBlock k x ↔ p.1 = x := by
  rcases p with ⟨a, i⟩
  simp only [boseVerticalBlock_def, mem_insert, mem_singleton, Prod.mk.injEq]
  constructor
  · rintro (⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩) <;> rfl
  · rintro rfl
    fin_cases i <;> simp

/-- Every vertical block `SteinerTriple.boseVerticalBlock k x` has cardinality `3`. -/
@[simp, grind =] lemma card_boseVerticalBlock (k : ℕ) (x : ZMod (2 * k + 1)) :
    #(boseVerticalBlock k x) = 3 := by
  rw [boseVerticalBlock_def, card_insert_of_notMem, card_insert_of_notMem, card_singleton] <;>
    simp

/-- Slant block `{(x, i), (y, i), (boseMidpoint k x y, i + 1)}` in `ZMod (2 * k + 1) × Fin 3`. -/
def boseSlantBlock (k : ℕ) (x y : ZMod (2 * k + 1)) (i : Fin 3) :
    Finset (ZMod (2 * k + 1) × Fin 3) :=
  {(x, i), (y, i), (boseMidpoint k x y, i + 1)}

/-- Definitional unfolding of `SteinerTriple.boseSlantBlock`. -/
lemma boseSlantBlock_def (k : ℕ) (x y : ZMod (2 * k + 1)) (i : Fin 3) :
    boseSlantBlock k x y i = {(x, i), (y, i), (boseMidpoint k x y, i + 1)} := rfl

/-- Membership characterization for `SteinerTriple.boseSlantBlock`. -/
@[simp, grind =] lemma mem_boseSlantBlock_iff {k : ℕ} {x y : ZMod (2 * k + 1)} {i : Fin 3}
    {p : ZMod (2 * k + 1) × Fin 3} :
    p ∈ boseSlantBlock k x y i ↔
      p = (x, i) ∨ p = (y, i) ∨ p = (boseMidpoint k x y, i + 1) := by
  simp [boseSlantBlock_def]

/-- Symmetry of `SteinerTriple.boseSlantBlock` in its first two point arguments. -/
lemma boseSlantBlock_comm (k : ℕ) (x y : ZMod (2 * k + 1)) (i : Fin 3) :
    boseSlantBlock k x y i = boseSlantBlock k y x i := by
  ext p
  simp only [mem_boseSlantBlock_iff, boseMidpoint_comm]
  tauto

private lemma finThree_ne_add_one (i : Fin 3) : i ≠ i + 1 := by
  fin_cases i <;> decide

/-- Every slant block `SteinerTriple.boseSlantBlock k x y i` with `x ≠ y` has cardinality `3`. -/
lemma card_boseSlantBlock_of_ne {k : ℕ} {x y : ZMod (2 * k + 1)} (hxy : x ≠ y) (i : Fin 3) :
    #(boseSlantBlock k x y i) = 3 := by
  have hi : i ≠ i + 1 := finThree_ne_add_one i
  rw [boseSlantBlock_def, card_insert_of_notMem, card_insert_of_notMem, card_singleton]
  · simp [hi]
  · simp [hxy, hi]

/-- The Bose block family on `ZMod (2 * k + 1) × Fin 3`, consisting of all vertical blocks and all
slant blocks with distinct first coordinates. -/
def boseBlocks (k : ℕ) : Finset (Finset (ZMod (2 * k + 1) × Fin 3)) :=
  Finset.univ.image (boseVerticalBlock k) ∪
    (((Finset.univ : Finset (ZMod (2 * k + 1))).offDiag ×ˢ (Finset.univ : Finset (Fin 3))).image
      fun xyi ↦ boseSlantBlock k xyi.1.1 xyi.1.2 xyi.2)

/-- Definitional unfolding of `SteinerTriple.boseBlocks`. -/
lemma boseBlocks_def (k : ℕ) :
    boseBlocks k =
      Finset.univ.image (boseVerticalBlock k) ∪
        (((Finset.univ : Finset (ZMod (2 * k + 1))).offDiag ×ˢ (Finset.univ : Finset (Fin 3))).image
          fun xyi ↦ boseSlantBlock k xyi.1.1 xyi.1.2 xyi.2) := rfl

/-- Membership characterization for `SteinerTriple.boseBlocks`. -/
@[simp, grind =] lemma mem_boseBlocks_iff {k : ℕ}
    {B : Finset (ZMod (2 * k + 1) × Fin 3)} :
    B ∈ boseBlocks k ↔
      (∃ x, B = boseVerticalBlock k x) ∨ (∃ x y i, x ≠ y ∧ B = boseSlantBlock k x y i) := by
  simp only [boseBlocks_def, mem_union, mem_image, mem_univ, true_and, mem_product, mem_offDiag,
    and_true, Prod.exists]
  constructor
  · rintro (⟨x, rfl⟩ | ⟨x, y, i, hxy, rfl⟩)
    · exact Or.inl ⟨x, rfl⟩
    · exact Or.inr ⟨x, y, i, hxy, rfl⟩
  · rintro (⟨x, rfl⟩ | ⟨x, y, i, hxy, rfl⟩)
    · exact Or.inl ⟨x, rfl⟩
    · exact Or.inr ⟨x, y, i, hxy, rfl⟩

private lemma notMem_boseSlantBlock_pair_same_fst {k : ℕ} {x u v : ZMod (2 * k + 1)}
    (huv : u ≠ v) {i₁ i₂ j : Fin 3} (hi : i₁ ≠ i₂)
    (h₁ : (x, i₁) ∈ boseSlantBlock k u v j) (h₂ : (x, i₂) ∈ boseSlantBlock k u v j) : False := by
  simp only [mem_boseSlantBlock_iff, Prod.mk.injEq] at h₁ h₂
  rcases h₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases h₂ with ⟨hx, hj⟩ | ⟨hx, hj⟩ | ⟨hx, hj⟩
  · exact hi hj.symm
  · exact hi hj.symm
  · exact boseMidpoint_ne_left_of_ne huv hx.symm
  · exact hi hj.symm
  · exact hi hj.symm
  · exact boseMidpoint_ne_left_of_ne huv.symm (by rw [boseMidpoint_comm]; exact hx.symm)
  · exact boseMidpoint_ne_left_of_ne huv hx
  · exact boseMidpoint_ne_left_of_ne huv.symm (by rw [boseMidpoint_comm]; exact hx)
  · exact hi hj.symm

private lemma finThree_eq_of_mem_pair_succ {a b : Fin 3}
    (ha : a = b ∨ a = b + 1) (ha1 : a + 1 = b ∨ a + 1 = b + 1) : a = b := by
  revert a b; decide

private lemma finThree_trichotomy (i₁ i₂ : Fin 3) :
    i₁ = i₂ ∨ i₂ = i₁ + 1 ∨ i₁ = i₂ + 1 := by
  revert i₁ i₂; decide

private lemma existsUnique_boseBlocks_step {k : ℕ} {x₁ x₂ : ZMod (2 * k + 1)} (hx : x₁ ≠ x₂)
    (i : Fin 3) :
    ∃! B, B ∈ boseBlocks k ∧ (x₁, i) ∈ B ∧ (x₂, i + 1) ∈ B := by
  set y : ZMod (2 * k + 1) := 2 * x₂ - x₁
  have hxy : x₁ ≠ y := by
    intro h
    have h2 : x₁ + x₁ = 2 * x₂ := by
      calc x₁ + x₁ = x₁ + y := by rw [← h]
        _ = 2 * x₂ := by dsimp [y]; ring
    have hmid1 : boseMidpoint k x₁ x₁ = x₂ := (boseMidpoint_eq_iff k x₁ x₁ x₂).mpr h2
    rw [boseMidpoint_self] at hmid1
    exact hx hmid1
  have hmid : boseMidpoint k x₁ y = x₂ := by
    rw [boseMidpoint_eq_iff]; dsimp [y]; ring
  refine ⟨boseSlantBlock k x₁ y i, ⟨?_, ?_, ?_⟩, ?_⟩
  · rw [mem_boseBlocks_iff]
    exact Or.inr ⟨x₁, y, i, hxy, rfl⟩
  · simp
  · simp [hmid]
  · rintro B ⟨hB, h₁, h₂⟩
    rw [mem_boseBlocks_iff] at hB
    rcases hB with ⟨z, rfl⟩ | ⟨u, v, j, huv, rfl⟩
    · simp only [mem_boseVerticalBlock_iff] at h₁ h₂
      exact False.elim (hx (h₁.trans h₂.symm))
    · have hj_eq : i = j := by
        simp only [mem_boseSlantBlock_iff, Prod.mk.injEq] at h₁ h₂
        have ha : i = j ∨ i = j + 1 := by tauto
        have ha1 : i + 1 = j ∨ i + 1 = j + 1 := by tauto
        exact finThree_eq_of_mem_pair_succ ha ha1
      subst hj_eq
      simp only [mem_boseSlantBlock_iff, Prod.mk.injEq] at h₁ h₂
      have hmid_uv : boseMidpoint k u v = x₂ := by
        rcases h₂ with ⟨_, h0⟩ | ⟨_, h0⟩ | ⟨huv', _⟩
        · exact False.elim (finThree_ne_add_one i h0.symm)
        · exact False.elim (finThree_ne_add_one i h0.symm)
        · exact huv'.symm
      rcases h₁ with ⟨hux, _⟩ | ⟨hvx, _⟩ | ⟨_, h0⟩
      · have hv : v = y := by
          have hsum := (boseMidpoint_eq_iff k u v x₂).mp hmid_uv
          dsimp [y]
          calc v = (u + v) - u := by ring
            _ = 2 * x₂ - x₁ := by rw [hsum, hux]
        rw [hux, hv]
      · have hu : u = y := by
          have hsum := (boseMidpoint_eq_iff k u v x₂).mp hmid_uv
          dsimp [y]
          calc u = (u + v) - v := by ring
            _ = 2 * x₂ - x₁ := by rw [hsum, hvx]
        rw [hvx, hu, boseSlantBlock_comm]
      · exact False.elim (finThree_ne_add_one i h0)

private lemma existsUnique_boseBlocks_same_snd {k : ℕ} {x₁ x₂ : ZMod (2 * k + 1)} (hx : x₁ ≠ x₂)
    (i : Fin 3) :
    ∃! B, B ∈ boseBlocks k ∧ (x₁, i) ∈ B ∧ (x₂, i) ∈ B := by
  refine ⟨boseSlantBlock k x₁ x₂ i, ⟨?_, ?_, ?_⟩, ?_⟩
  · rw [mem_boseBlocks_iff]
    exact Or.inr ⟨x₁, x₂, i, hx, rfl⟩
  · simp
  · simp
  · rintro B ⟨hB, h₁, h₂⟩
    rw [mem_boseBlocks_iff] at hB
    rcases hB with ⟨z, rfl⟩ | ⟨u, v, j, huv, rfl⟩
    · simp only [mem_boseVerticalBlock_iff] at h₁ h₂
      exact False.elim (hx (h₁.trans h₂.symm))
    · simp only [mem_boseSlantBlock_iff, Prod.mk.injEq] at h₁ h₂
      rcases h₁ with ⟨hux, hj⟩ | ⟨hvx, hj⟩ | ⟨hux, hj⟩
      · rcases h₂ with ⟨huy, _⟩ | ⟨hvy, _⟩ | ⟨_, hj'⟩
        · exact False.elim (hx (hux.trans huy.symm))
        · rw [hux, hvy, hj]
        · exact False.elim (finThree_ne_add_one j (hj.symm.trans hj'))
      · rcases h₂ with ⟨huy, _⟩ | ⟨hvy, _⟩ | ⟨_, hj'⟩
        · rw [hvx, huy, hj, boseSlantBlock_comm]
        · exact False.elim (hx (hvx.trans hvy.symm))
        · exact False.elim (finThree_ne_add_one j (hj.symm.trans hj'))
      · rcases h₂ with ⟨_, hj'⟩ | ⟨_, hj'⟩ | ⟨hx2, _⟩
        · exact False.elim (finThree_ne_add_one j (hj'.symm.trans hj))
        · exact False.elim (finThree_ne_add_one j (hj'.symm.trans hj))
        · exact False.elim (hx (hux.trans hx2.symm))

/-- `SteinerTriple.boseBlocks k` is a Steiner triple design on `ZMod (2 * k + 1) × Fin 3` for
every `k : ℕ`. -/
instance instIsSteinerTripleBoseBlocks (k : ℕ) : IsSteinerTriple (boseBlocks k) where
  card_eq_three B hB := by
    rw [mem_boseBlocks_iff] at hB
    rcases hB with ⟨x, rfl⟩ | ⟨x, y, i, hxy, rfl⟩
    · exact card_boseVerticalBlock k x
    · exact card_boseSlantBlock_of_ne hxy i
  existsUnique_block {p q} hpq := by
    rcases p with ⟨x₁, i₁⟩
    rcases q with ⟨x₂, i₂⟩
    by_cases hx : x₁ = x₂
    · subst hx
      have hi : i₁ ≠ i₂ := fun h ↦ hpq (by rw [h])
      refine ⟨boseVerticalBlock k x₁, ⟨?_, ?_, ?_⟩, ?_⟩
      · rw [mem_boseBlocks_iff]; exact Or.inl ⟨x₁, rfl⟩
      · simp
      · simp
      · rintro B ⟨hB, h₁, h₂⟩
        rw [mem_boseBlocks_iff] at hB
        rcases hB with ⟨z, rfl⟩ | ⟨u, v, j, huv, rfl⟩
        · simp only [mem_boseVerticalBlock_iff] at h₁
          rw [h₁]
        · exact False.elim (notMem_boseSlantBlock_pair_same_fst huv hi h₁ h₂)
    · rcases finThree_trichotomy i₁ i₂ with rfl | rfl | rfl
      · exact existsUnique_boseBlocks_same_snd hx i₁
      · exact existsUnique_boseBlocks_step hx i₁
      · obtain ⟨B, hB, huniq⟩ := existsUnique_boseBlocks_step (Ne.symm hx) i₂
        refine ⟨B, ⟨hB.1, hB.2.2, hB.2.1⟩, fun B' hB' ↦ huniq B' ⟨hB'.1, hB'.2.2, hB'.2.1⟩⟩

/-- Exact cardinality of the Bose block family `SteinerTriple.boseBlocks k`:
`#(boseBlocks k) = (2 * k + 1) * (3 * k + 1)`. -/
theorem card_boseBlocks (k : ℕ) : #(boseBlocks k) = (2 * k + 1) * (3 * k + 1) := by
  rw [SteinerTriple.card_blocks (boseBlocks k)]
  have hcard : Fintype.card (ZMod (2 * k + 1) × Fin 3) = 6 * k + 3 := by
    rw [Fintype.card_prod, ZMod.card, Fintype.card_fin]
    ring
  rw [hcard, Nat.choose_two_right]
  have hnum : (6 * k + 3) * (6 * k + 3 - 1) = 2 * (3 * ((2 * k + 1) * (3 * k + 1))) := by
    rw [show 6 * k + 3 - 1 = 6 * k + 2 by omega]
    ring
  rw [hnum, Nat.mul_div_right _ (by decide), Nat.mul_div_right _ (by decide)]

/-- Bose's existence theorem on arbitrary finite types: every finite type `V` with
`Fintype.card V % 6 = 3` admits a Steiner triple design. -/
theorem exists_isSteinerTriple_of_mod_six_eq_three {V : Type*} [Fintype V]
    (hcard : Fintype.card V % 6 = 3) :
    ∃ blocks : Finset (Finset V), IsSteinerTriple blocks := by
  set k : ℕ := Fintype.card V / 6
  have hcard_eq : Fintype.card (ZMod (2 * k + 1) × Fin 3) = Fintype.card V := by
    rw [Fintype.card_prod, ZMod.card, Fintype.card_fin]
    omega
  let e : ZMod (2 * k + 1) × Fin 3 ≃ V := Fintype.equivOfCardEq hcard_eq
  exact ⟨SteinerTriple.map e (boseBlocks k), inferInstance⟩

/-- Bose's existence theorem on `Fin n`: every natural number `n` with `n % 6 = 3` admits a
Steiner triple design on `Fin n`. -/
theorem exists_isSteinerTriple_fin_of_mod_six_eq_three {n : ℕ} (hn : n % 6 = 3) :
    ∃ blocks : Finset (Finset (Fin n)), IsSteinerTriple blocks :=
  exists_isSteinerTriple_of_mod_six_eq_three (by simpa using hn)

/-- Non-vacuity `[Nontrivial]` witness for `SteinerTriple.boseBlocks`: at `k = 1` (order `9`),
`boseBlocks 1` is a Steiner triple design with `12` blocks. -/
theorem exists_nontrivial_boseBlocks :
    ∃ (k : ℕ), Nontrivial (ZMod (2 * k + 1) × Fin 3) ∧ IsSteinerTriple (boseBlocks k) ∧
      #(boseBlocks k) = 12 :=
  ⟨1, inferInstance, inferInstance, by rw [card_boseBlocks]⟩

/-- Non-tautology witness: no Steiner triple design exists on `Fin 6` (since `6 % 6 = 0` is not
admissible). -/
theorem not_exists_isSteinerTriple_fin_six :
    ¬ ∃ blocks : Finset (Finset (Fin 6)), IsSteinerTriple blocks := by
  rintro ⟨blocks, _⟩
  have hadm := isAdmissibleOrder_iff.mp (isAdmissibleOrder_card blocks)
  simp only [Fintype.card_fin] at hadm
  omega

end BoseBlocks

end SteinerTriple
