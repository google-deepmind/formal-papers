module

public import PaperLib.Combinatorics.OrigamiFlatFold.Basic
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Logic.Equiv.Fin.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Rev
import Mathlib.Tactic.Ring

/-!
# Postage-Stamp Grid Crease Patterns and Non-Crossing Flat Layerings

Combinatorial and geometric structure of flat-foldable mountain--valley assignments on an `m × n`
postage-stamp grid of equal square stamps: the grid crease graph, local Maekawa--Justin validity and
its `2 ^ (m * n - 1)` count, geometric non-crossing stamp layerings `(Fin m × Fin n) ≃ Fin (m * n)`,
global flip and transpose symmetries, automatic local Maekawa--Justin validity, and strip counts.

## Main declarations

- `StampCrease`, `stampCreaseEquivSum`, `card_stampCrease`, `stampVertexMV`.
- `IsLocallyMaekawaGrid`, `locallyMaekawaGridEquiv`, `card_isLocallyMaekawaGrid`,
  `hull_factored_grid_bound_eq`.
- `RespectsStampCreaseOrder`, `IsStampGridLayering`, `IsFoldableStampGrid`, `stampGridFoldCount`.
- `transposeCrease`, `transposeMV`, `transposeLayerEquiv`, `isStampGridLayering_flip_iff`,
  `isFoldableStampGrid_flip_iff`, `isStampGridLayering_transpose_iff`,
  `isFoldableStampGrid_transpose_iff`, `stampGridFoldCount_comm`.
- `isLocallyMaekawaGrid_of_isFoldableStampGrid`, `stampGridFoldCount_le`,
  `isFoldableStampGrid_one_mul`, `stampGridFoldCount_one_mul`, `stampGridFoldCount_mul_one`,
  `exists_isFoldableStampGrid_two_two`, `exists_not_isFoldableStampGrid_two_two`.
-/

@[expose] public section
namespace OrigamiFlatFold

/-! ### Section 1: Postage-stamp grid crease graph and local Maekawa count -/

/-- A crease of an `m × n` postage-stamp grid of equal square stamps: either a horizontal crease
between `(r, c)` and `(r + 1, c)` or a vertical crease between `(r, c)` and `(r, c + 1)`. -/
inductive StampCrease (m n : ℕ) : Type
  | horiz (r : Fin (m - 1)) (c : Fin n)
  | vert (r : Fin m) (c : Fin (n - 1))
  deriving DecidableEq, Repr

/-- Equivalence decomposing `StampCrease m n` into horizontal and vertical grid creases. -/
def stampCreaseEquivSum (m n : ℕ) :
    StampCrease m n ≃ (Fin (m - 1) × Fin n) ⊕ (Fin m × Fin (n - 1)) where
  toFun | .horiz r c => .inl (r, c) | .vert r c => .inr (r, c)
  invFun | .inl (r, c) => .horiz r c | .inr (r, c) => .vert r c
  left_inv e := by cases e <;> rfl
  right_inv x := by rcases x with ⟨r, c⟩ | ⟨r, c⟩ <;> rfl

@[simp, grind =] lemma stampCreaseEquivSum_horiz {m n : ℕ} (r : Fin (m - 1)) (c : Fin n) :
    stampCreaseEquivSum m n (.horiz r c) = .inl (r, c) := rfl

@[simp, grind =] lemma stampCreaseEquivSum_vert {m n : ℕ} (r : Fin m) (c : Fin (n - 1)) :
    stampCreaseEquivSum m n (.vert r c) = .inr (r, c) := rfl

@[simp, grind =] lemma stampCreaseEquivSum_symm_inl {m n : ℕ} (p : Fin (m - 1) × Fin n) :
    (stampCreaseEquivSum m n).symm (.inl p) = .horiz p.1 p.2 := rfl

@[simp, grind =] lemma stampCreaseEquivSum_symm_inr {m n : ℕ} (p : Fin m × Fin (n - 1)) :
    (stampCreaseEquivSum m n).symm (.inr p) = .vert p.1 p.2 := rfl

/-- Finite type instance on `StampCrease m n` transported from `stampCreaseEquivSum`. -/
instance instFintypeStampCrease (m n : ℕ) : Fintype (StampCrease m n) :=
  Fintype.ofEquiv _ (stampCreaseEquivSum m n).symm

/-- An `m × n` postage-stamp grid has `(m - 1) * n + m * (n - 1)` creases. -/
@[simp] theorem card_stampCrease (m n : ℕ) :
    Fintype.card (StampCrease m n) = (m - 1) * n + m * (n - 1) := by
  rw [Fintype.card_congr (stampCreaseEquivSum m n)]; simp

/-- The four creases incident to interior vertex `(r, c)` of an `m × n` stamp grid in cyclic order:
`0` left, `1` top, `2` right, `3` bottom. -/
def stampVertexMV {m n : ℕ} (f : MVAssignment (StampCrease m n))
    (r : Fin (m - 1)) (c : Fin (n - 1)) : MVAssignment (Fin 4)
  | ⟨0, _⟩ => f (.horiz r ⟨c.val, by omega⟩) | ⟨1, _⟩ => f (.vert ⟨r.val, by omega⟩ c)
  | ⟨2, _⟩ => f (.horiz r ⟨c.val + 1, by omega⟩) | ⟨3, _⟩ => f (.vert ⟨r.val + 1, by omega⟩ c)

@[simp, grind =] lemma stampVertexMV_zero {m n : ℕ} (f : MVAssignment (StampCrease m n))
    (r : Fin (m - 1)) (c : Fin (n - 1)) :
    stampVertexMV f r c 0 = f (.horiz r ⟨c.val, by omega⟩) := rfl

@[simp, grind =] lemma stampVertexMV_one {m n : ℕ} (f : MVAssignment (StampCrease m n))
    (r : Fin (m - 1)) (c : Fin (n - 1)) :
    stampVertexMV f r c 1 = f (.vert ⟨r.val, by omega⟩ c) := rfl

@[simp, grind =] lemma stampVertexMV_two {m n : ℕ} (f : MVAssignment (StampCrease m n))
    (r : Fin (m - 1)) (c : Fin (n - 1)) :
    stampVertexMV f r c 2 = f (.horiz r ⟨c.val + 1, by omega⟩) := rfl

@[simp, grind =] lemma stampVertexMV_three {m n : ℕ} (f : MVAssignment (StampCrease m n))
    (r : Fin (m - 1)) (c : Fin (n - 1)) :
    stampVertexMV f r c 3 = f (.vert ⟨r.val + 1, by omega⟩ c) := rfl

@[simp] lemma stampVertexMV_flip {m n : ℕ} (f : MVAssignment (StampCrease m n))
    (r : Fin (m - 1)) (c : Fin (n - 1)) :
    stampVertexMV f.flip r c = (stampVertexMV f r c).flip :=
  funext fun | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl | ⟨3, _⟩ => rfl

/-- An MV assignment on `StampCrease m n` is locally Maekawa on the grid if every interior degree-4
vertex `(r, c)` satisfies the Maekawa--Justin condition `M - V = ±2`. -/
def IsLocallyMaekawaGrid {m n : ℕ} (f : MVAssignment (StampCrease m n)) : Prop :=
  ∀ (r : Fin (m - 1)) (c : Fin (n - 1)), (stampVertexMV f r c).SatisfiesMaekawa

lemma isLocallyMaekawaGrid_def {m n : ℕ} (f : MVAssignment (StampCrease m n)) :
    IsLocallyMaekawaGrid f ↔
      ∀ (r : Fin (m - 1)) (c : Fin (n - 1)), (stampVertexMV f r c).SatisfiesMaekawa := Iff.rfl

@[grind =] lemma isLocallyMaekawaGrid_iff {m n : ℕ} (f : MVAssignment (StampCrease m n)) :
    IsLocallyMaekawaGrid f ↔
      ∀ (r : Fin (m - 1)) (c : Fin (n - 1)), (stampVertexMV f r c).SatisfiesMaekawa := Iff.rfl

/-- Decidability of `IsLocallyMaekawaGrid`. -/
instance instDecidablePredIsLocallyMaekawaGrid (m n : ℕ) :
    DecidablePred (IsLocallyMaekawaGrid (m := m) (n := n)) := fun f ↦ inferInstanceAs
  (Decidable (∀ (r : Fin (m - 1)) (c : Fin (n - 1)), (stampVertexMV f r c).SatisfiesMaekawa))

@[simp] lemma isLocallyMaekawaGrid_flip_iff {m n : ℕ} (f : MVAssignment (StampCrease m n)) :
    IsLocallyMaekawaGrid f.flip ↔ IsLocallyMaekawaGrid f := by simp [isLocallyMaekawaGrid_iff]

/-- Local Maekawa holds on `StampCrease m n` iff every non-top vertical crease is determined by the
vertical crease above it and the two incident horizontal creases via `fourthMaekawaSign`. -/
theorem isLocallyMaekawaGrid_iff_vert_succ {m n : ℕ} (f : MVAssignment (StampCrease m n)) :
    IsLocallyMaekawaGrid f ↔ ∀ (r : Fin (m - 1)) (c : Fin (n - 1)),
      f (.vert ⟨r.val + 1, by omega⟩ c) =
        MVAssignment.fourthMaekawaSign (f (.horiz r ⟨c.val, by omega⟩))
          (f (.vert ⟨r.val, by omega⟩ c)) (f (.horiz r ⟨c.val + 1, by omega⟩)) := by
  simp only [isLocallyMaekawaGrid_iff,
    MVAssignment.satisfiesMaekawa_fin_four_iff_eq_fourthMaekawaSign,
    stampVertexMV_zero, stampVertexMV_one, stampVertexMV_two, stampVertexMV_three]

end OrigamiFlatFold
end

public section
namespace OrigamiFlatFold

private def reconstructVert {m n : ℕ} (hm : 1 ≤ m)
    (g : MVAssignment ((Fin (m - 1) × Fin n) ⊕ Fin (n - 1))) :
    (r : ℕ) → (hr : r < m) → Fin (n - 1) → CreaseSign
  | 0, _, c => g (.inr c)
  | r + 1, hr, c =>
      MVAssignment.fourthMaekawaSign (g (.inl (⟨r, by omega⟩, ⟨c.val, by omega⟩)))
        (reconstructVert hm g r (by omega) c) (g (.inl (⟨r, by omega⟩, ⟨c.val + 1, by omega⟩)))

private def reconstructGridMV {m n : ℕ} (hm : 1 ≤ m)
    (g : MVAssignment ((Fin (m - 1) × Fin n) ⊕ Fin (n - 1))) : MVAssignment (StampCrease m n)
  | .horiz r c => g (.inl (r, c)) | .vert r c => reconstructVert hm g r.val r.isLt c

private lemma reconstructVert_eq_of_isLocallyMaekawaGrid {m n : ℕ} (hm : 1 ≤ m)
    {f : MVAssignment (StampCrease m n)} (hf : IsLocallyMaekawaGrid f) :
    ∀ (r : ℕ) (hr : r < m) (c : Fin (n - 1)),
      reconstructVert hm
        (Sum.elim (fun p ↦ f (.horiz p.1 p.2)) (fun c' ↦ f (.vert ⟨0, hm⟩ c'))) r hr c =
      f (.vert ⟨r, hr⟩ c)
  | 0, _, _ => rfl
  | r + 1, hr, c => by
      dsimp only [reconstructVert]
      rw [reconstructVert_eq_of_isLocallyMaekawaGrid hm hf r (by omega) c]
      exact ((isLocallyMaekawaGrid_iff_vert_succ f).mp hf ⟨r, by omega⟩ c).symm

/-- Explicit bijection between locally Maekawa MV assignments on an `m × n` stamp grid (`1 ≤ m`) and
unrestricted MV assignments on all horizontal creases plus top-row vertical creases. -/
def locallyMaekawaGridEquiv {m n : ℕ} (hm : 1 ≤ m) :
    Subtype (IsLocallyMaekawaGrid (m := m) (n := n)) ≃
      MVAssignment ((Fin (m - 1) × Fin n) ⊕ Fin (n - 1)) where
  toFun f := Sum.elim (fun p ↦ f.val (.horiz p.1 p.2)) (fun c ↦ f.val (.vert ⟨0, hm⟩ c))
  invFun g := ⟨reconstructGridMV hm g, (isLocallyMaekawaGrid_iff_vert_succ _).mpr fun _ _ ↦ rfl⟩
  left_inv f := Subtype.ext <| funext fun
    | .horiz _ _ => rfl | .vert r c => reconstructVert_eq_of_isLocallyMaekawaGrid hm f.property
        r.val r.isLt c
  right_inv g := funext fun
    | .inl ⟨r, c⟩ => by change g (.inl (r, c)) = g (.inl (r, c)); rfl
    | .inr c => by change g (.inr c) = g (.inr c); rfl

@[simp, grind =] lemma locallyMaekawaGridEquiv_apply_inl {m n : ℕ} (hm : 1 ≤ m)
    (f : Subtype (IsLocallyMaekawaGrid (m := m) (n := n))) (p : Fin (m - 1) × Fin n) :
    locallyMaekawaGridEquiv hm f (.inl p) = f.val (.horiz p.1 p.2) := by rfl

@[simp, grind =] lemma locallyMaekawaGridEquiv_apply_inr {m n : ℕ} (hm : 1 ≤ m)
    (f : Subtype (IsLocallyMaekawaGrid (m := m) (n := n))) (c : Fin (n - 1)) :
    locallyMaekawaGridEquiv hm f (.inr c) = f.val (.vert ⟨0, hm⟩ c) := by rfl

@[simp, grind =] lemma locallyMaekawaGridEquiv_symm_horiz {m n : ℕ} (hm : 1 ≤ m)
    (g : MVAssignment ((Fin (m - 1) × Fin n) ⊕ Fin (n - 1))) (r : Fin (m - 1)) (c : Fin n) :
    ((locallyMaekawaGridEquiv hm).symm g).val (.horiz r c) = g (.inl (r, c)) := by rfl

@[simp, grind =] lemma locallyMaekawaGridEquiv_symm_vert_zero {m n : ℕ} (hm : 1 ≤ m)
    (g : MVAssignment ((Fin (m - 1) × Fin n) ⊕ Fin (n - 1))) (c : Fin (n - 1)) :
    ((locallyMaekawaGridEquiv hm).symm g).val (.vert ⟨0, hm⟩ c) = g (.inr c) := by rfl

@[simp, grind =] lemma locallyMaekawaGridEquiv_symm_vert_succ {m n : ℕ} (hm : 1 ≤ m)
    (g : MVAssignment ((Fin (m - 1) × Fin n) ⊕ Fin (n - 1)))
    (r : Fin (m - 1)) (c : Fin (n - 1)) :
    ((locallyMaekawaGridEquiv hm).symm g).val (.vert ⟨r.val + 1, by omega⟩ c) =
      MVAssignment.fourthMaekawaSign (g (.inl (r, ⟨c.val, by omega⟩)))
        (((locallyMaekawaGridEquiv hm).symm g).val (.vert ⟨r.val, by omega⟩ c))
        (g (.inl (r, ⟨c.val + 1, by omega⟩))) := by rfl

end OrigamiFlatFold
end

@[expose] public section
namespace OrigamiFlatFold

/-- For `1 ≤ m` and `1 ≤ n`, the number of locally Maekawa MV assignments on an `m × n`
postage-stamp grid is `2 ^ (m * n - 1)`. -/
theorem card_isLocallyMaekawaGrid {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    (Finset.univ.filter (IsLocallyMaekawaGrid (m := m) (n := n))).card = 2 ^ (m * n - 1) := by
  rw [← Fintype.card_subtype, Fintype.card_congr (locallyMaekawaGridEquiv hm), Fintype.card_fun,
    CreaseSign.card_eq_two, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
    Fintype.card_fin]
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  congr 1; simp [Nat.add_mul, Nat.mul_add]; omega

/-- Hull's factored Maekawa grid upper-bound expression `8 * 4 ^ (m - 2) * 4 ^ (n - 2) *
2 ^ ((m - 2) * (n - 2))` equals `2 ^ (m * n - 1)` for `2 ≤ m` and `2 ≤ n`. -/
theorem hull_factored_grid_bound_eq {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) :
    8 * 4 ^ (m - 2) * 4 ^ (n - 2) * 2 ^ ((m - 2) * (n - 2)) = 2 ^ (m * n - 1) := by
  obtain ⟨a, rfl⟩ : ∃ a, m = a + 2 := ⟨m - 2, by omega⟩
  obtain ⟨b, rfl⟩ : ∃ b, n = b + 2 := ⟨n - 2, by omega⟩
  rw [show (8 : ℕ) = 2 ^ 3 by norm_num, show (4 : ℕ) = 2 ^ 2 by norm_num]
  simp only [Nat.add_sub_cancel, ← pow_mul, ← pow_add]
  congr 1; have : 3 + 2 * a + 2 * b + a * b + 1 = (a + 2) * (b + 2) := by ring
  omega

/-! ### Section 2: Purely geometric non-crossing flat-folded stamp layerings -/

/-- A linear ordering `σ : (Fin m × Fin n) ≃ Fin (m * n)` of the `m × n` stamps respects the MV
assignment `f` if along every horizontal and vertical crease, the relative vertical stacking order
of the two adjacent stamps matches the checkerboard-alternating crease sign `(-1) ^ (r + c) * f`. -/
def RespectsStampCreaseOrder {m n : ℕ} (f : MVAssignment (StampCrease m n))
    (σ : (Fin m × Fin n) ≃ Fin (m * n)) : Prop :=
  (∀ (r : Fin (m - 1)) (c : Fin n), (-1 : ℤ) ^ (r.val + c.val) * (f (.horiz r c)).toInt = 1 ↔
    σ (⟨r.val, by omega⟩, c) < σ (⟨r.val + 1, by omega⟩, c)) ∧
  (∀ (r : Fin m) (c : Fin (n - 1)), (-1 : ℤ) ^ (r.val + c.val) * (f (.vert r c)).toInt = 1 ↔
    σ (r, ⟨c.val, by omega⟩) < σ (r, ⟨c.val + 1, by omega⟩))

lemma respectsStampCreaseOrder_def {m n : ℕ} (f : MVAssignment (StampCrease m n))
    (σ : (Fin m × Fin n) ≃ Fin (m * n)) :
    RespectsStampCreaseOrder f σ ↔
      (∀ (r : Fin (m - 1)) (c : Fin n), (-1 : ℤ) ^ (r.val + c.val) * (f (.horiz r c)).toInt = 1 ↔
        σ (⟨r.val, by omega⟩, c) < σ (⟨r.val + 1, by omega⟩, c)) ∧
      (∀ (r : Fin m) (c : Fin (n - 1)), (-1 : ℤ) ^ (r.val + c.val) * (f (.vert r c)).toInt = 1 ↔
        σ (r, ⟨c.val, by omega⟩) < σ (r, ⟨c.val + 1, by omega⟩)) := Iff.rfl

@[grind =] lemma respectsStampCreaseOrder_iff {m n : ℕ} (f : MVAssignment (StampCrease m n))
    (σ : (Fin m × Fin n) ≃ Fin (m * n)) :
    RespectsStampCreaseOrder f σ ↔
      (∀ (r : Fin (m - 1)) (c : Fin n), (-1 : ℤ) ^ (r.val + c.val) * (f (.horiz r c)).toInt = 1 ↔
        σ (⟨r.val, by omega⟩, c) < σ (⟨r.val + 1, by omega⟩, c)) ∧
      (∀ (r : Fin m) (c : Fin (n - 1)), (-1 : ℤ) ^ (r.val + c.val) * (f (.vert r c)).toInt = 1 ↔
        σ (r, ⟨c.val, by omega⟩) < σ (r, ⟨c.val + 1, by omega⟩)) := Iff.rfl

/-- Decidability of `RespectsStampCreaseOrder`. -/
instance instDecidableRespectsStampCreaseOrder {m n : ℕ} (f : MVAssignment (StampCrease m n))
    (σ : (Fin m × Fin n) ≃ Fin (m * n)) : Decidable (RespectsStampCreaseOrder f σ) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- Horizontal crease order characterization extracted from `RespectsStampCreaseOrder`. -/
theorem RespectsStampCreaseOrder.horiz_lt_iff {m n : ℕ} {f : MVAssignment (StampCrease m n)}
    {σ : (Fin m × Fin n) ≃ Fin (m * n)} (h : RespectsStampCreaseOrder f σ)
    (r : Fin (m - 1)) (c : Fin n) :
    (-1 : ℤ) ^ (r.val + c.val) * (f (.horiz r c)).toInt = 1 ↔
      σ (⟨r.val, by omega⟩, c) < σ (⟨r.val + 1, by omega⟩, c) := h.1 r c

/-- Vertical crease order characterization extracted from `RespectsStampCreaseOrder`. -/
theorem RespectsStampCreaseOrder.vert_lt_iff {m n : ℕ} {f : MVAssignment (StampCrease m n)}
    {σ : (Fin m × Fin n) ≃ Fin (m * n)} (h : RespectsStampCreaseOrder f σ)
    (r : Fin m) (c : Fin (n - 1)) :
    (-1 : ℤ) ^ (r.val + c.val) * (f (.vert r c)).toInt = 1 ↔
      σ (r, ⟨c.val, by omega⟩) < σ (r, ⟨c.val + 1, by omega⟩) := h.2 r c

/-- A linear ordering `σ : (Fin m × Fin n) ≃ Fin (m * n)` is a non-crossing flat-folded stamp grid
layering for `f` if it respects `f` on every crease and no two creases sharing a folded horizontal
edge (`r₁ % 2 = r₂ % 2`) or a folded vertical edge (`c₁ % 2 = c₂ % 2`) have crossing intervals. -/
def IsStampGridLayering {m n : ℕ} (f : MVAssignment (StampCrease m n))
    (σ : (Fin m × Fin n) ≃ Fin (m * n)) : Prop :=
  RespectsStampCreaseOrder f σ ∧
  (∀ (r₁ r₂ : Fin (m - 1)) (c₁ c₂ : Fin n), r₁.val % 2 = r₂.val % 2 →
    ¬ IntervalsCross (σ (⟨r₁.val, by omega⟩, c₁)) (σ (⟨r₁.val + 1, by omega⟩, c₁))
      (σ (⟨r₂.val, by omega⟩, c₂)) (σ (⟨r₂.val + 1, by omega⟩, c₂))) ∧
  (∀ (r₁ r₂ : Fin m) (c₁ c₂ : Fin (n - 1)), c₁.val % 2 = c₂.val % 2 →
    ¬ IntervalsCross (σ (r₁, ⟨c₁.val, by omega⟩)) (σ (r₁, ⟨c₁.val + 1, by omega⟩))
      (σ (r₂, ⟨c₂.val, by omega⟩)) (σ (r₂, ⟨c₂.val + 1, by omega⟩)))

lemma isStampGridLayering_def {m n : ℕ} (f : MVAssignment (StampCrease m n))
    (σ : (Fin m × Fin n) ≃ Fin (m * n)) :
    IsStampGridLayering f σ ↔ RespectsStampCreaseOrder f σ ∧
      (∀ (r₁ r₂ : Fin (m - 1)) (c₁ c₂ : Fin n), r₁.val % 2 = r₂.val % 2 →
        ¬ IntervalsCross (σ (⟨r₁.val, by omega⟩, c₁)) (σ (⟨r₁.val + 1, by omega⟩, c₁))
          (σ (⟨r₂.val, by omega⟩, c₂)) (σ (⟨r₂.val + 1, by omega⟩, c₂))) ∧
      (∀ (r₁ r₂ : Fin m) (c₁ c₂ : Fin (n - 1)), c₁.val % 2 = c₂.val % 2 →
        ¬ IntervalsCross (σ (r₁, ⟨c₁.val, by omega⟩)) (σ (r₁, ⟨c₁.val + 1, by omega⟩))
          (σ (r₂, ⟨c₂.val, by omega⟩)) (σ (r₂, ⟨c₂.val + 1, by omega⟩))) := Iff.rfl

@[grind =] lemma isStampGridLayering_iff {m n : ℕ} (f : MVAssignment (StampCrease m n))
    (σ : (Fin m × Fin n) ≃ Fin (m * n)) :
    IsStampGridLayering f σ ↔ RespectsStampCreaseOrder f σ ∧
      (∀ (r₁ r₂ : Fin (m - 1)) (c₁ c₂ : Fin n), r₁.val % 2 = r₂.val % 2 →
        ¬ IntervalsCross (σ (⟨r₁.val, by omega⟩, c₁)) (σ (⟨r₁.val + 1, by omega⟩, c₁))
          (σ (⟨r₂.val, by omega⟩, c₂)) (σ (⟨r₂.val + 1, by omega⟩, c₂))) ∧
      (∀ (r₁ r₂ : Fin m) (c₁ c₂ : Fin (n - 1)), c₁.val % 2 = c₂.val % 2 →
        ¬ IntervalsCross (σ (r₁, ⟨c₁.val, by omega⟩)) (σ (r₁, ⟨c₁.val + 1, by omega⟩))
          (σ (r₂, ⟨c₂.val, by omega⟩)) (σ (r₂, ⟨c₂.val + 1, by omega⟩))) := Iff.rfl

/-- Decidability of `IsStampGridLayering`. -/
instance instDecidableIsStampGridLayering {m n : ℕ} (f : MVAssignment (StampCrease m n))
    (σ : (Fin m × Fin n) ≃ Fin (m * n)) : Decidable (IsStampGridLayering f σ) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

/-- Extracts `RespectsStampCreaseOrder f σ` from `IsStampGridLayering f σ`. -/
theorem IsStampGridLayering.respectsStampCreaseOrder {m n : ℕ}
    {f : MVAssignment (StampCrease m n)} {σ : (Fin m × Fin n) ≃ Fin (m * n)}
    (h : IsStampGridLayering f σ) : RespectsStampCreaseOrder f σ := h.1

/-- Horizontal crease order characterization extracted from `IsStampGridLayering`. -/
theorem IsStampGridLayering.horiz_lt_iff {m n : ℕ} {f : MVAssignment (StampCrease m n)}
    {σ : (Fin m × Fin n) ≃ Fin (m * n)} (h : IsStampGridLayering f σ)
    (r : Fin (m - 1)) (c : Fin n) :
    (-1 : ℤ) ^ (r.val + c.val) * (f (.horiz r c)).toInt = 1 ↔
      σ (⟨r.val, by omega⟩, c) < σ (⟨r.val + 1, by omega⟩, c) := h.1.1 r c

/-- Vertical crease order characterization extracted from `IsStampGridLayering`. -/
theorem IsStampGridLayering.vert_lt_iff {m n : ℕ} {f : MVAssignment (StampCrease m n)}
    {σ : (Fin m × Fin n) ≃ Fin (m * n)} (h : IsStampGridLayering f σ)
    (r : Fin m) (c : Fin (n - 1)) :
    (-1 : ℤ) ^ (r.val + c.val) * (f (.vert r c)).toInt = 1 ↔
      σ (r, ⟨c.val, by omega⟩) < σ (r, ⟨c.val + 1, by omega⟩) := h.1.2 r c

/-- Horizontal-edge non-crossing condition extracted from `IsStampGridLayering`. -/
theorem IsStampGridLayering.not_intervalsCross_horiz {m n : ℕ}
    {f : MVAssignment (StampCrease m n)} {σ : (Fin m × Fin n) ≃ Fin (m * n)}
    (h : IsStampGridLayering f σ) (r₁ r₂ : Fin (m - 1)) (c₁ c₂ : Fin n) (hr : r₁.val % 2 =
        r₂.val % 2) :
    ¬ IntervalsCross (σ (⟨r₁.val, by omega⟩, c₁)) (σ (⟨r₁.val + 1, by omega⟩, c₁))
      (σ (⟨r₂.val, by omega⟩, c₂)) (σ (⟨r₂.val + 1, by omega⟩, c₂)) := h.2.1 r₁ r₂ c₁ c₂ hr

/-- Vertical-edge non-crossing condition extracted from `IsStampGridLayering`. -/
theorem IsStampGridLayering.not_intervalsCross_vert {m n : ℕ}
    {f : MVAssignment (StampCrease m n)} {σ : (Fin m × Fin n) ≃ Fin (m * n)}
    (h : IsStampGridLayering f σ) (r₁ r₂ : Fin m) (c₁ c₂ : Fin (n - 1)) (hc : c₁.val % 2 =
        c₂.val % 2) :
    ¬ IntervalsCross (σ (r₁, ⟨c₁.val, by omega⟩)) (σ (r₁, ⟨c₁.val + 1, by omega⟩))
      (σ (r₂, ⟨c₂.val, by omega⟩)) (σ (r₂, ⟨c₂.val + 1, by omega⟩)) := h.2.2 r₁ r₂ c₁ c₂ hc

/-- Constructor assembling `IsStampGridLayering f σ` from its four geometric clauses. -/
theorem IsStampGridLayering.mk_of_conditions {m n : ℕ}
    {f : MVAssignment (StampCrease m n)} {σ : (Fin m × Fin n) ≃ Fin (m * n)}
    (hhoriz : ∀ (r : Fin (m - 1)) (c : Fin n),
      (-1 : ℤ) ^ (r.val + c.val) * (f (.horiz r c)).toInt = 1 ↔
        σ (⟨r.val, by omega⟩, c) < σ (⟨r.val + 1, by omega⟩, c))
    (hvert : ∀ (r : Fin m) (c : Fin (n - 1)),
      (-1 : ℤ) ^ (r.val + c.val) * (f (.vert r c)).toInt = 1 ↔
        σ (r, ⟨c.val, by omega⟩) < σ (r, ⟨c.val + 1, by omega⟩))
    (hnc_horiz : ∀ (r₁ r₂ : Fin (m - 1)) (c₁ c₂ : Fin n), r₁.val % 2 = r₂.val % 2 →
      ¬ IntervalsCross (σ (⟨r₁.val, by omega⟩, c₁)) (σ (⟨r₁.val + 1, by omega⟩, c₁))
        (σ (⟨r₂.val, by omega⟩, c₂)) (σ (⟨r₂.val + 1, by omega⟩, c₂)))
    (hnc_vert : ∀ (r₁ r₂ : Fin m) (c₁ c₂ : Fin (n - 1)), c₁.val % 2 = c₂.val % 2 →
      ¬ IntervalsCross (σ (r₁, ⟨c₁.val, by omega⟩)) (σ (r₁, ⟨c₁.val + 1, by omega⟩))
        (σ (r₂, ⟨c₂.val, by omega⟩)) (σ (r₂, ⟨c₂.val + 1, by omega⟩))) :
    IsStampGridLayering f σ := ⟨⟨hhoriz, hvert⟩, hnc_horiz, hnc_vert⟩

/-- An MV assignment on `StampCrease m n` is globally flat-foldable as a stamp grid if it admits at
least one non-crossing stamp grid layering `σ : (Fin m × Fin n) ≃ Fin (m * n)`. -/
def IsFoldableStampGrid {m n : ℕ} (f : MVAssignment (StampCrease m n)) : Prop :=
  ∃ σ : (Fin m × Fin n) ≃ Fin (m * n), IsStampGridLayering f σ

lemma isFoldableStampGrid_def {m n : ℕ} (f : MVAssignment (StampCrease m n)) :
    IsFoldableStampGrid f ↔ ∃ σ : (Fin m × Fin n) ≃ Fin (m * n), IsStampGridLayering f σ := Iff.rfl

@[grind =] lemma isFoldableStampGrid_iff {m n : ℕ} (f : MVAssignment (StampCrease m n)) :
    IsFoldableStampGrid f ↔ ∃ σ : (Fin m × Fin n) ≃ Fin (m * n), IsStampGridLayering f σ := Iff.rfl

/-- Decidability of `IsFoldableStampGrid`. -/
instance instDecidablePredIsFoldableStampGrid (m n : ℕ) :
    DecidablePred (IsFoldableStampGrid (m := m) (n := n)) := fun f ↦ inferInstanceAs
  (Decidable (∃ σ : (Fin m × Fin n) ≃ Fin (m * n), IsStampGridLayering f σ))

/-- The number of globally flat-foldable MV assignments on an `m × n` postage-stamp grid. -/
noncomputable def stampGridFoldCount (m n : ℕ) : ℕ := by
  classical exact (Finset.univ.filter (IsFoldableStampGrid (m := m) (n := n))).card

lemma stampGridFoldCount_def (m n : ℕ) :
    stampGridFoldCount m n = (Finset.univ.filter (IsFoldableStampGrid (m := m) (n := n))).card := by
  unfold stampGridFoldCount; congr

/-! ### Section 3: Symmetries of stamp grid layerings -/

private lemma neg_one_pow_mul_toInt_eq_neg_one_or_one (k : ℕ) (s : CreaseSign) :
    (-1 : ℤ) ^ k * s.toInt = 1 ∨ (-1 : ℤ) ^ k * s.toInt = -1 := by
  rcases Nat.even_or_odd k with hk | hk <;> cases s <;> simp [hk.neg_one_pow]

private lemma neg_one_pow_mul_toInt_flip_iff {N : ℕ} (k : ℕ) (s : CreaseSign)
    {x y : Fin N} (hne : x ≠ y) :
    ((-1 : ℤ) ^ k * s.flip.toInt = 1 ↔ y < x) ↔ ((-1 : ℤ) ^ k * s.toInt = 1 ↔ x < y) := by
  rw [CreaseSign.toInt_flip, mul_neg,
    show (y < x ↔ ¬ x < y) from ⟨not_lt_of_gt, fun h ↦ lt_of_le_of_ne (le_of_not_gt h) hne.symm⟩]
  rcases neg_one_pow_mul_toInt_eq_neg_one_or_one k s with h1 | hm1 <;> [rw [h1]; rw [hm1]] <;> tauto

private lemma strictAnti_rev (N : ℕ) : StrictAnti (Fin.rev : Fin N → Fin N) :=
  fun _ _ h ↦ Fin.rev_lt_rev.mpr h

/-- Reversing all crease signs (`f.flip`) corresponds to reversing the vertical stacking order
(`σ.trans Fin.revPerm`). -/
@[simp] theorem respectsStampCreaseOrder_flip_iff {m n : ℕ} (f : MVAssignment (StampCrease m n))
    (σ : (Fin m × Fin n) ≃ Fin (m * n)) :
    RespectsStampCreaseOrder f.flip (σ.trans Fin.revPerm) ↔ RespectsStampCreaseOrder f σ := by
  simp only [respectsStampCreaseOrder_iff, MVAssignment.flip_apply, Equiv.trans_apply,
    Fin.revPerm_apply, Fin.rev_lt_rev]
  refine and_congr (forall₂_congr fun r c ↦ neg_one_pow_mul_toInt_flip_iff _ _ fun h ↦ ?_)
    (forall₂_congr fun r c ↦ neg_one_pow_mul_toInt_flip_iff _ _ fun h ↦ ?_)
  · have := Fin.mk.inj (Prod.mk.inj (σ.injective h)).1; omega
  · have := Fin.mk.inj (Prod.mk.inj (σ.injective h)).2; omega

/-- Global crease-flip symmetry of `IsStampGridLayering`: `f.flip` with reversed stacking order
`σ.trans Fin.revPerm` is a valid layering iff `f` with `σ` is. -/
@[simp] theorem isStampGridLayering_flip_iff {m n : ℕ} (f : MVAssignment (StampCrease m n))
    (σ : (Fin m × Fin n) ≃ Fin (m * n)) :
    IsStampGridLayering f.flip (σ.trans Fin.revPerm) ↔ IsStampGridLayering f σ := by
  simp only [isStampGridLayering_iff, respectsStampCreaseOrder_flip_iff, Equiv.trans_apply,
    Fin.revPerm_apply, intervalsCross_anti_iff (strictAnti_rev (m * n))]

/-- Global crease-flip invariance of `IsFoldableStampGrid`. -/
@[simp] theorem isFoldableStampGrid_flip_iff {m n : ℕ} (f : MVAssignment (StampCrease m n)) :
    IsFoldableStampGrid f.flip ↔ IsFoldableStampGrid f :=
  ⟨fun ⟨σ, hσ⟩ ↦ ⟨σ.trans Fin.revPerm, (isStampGridLayering_flip_iff f (σ.trans Fin.revPerm)).mp <|
      by rwa [show (σ.trans Fin.revPerm).trans Fin.revPerm = σ by ext x; simp]⟩,
    fun ⟨σ, hσ⟩ ↦ ⟨σ.trans Fin.revPerm, (isStampGridLayering_flip_iff f σ).mpr hσ⟩⟩

/-- Grid transpose equivalence swapping rows and columns between `StampCrease n m` and
`StampCrease m n`. -/
def transposeCrease (m n : ℕ) : StampCrease n m ≃ StampCrease m n where
  toFun | .horiz r c => .vert c r | .vert r c => .horiz c r
  invFun | .horiz r c => .vert c r | .vert r c => .horiz c r
  left_inv e := by cases e <;> rfl
  right_inv e := by cases e <;> rfl

@[simp, grind =] lemma transposeCrease_horiz {m n : ℕ} (r : Fin (n - 1)) (c : Fin m) :
    transposeCrease m n (.horiz r c) = .vert c r := rfl

@[simp, grind =] lemma transposeCrease_vert {m n : ℕ} (r : Fin n) (c : Fin (m - 1)) :
    transposeCrease m n (.vert r c) = .horiz c r := rfl

@[simp, grind =] lemma transposeCrease_symm (m n : ℕ) :
    (transposeCrease m n).symm = transposeCrease n m := by ext e; cases e <;> rfl

@[simp] lemma transposeCrease_transposeCrease {m n : ℕ} (e : StampCrease n m) :
    transposeCrease n m (transposeCrease m n e) = e := by cases e <;> rfl

/-- Equivalence of MV assignments induced by grid transposition (`m × n ↔ n × m`). -/
def transposeMV (m n : ℕ) : MVAssignment (StampCrease m n) ≃ MVAssignment (StampCrease n m) where
  toFun f e := f (transposeCrease m n e)
  invFun g e := g (transposeCrease n m e)
  left_inv f := funext fun e ↦ congrArg f (transposeCrease_transposeCrease e)
  right_inv g := funext fun e ↦ congrArg g (transposeCrease_transposeCrease e)

@[simp, grind =] lemma transposeMV_apply {m n : ℕ} (f : MVAssignment (StampCrease m n))
    (e : StampCrease n m) : transposeMV m n f e = f (transposeCrease m n e) := rfl

@[simp, grind =] lemma transposeMV_symm (m n : ℕ) :
    (transposeMV m n).symm = transposeMV n m := by ext f e; rfl

@[simp] lemma transposeMV_transposeMV {m n : ℕ} (f : MVAssignment (StampCrease m n)) :
    transposeMV n m (transposeMV m n f) = f := (transposeMV m n).symm_apply_apply f

/-- Order-preserving index cast `(Fin m × Fin n ≃ Fin (m * n)) ≃ (Fin n × Fin m ≃ Fin (n * m))`. -/
def transposeLayerEquiv (m n : ℕ) :
    ((Fin m × Fin n) ≃ Fin (m * n)) ≃ ((Fin n × Fin m) ≃ Fin (n * m)) where
  toFun σ := (Equiv.prodComm (Fin n) (Fin m)).trans (σ.trans (finCongr (Nat.mul_comm m n)))
  invFun τ := (Equiv.prodComm (Fin m) (Fin n)).trans (τ.trans (finCongr (Nat.mul_comm n m)))
  left_inv σ := by ext ⟨r, c⟩; simp
  right_inv τ := by ext ⟨r, c⟩; simp

@[simp, grind =] lemma transposeLayerEquiv_apply {m n : ℕ}
    (σ : (Fin m × Fin n) ≃ Fin (m * n)) (r : Fin n) (c : Fin m) :
    transposeLayerEquiv m n σ (r, c) = finCongr (Nat.mul_comm m n) (σ (c, r)) := rfl

@[simp, grind =] lemma transposeLayerEquiv_symm {m n : ℕ} :
    (transposeLayerEquiv m n).symm = transposeLayerEquiv n m := by ext τ ⟨r, c⟩; rfl

private lemma strictMono_finCongr {a b : ℕ} (h : a = b) : StrictMono (finCongr h) :=
  fun _ _ hlt ↦ hlt

/-- Transpose symmetry of `IsStampGridLayering` between `m × n` and `n × m`. -/
@[simp] theorem isStampGridLayering_transpose_iff {m n : ℕ}
    (f : MVAssignment (StampCrease m n)) (σ : (Fin m × Fin n) ≃ Fin (m * n)) :
    IsStampGridLayering (transposeMV m n f) (transposeLayerEquiv m n σ) ↔
      IsStampGridLayering f σ := by
  have hmono := strictMono_finCongr (Nat.mul_comm m n)
  simp only [isStampGridLayering_iff, respectsStampCreaseOrder_iff, transposeMV_apply,
    transposeCrease_horiz, transposeCrease_vert, transposeLayerEquiv_apply, hmono.lt_iff_lt,
    intervalsCross_map_iff hmono]
  refine and_congr ?_ ?_
  · rw [and_comm]; exact and_congr
      ⟨fun h r c ↦ by rw [Nat.add_comm]; exact h c r,
       fun h r c ↦ by rw [Nat.add_comm]; exact h c r⟩
      ⟨fun h r c ↦ by rw [Nat.add_comm]; exact h c r,
       fun h r c ↦ by rw [Nat.add_comm]; exact h c r⟩
  · rw [and_comm]; exact and_congr
      ⟨fun h r₁ r₂ c₁ c₂ hc ↦ h c₁ c₂ r₁ r₂ hc, fun h r₁ r₂ c₁ c₂ hr ↦ h c₁ c₂ r₁ r₂ hr⟩
      ⟨fun h r₁ r₂ c₁ c₂ hr ↦ h c₁ c₂ r₁ r₂ hr, fun h r₁ r₂ c₁ c₂ hc ↦ h c₁ c₂ r₁ r₂ hc⟩

/-- Transpose symmetry of `IsFoldableStampGrid` between `m × n` and `n × m`. -/
@[simp] theorem isFoldableStampGrid_transpose_iff {m n : ℕ}
    (f : MVAssignment (StampCrease m n)) :
    IsFoldableStampGrid (transposeMV m n f) ↔ IsFoldableStampGrid f :=
  (transposeLayerEquiv m n).exists_congr_right.symm.trans
    (exists_congr fun σ ↦ isStampGridLayering_transpose_iff f σ)

/-- The number of globally flat-foldable stamp grid MV assignments is symmetric in `m` and `n`. -/
theorem stampGridFoldCount_comm (m n : ℕ) :
    stampGridFoldCount m n = stampGridFoldCount n m := by
  rw [stampGridFoldCount_def, stampGridFoldCount_def, ← Fintype.card_subtype,
    ← Fintype.card_subtype]
  exact Fintype.card_congr
    ((transposeMV m n).subtypeEquiv fun f ↦ (isFoldableStampGrid_transpose_iff f).symm)

/-! ### Section 4: Automatic local Maekawa--Justin validity and grid upper bound -/

private lemma cmpSign_spec {N : ℕ} (k : ℕ) (s : CreaseSign) {x y : Fin N}
    (h : (-1 : ℤ) ^ k * s.toInt = 1 ↔ x < y) :
    (-1 : ℤ) ^ k * s.toInt = if x.val < y.val then 1 else -1 := by
  split_ifs with hlt
  · exact h.mpr hlt
  · exact (neg_one_pow_mul_toInt_eq_neg_one_or_one k s).elim (fun h1 ↦ absurd (h.mp h1) hlt) id

private lemma intervalsCross_of_chain {a b c d : ℕ} (h1 : a < b) (h2 : b < c) (h3 : c < d) :
    IntervalsCross a c b d := by rw [intervalsCross_iff]; omega

private lemma gt_of_not_lt_ne {x y : ℕ} (h : ¬ x < y) (hne : x ≠ y) : y < x :=
  lt_of_le_of_ne (Nat.not_lt.mp h) hne.symm

private lemma prod_four_cmpSign_eq_neg_one {a b d e : ℕ}
    (hab : a ≠ b) (had : a ≠ d) (hae : a ≠ e) (hbd : b ≠ d) (hbe : b ≠ e) (hde : d ≠ e)
    (h1 : ¬ IntervalsCross a d b e) (h2 : ¬ IntervalsCross a b d e) :
    (if a < d then (1 : ℤ) else -1) * (if a < b then 1 else -1) *
      (if b < e then 1 else -1) * (if d < e then 1 else -1) = -1 := by
  have c1R : ∀ {p q r s : ℕ}, IntervalsCross p q r s → IntervalsCross p q s r :=
    fun h ↦ (intervalsCross_comm_right _ _ _ _).mpr h
  have c1L : ∀ {p q r s : ℕ}, IntervalsCross p q r s → IntervalsCross q p r s :=
    fun h ↦ (intervalsCross_comm_left _ _ _ _).mpr h
  by_cases had_lt : a < d <;> by_cases hab_lt : a < b <;>
    by_cases hbe_lt : b < e <;> by_cases hde_lt : d < e <;>
    simp only [had_lt, hab_lt, hbe_lt, hde_lt, ↓reduceIte] <;> try decide
  · exact ((lt_or_gt_of_ne hbd).elim
      (fun h ↦ h1 (intervalsCross_of_chain hab_lt h hde_lt))
      (fun h ↦ h2 (intervalsCross_of_chain had_lt h hbe_lt))).elim
  · have hed := gt_of_not_lt_ne hde_lt hde; have heb := gt_of_not_lt_ne hbe_lt hbe
    exact ((lt_or_gt_of_ne hae).elim
      (fun q ↦ (lt_or_gt_of_ne hbd).elim (fun p ↦ h2 (c1R (intervalsCross_of_chain q heb p)))
        (fun p ↦ h1 (c1R (intervalsCross_of_chain q hed p))))
      (fun q ↦ (lt_or_gt_of_ne hbd).elim
        (fun p ↦ h1 (intervalsCross_symm (c1L (intervalsCross_of_chain q hab_lt p))))
        (fun p ↦ h2 (intervalsCross_symm (c1L (intervalsCross_of_chain q had_lt p)))))).elim
  · exact ((lt_or_gt_of_ne hae).elim
      (fun p ↦ h1 (intervalsCross_symm (intervalsCross_of_chain (gt_of_not_lt_ne hab_lt hab) p
        (gt_of_not_lt_ne hde_lt hde))))
      (fun p ↦ h2 (c1L (c1R (intervalsCross_of_chain hbe_lt p had_lt))))).elim
  · exact (not_lt_of_gt hde_lt (((gt_of_not_lt_ne hbe_lt hbe).trans
      (gt_of_not_lt_ne hab_lt hab)).trans had_lt)).elim
  · exact (not_lt_of_gt hbe_lt (((gt_of_not_lt_ne hde_lt hde).trans
      (gt_of_not_lt_ne had_lt had)).trans hab_lt)).elim
  · exact ((lt_or_gt_of_ne hae).elim
      (fun p ↦ h2 (intervalsCross_symm (intervalsCross_of_chain (gt_of_not_lt_ne had_lt had) p
        (gt_of_not_lt_ne hbe_lt hbe))))
      (fun p ↦ h1 (c1L (c1R (intervalsCross_of_chain hde_lt p hab_lt))))).elim
  · have hda := gt_of_not_lt_ne had_lt had; have hba := gt_of_not_lt_ne hab_lt hab
    exact ((lt_or_gt_of_ne hae).elim
      (fun q ↦ (lt_or_gt_of_ne hbd).elim (fun p ↦ h2 (c1L (intervalsCross_of_chain p hda q)))
        (fun p ↦ h1 (c1L (intervalsCross_of_chain p hba q))))
      (fun q ↦ (lt_or_gt_of_ne hbd).elim
        (fun p ↦ h1 (intervalsCross_symm (c1R (intervalsCross_of_chain p hde_lt q))))
        (fun p ↦ h2 (intervalsCross_symm (c1R (intervalsCross_of_chain p hbe_lt q)))))).elim
  · exact ((lt_or_gt_of_ne hbd).elim
      (fun p ↦ h2 (intervalsCross_symm (c1L (c1R (intervalsCross_of_chain
        (gt_of_not_lt_ne hbe_lt hbe) p (gt_of_not_lt_ne had_lt had))))))
      (fun p ↦ h1 (intervalsCross_symm (c1L (c1R (intervalsCross_of_chain
        (gt_of_not_lt_ne hde_lt hde) p (gt_of_not_lt_ne hab_lt hab))))))).elim

private lemma prod_neg_one_pow_four (r c : ℕ) (s₀ s₁ s₂ s₃ : ℤ) :
    ((-1 : ℤ) ^ (r + c) * s₀) * ((-1 : ℤ) ^ (r + c) * s₁) *
      ((-1 : ℤ) ^ (r + (c + 1)) * s₂) * ((-1 : ℤ) ^ (r + 1 + c) * s₃) =
      s₀ * s₁ * s₂ * s₃ := by
  have hev : Even ((r + c) + (r + c) + (r + (c + 1)) + (r + 1 + c)) := ⟨2 * r + 2 * c + 1, by ring⟩
  rw [show ((-1 : ℤ) ^ (r + c) * s₀) * ((-1 : ℤ) ^ (r + c) * s₁) *
        ((-1 : ℤ) ^ (r + (c + 1)) * s₂) * ((-1 : ℤ) ^ (r + 1 + c) * s₃) =
      (-1 : ℤ) ^ ((r + c) + (r + c) + (r + (c + 1)) + (r + 1 + c)) *
        (s₀ * s₁ * s₂ * s₃) by simp only [pow_add]; ring,
    hev.neg_one_pow, one_mul]

/-- Every globally flat-foldable stamp grid MV assignment automatically satisfies the local
Maekawa--Justin condition `M - V = ±2` at every interior degree-4 vertex. -/
theorem isLocallyMaekawaGrid_of_isFoldableStampGrid {m n : ℕ}
    {f : MVAssignment (StampCrease m n)} (hf : IsFoldableStampGrid f) :
    IsLocallyMaekawaGrid f := by
  rcases hf with ⟨σ, hσ⟩; intro r c
  rw [MVAssignment.satisfiesMaekawa_fin_four_iff_prod_toInt_eq_neg_one, Fin.prod_univ_four,
    stampVertexMV_zero, stampVertexMV_one, stampVertexMV_two, stampVertexMV_three,
    ← prod_neg_one_pow_four r.val c.val,
    cmpSign_spec _ _ (hσ.horiz_lt_iff r ⟨c.val, by omega⟩),
    cmpSign_spec _ _ (hσ.vert_lt_iff ⟨r.val, by omega⟩ c),
    cmpSign_spec _ _ (hσ.horiz_lt_iff r ⟨c.val + 1, by omega⟩),
    cmpSign_spec _ _ (hσ.vert_lt_iff ⟨r.val + 1, by omega⟩ c)]
  have hval : StrictMono (Fin.val : Fin (m * n) → ℕ) := fun _ _ h ↦ h
  have hne : ∀ {x y : Fin m × Fin n}, x ≠ y → (σ x).val ≠ (σ y).val :=
    fun hxy heq ↦ hxy (σ.injective (Fin.ext heq))
  exact prod_four_cmpSign_eq_neg_one
    (hne fun h ↦ by have := Fin.mk.inj (Prod.mk.inj h).2; omega)
    (hne fun h ↦ by have := Fin.mk.inj (Prod.mk.inj h).1; omega)
    (hne fun h ↦ by have := Fin.mk.inj (Prod.mk.inj h).1; omega)
    (hne fun h ↦ by have := Fin.mk.inj (Prod.mk.inj h).1; omega)
    (hne fun h ↦ by have := Fin.mk.inj (Prod.mk.inj h).1; omega)
    (hne fun h ↦ by have := Fin.mk.inj (Prod.mk.inj h).2; omega)
    ((intervalsCross_map_iff hval _ _ _ _).not.mpr
      (hσ.not_intervalsCross_horiz r r ⟨c.val, by omega⟩ ⟨c.val + 1, by omega⟩ rfl))
    ((intervalsCross_map_iff hval _ _ _ _).not.mpr
      (hσ.not_intervalsCross_vert ⟨r.val, by omega⟩ ⟨r.val + 1, by omega⟩ c c rfl))

/-- For `1 ≤ m` and `1 ≤ n`, the number of globally flat-foldable MV assignments on an `m × n`
stamp grid is at most `2 ^ (m * n - 1)`. -/
theorem stampGridFoldCount_le {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    stampGridFoldCount m n ≤ 2 ^ (m * n - 1) := by
  rw [stampGridFoldCount_def, ← card_isLocallyMaekawaGrid hm hn]
  exact Finset.card_le_card fun f hf ↦ Finset.mem_filter.mpr
    ⟨Finset.mem_univ f, isLocallyMaekawaGrid_of_isFoldableStampGrid (Finset.mem_filter.mp hf).2⟩

/-! ### Section 5: Strip flat-foldability (`1 × n` and `m × 1`) and `2 × 2` witnesses -/

private lemma not_intervalsCross_unit_left {N : ℕ} (k : Fin N) (u v : Fin (N + 1)) :
    ¬ IntervalsCross k.castSucc k.succ u v := by
  rw [intervalsCross_iff, min_eq_left (le_of_lt Fin.castSucc_lt_succ),
    max_eq_right (le_of_lt Fin.castSucc_lt_succ)]
  have hk1 : (k.castSucc : ℕ) = k.val := rfl; have hk2 : (k.succ : ℕ) = k.val + 1 := rfl
  rintro (⟨h1, h2, _⟩ | ⟨_, h1, h2⟩) <;>
    { change _ < _ at h1 h2; rw [Fin.lt_def] at h1 h2; omega }

private lemma eStep_castSucc {n : ℕ} (eBase : Fin (n + 1) ≃ Fin (n + 1)) (p : Fin (n + 2))
    (k : Fin (n + 1)) :
    (finSuccEquivLast.trans ((Equiv.optionCongr eBase).trans (finSuccEquiv' p).symm)) k.castSucc =
      p.succAbove (eBase k) := by simp

private lemma eStep_last {n : ℕ} (eBase : Fin (n + 1) ≃ Fin (n + 1)) (p : Fin (n + 2)) :
    (finSuccEquivLast.trans ((Equiv.optionCongr eBase).trans (finSuccEquiv' p).symm))
      (Fin.last (n + 1)) = p := by simp

/-- On a `1 × n` strip (`1 ≤ n`), every MV assignment is globally flat-foldable. -/
theorem isFoldableStampGrid_one_mul {n : ℕ} (hn : 1 ≤ n) (f : MVAssignment (StampCrease 1 n)) :
    IsFoldableStampGrid f := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  clear hn; induction k with
  | zero =>
      exact ⟨(Equiv.prodUnique (Fin 1) (Fin 1)).trans (finCongr (by omega : 1 = 1 * 1)),
        IsStampGridLayering.mk_of_conditions (fun r _ ↦ Fin.elim0 r) (fun _ c ↦ Fin.elim0 c)
          (fun r₁ _ _ _ _ ↦ Fin.elim0 r₁) (fun _ _ c₁ _ _ ↦ Fin.elim0 c₁)⟩
  | succ n ih =>
      let f' : MVAssignment (StampCrease 1 (n + 1)) := fun
        | .horiz r _ => Fin.elim0 r | .vert r c => f (.vert r ⟨c.val, by omega⟩)
      obtain ⟨σ', hσ'⟩ := ih f'
      have hcast2 : n + 2 = 1 * (n + 2) := (Nat.one_mul (n + 2)).symm
      have hcast1 : 1 * (n + 1) = n + 1 := Nat.one_mul (n + 1)
      let h : Fin (n + 1) := finCongr hcast1 (σ' (0, Fin.last n))
      let up : Bool := decide ((-1 : ℤ) ^ n * (f (.vert 0 ⟨n, by omega⟩)).toInt = 1)
      let p : Fin (n + 2) := if up then h.succ else h.castSucc
      let eBase : Fin (n + 1) ≃ Fin (n + 1) :=
        { toFun := fun c ↦ finCongr hcast1 (σ' (0, c))
          invFun := fun k ↦ (σ'.symm (finCongr hcast1.symm k)).2
          left_inv := fun c ↦ by simp
          right_inv := fun k ↦ by
            have h1 := σ'.apply_symm_apply (finCongr hcast1.symm k); ext
            rw [← Prod.eta (σ'.symm (finCongr hcast1.symm k)),
              Subsingleton.elim (σ'.symm (finCongr hcast1.symm k)).1 0] at h1
            simpa using congrArg Fin.val h1 }
      let eStep : Fin (n + 2) ≃ Fin (n + 2) :=
        finSuccEquivLast.trans ((Equiv.optionCongr eBase).trans (finSuccEquiv' p).symm)
      let σ : (Fin 1 × Fin (n + 2)) ≃ Fin (1 * (n + 2)) :=
        { toFun := fun q ↦ finCongr hcast2 (eStep q.2)
          invFun := fun k ↦ (0, eStep.symm (finCongr hcast2.symm k))
          left_inv := fun ⟨r, c⟩ ↦ Prod.ext (Subsingleton.elim _ _) (by simp)
          right_inv := fun k ↦ by simp }
      refine ⟨σ, IsStampGridLayering.mk_of_conditions
        (fun r _ ↦ Fin.elim0 r) ?_ (fun r₁ _ _ _ _ ↦ Fin.elim0 r₁) ?_⟩
      · intro r c; rw [Subsingleton.elim r 0]
        have hmono := strictMono_finCongr hcast2
        by_cases hc : c.val < n
        · change (-1 : ℤ) ^ ((0 : Fin 1).val + c.val) * (f (.vert 0 c)).toInt = 1 ↔
            finCongr hcast2 (eStep (⟨c.val, by omega⟩ : Fin (n + 1)).castSucc) <
              finCongr hcast2 (eStep (⟨c.val + 1, by omega⟩ : Fin (n + 1)).castSucc)
          rw [hmono.lt_iff_lt, eStep_castSucc, eStep_castSucc,
            (Fin.strictMono_succAbove p).lt_iff_lt]
          simpa [eBase, (strictMono_finCongr hcast1).lt_iff_lt, f']
            using hσ'.vert_lt_iff 0 ⟨c.val, hc⟩
        · have hcn : c.val = n := by omega
          rw [show c = ⟨n, by omega⟩ from Fin.ext hcn]
          change (-1 : ℤ) ^ ((0 : Fin 1).val + n) * (f (.vert 0 ⟨n, by omega⟩)).toInt = 1 ↔
            finCongr hcast2 (eStep (Fin.last n).castSucc) <
              finCongr hcast2 (eStep (Fin.last (n + 1)))
          rw [hmono.lt_iff_lt, eStep_castSucc, eStep_last, Fin.val_zero, zero_add]
          by_cases hup : (-1 : ℤ) ^ n * (f (.vert 0 ⟨n, by omega⟩)).toInt = 1
          · rw [show p = h.succ by simp [p, up, hup], show eBase (Fin.last n) = h from rfl,
              Fin.succAbove_of_castSucc_lt h.succ h Fin.castSucc_lt_succ]
            exact ⟨fun _ ↦ Fin.castSucc_lt_succ, fun _ ↦ hup⟩
          · rw [show p = h.castSucc by simp [p, up, hup], show eBase (Fin.last n) = h from rfl,
              Fin.succAbove_of_le_castSucc h.castSucc h le_rfl]
            exact ⟨fun h1 ↦ absurd h1 hup,
              fun hlt ↦ absurd hlt (not_lt_of_gt Fin.castSucc_lt_succ)⟩
      · intro r₁ r₂ c₁ c₂ hc_mod; rw [Subsingleton.elim r₁ 0, Subsingleton.elim r₂ 0]
        change ¬ IntervalsCross
          (finCongr hcast2 (eStep ⟨c₁.val, by omega⟩)) (finCongr hcast2 (eStep ⟨c₁.val +
              1, by omega⟩))
          (finCongr hcast2 (eStep ⟨c₂.val, by omega⟩)) (finCongr hcast2 (eStep ⟨c₂.val +
              1, by omega⟩))
        rw [intervalsCross_map_iff (strictMono_finCongr hcast2)]
        have hunit : ∀ u v : Fin (n + 2),
            ¬ IntervalsCross (eStep ⟨n, by omega⟩) (eStep ⟨n + 1, by omega⟩) u v ∧
            ¬ IntervalsCross u v (eStep ⟨n, by omega⟩) (eStep ⟨n + 1, by omega⟩) := fun u v ↦ by
          change ¬ IntervalsCross (eStep (Fin.last n).castSucc) (eStep (Fin.last (n + 1))) u v ∧
            ¬ IntervalsCross u v (eStep (Fin.last n).castSucc) (eStep (Fin.last (n + 1)))
          rw [eStep_castSucc, eStep_last, show eBase (Fin.last n) = h from rfl]
          by_cases hup : up = true
          · rw [show p = h.succ by simp [p, hup],
              Fin.succAbove_of_castSucc_lt h.succ h Fin.castSucc_lt_succ]
            exact ⟨not_intervalsCross_unit_left h u v,
              fun hcr ↦ not_intervalsCross_unit_left h u v (intervalsCross_symm hcr)⟩
          · rw [show p = h.castSucc by simp [p, hup],
              Fin.succAbove_of_le_castSucc h.castSucc h le_rfl, intervalsCross_comm_left,
              intervalsCross_comm_right u]
            exact ⟨not_intervalsCross_unit_left h u v,
              fun hcr ↦ not_intervalsCross_unit_left h u v (intervalsCross_symm hcr)⟩
        by_cases hc₁ : c₁.val < n
        · by_cases hc₂ : c₂.val < n
          · change ¬ IntervalsCross
              (eStep (⟨c₁.val, by omega⟩ : Fin (n + 1)).castSucc)
              (eStep (⟨c₁.val + 1, by omega⟩ : Fin (n + 1)).castSucc)
              (eStep (⟨c₂.val, by omega⟩ : Fin (n + 1)).castSucc)
              (eStep (⟨c₂.val + 1, by omega⟩ : Fin (n + 1)).castSucc)
            rw [eStep_castSucc, eStep_castSucc, eStep_castSucc, eStep_castSucc,
              intervalsCross_map_iff (Fin.strictMono_succAbove p)]
            change ¬ IntervalsCross (finCongr hcast1 _) (finCongr hcast1 _)
              (finCongr hcast1 _) (finCongr hcast1 _)
            rw [intervalsCross_map_iff (strictMono_finCongr hcast1)]
            exact hσ'.not_intervalsCross_vert 0 0 ⟨c₁.val, hc₁⟩ ⟨c₂.val, hc₂⟩ hc_mod
          · simp only [show c₂.val = n by omega]; exact (hunit _ _).2
        · simp only [show c₁.val = n by omega]; exact (hunit _ _).1

/-- For `1 ≤ n`, the number of flat-foldable MV assignments on a `1 × n` strip is `2 ^ (n - 1)`. -/
@[simp] theorem stampGridFoldCount_one_mul {n : ℕ} (hn : 1 ≤ n) :
    stampGridFoldCount 1 n = 2 ^ (n - 1) := by
  rw [stampGridFoldCount_def, Finset.filter_true_of_mem fun f _ ↦ isFoldableStampGrid_one_mul hn f,
    Finset.card_univ, Fintype.card_fun, CreaseSign.card_eq_two, card_stampCrease]
  simp

/-- For `1 ≤ m`, the number of flat-foldable MV assignments on an `m × 1` strip is `2 ^ (m - 1)`. -/
@[simp] theorem stampGridFoldCount_mul_one {m : ℕ} (hm : 1 ≤ m) :
    stampGridFoldCount m 1 = 2 ^ (m - 1) := by
  rw [stampGridFoldCount_comm, stampGridFoldCount_one_mul hm]

end OrigamiFlatFold
end

public section
namespace OrigamiFlatFold

private def witnessMVTwoTwo : MVAssignment (StampCrease 2 2)
  | .horiz _ ⟨0, _⟩ => .mountain | .horiz _ ⟨1, _⟩ => .mountain
  | .vert ⟨0, _⟩ _ => .mountain | .vert ⟨1, _⟩ _ => .valley

private def witnessLayerTwoTwo : (Fin 2 × Fin 2) ≃ Fin 4 where
  toFun
    | (⟨0, _⟩, ⟨0, _⟩) => 0 | (⟨0, _⟩, ⟨1, _⟩) => 3
    | (⟨1, _⟩, ⟨0, _⟩) => 1 | (⟨1, _⟩, ⟨1, _⟩) => 2
  invFun | ⟨0, _⟩ => (0, 0) | ⟨1, _⟩ => (1, 0) | ⟨2, _⟩ => (1, 1) | ⟨3, _⟩ => (0, 1)
  left_inv := fun | (⟨0, _⟩, ⟨0, _⟩) | (⟨0, _⟩, ⟨1, _⟩)
                  | (⟨1, _⟩, ⟨0, _⟩) | (⟨1, _⟩, ⟨1, _⟩) => rfl
  right_inv := fun | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ => rfl

/-- Positive witness on the `2 × 2` stamp grid: there exists a globally foldable MV assignment. -/
theorem exists_isFoldableStampGrid_two_two :
    ∃ f : MVAssignment (StampCrease 2 2), IsFoldableStampGrid f :=
  ⟨witnessMVTwoTwo, witnessLayerTwoTwo, by decide⟩

/-- Negative witness on the `2 × 2` stamp grid: the all-mountain MV assignment is not foldable. -/
theorem exists_not_isFoldableStampGrid_two_two :
    ∃ f : MVAssignment (StampCrease 2 2), ¬ IsFoldableStampGrid f := by
  refine ⟨fun _ ↦ .mountain, fun h ↦ ?_⟩
  have hloc := isLocallyMaekawaGrid_of_isFoldableStampGrid h 0 0
  revert hloc; decide

end OrigamiFlatFold
end
