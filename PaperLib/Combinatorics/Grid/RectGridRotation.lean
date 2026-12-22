module

public import PaperLib.Combinatorics.Grid.GridGraph
public import PaperLib.Combinatorics.RibbonGraph.RotationMap.Faces

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Explicit Planar Rotation System on 2D Rectangular Grids

This module constructs an explicit $4$-slot counterclockwise planar graph rotation system
`Combinatorics.Grid.rectGridPlanarRotation` on $2$-dimensional rectangular grid graphs
`gridGraph ![a, b]`, proves that it is a valid rotation system of genus $0$, and provides a
complete face-degree and facial-walk trajectory API separating the $a \cdot b$ interior $1 \times 1$
square faces of degree $4$ from the unique outer boundary face of degree $2a + 2b$.

## Main declarations

- `Combinatorics.Grid.rectGridPlanarRotation`,
  `Combinatorics.Grid.rectGridPlanarRotation_fst`,
  `Combinatorics.Grid.isGraphRotation_rectGridPlanarRotation`: explicit $4$-slot planar rotation
  system on `gridGraph ![a, b]` using cyclic order `(+e₀, +e₁, -e₀, -e₁)`.
- `Combinatorics.Grid.rectGridInteriorDart`, `Combinatorics.Grid.rectGridOuterDart`: anchor darts
  for the interior $1 \times 1$ squares and the outer boundary face.
- `Combinatorics.Grid.rotationFacePerm_pow_rectGridInteriorDart_fst`,
  `Combinatorics.Grid.rotationFacePerm_four_rectGridInteriorDart`,
  `Combinatorics.Grid.rotationFaceDegree_rectGridInteriorDart`,
  `Combinatorics.Grid.rotationFaceOf_rectGridInteriorDart_inj`,
  `Combinatorics.Grid.rotationFaceOf_rectGridOuterDart_ne_interior`: interior $4$-face cycle and
  disjointness API.
- `Combinatorics.Grid.card_rotationFace_rectGridPlanarRotation`,
  `Combinatorics.Grid.rotationGenus_rectGridPlanarRotation`,
  `Combinatorics.Grid.rotationFaceDegree_rectGridPlanarRotation_ne_outer`,
  `Combinatorics.Grid.rotationFaceDegree_rectGridOuterDart`: exact face count $ab + 1$, planarity
  ($g = 0$), and boundary perimeter face degree $2a + 2b$.

## References

* Christian Millichap, Fabian Salinas, *Embedding Grid Graphs on Surfaces*, arXiv:2104.12270
  (2021) (source licensed under CC BY 4.0).
-/

public section

namespace Combinatorics.Grid

open SimpleGraph Equiv Equiv.Perm

/-! ### 1. Slot Rotation Helpers -/

section Helpers

private lemma fin2_cases (i : Fin 2) : i = 0 ∨ i = 1 := by revert i; decide

private lemma fin4_cases (s : Fin 4) : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 := by revert s; decide

private lemma fin2_eq {α : Fin 2 → ℕ} {x y : ∀ i : Fin 2, Fin (α i + 1)}
    (h0 : (x 0).val = (y 0).val) (h1 : (x 1).val = (y 1).val) : x = y :=
  funext fun j ↦ Fin.ext <| by rcases fin2_cases j with rfl | rfl <;> assumption

private lemma minimalPeriod_eq_four_of_perm {β : Type*} [Finite β] (φ : Perm β) (d : β)
    (h4 : (φ ^ 4) d = d) (h1 : φ d ≠ d) (h2 : (φ ^ 2) d ≠ d) :
    Function.minimalPeriod φ d = 4 := by
  have hdvd : Function.minimalPeriod φ d ∣ 4 := Function.IsPeriodicPt.minimalPeriod_dvd
    (by simpa [Function.IsPeriodicPt, Function.IsFixedPt, Perm.coe_pow] using h4)
  have hle := Nat.le_of_dvd (by decide) hdvd
  have hpos := Function.minimalPeriod_pos_of_mem_periodicPts (φ.injective.mem_periodicPts d)
  have hiter : φ^[Function.minimalPeriod φ d] d = d := Function.iterate_minimalPeriod
  interval_cases h : Function.minimalPeriod φ d <;> simp_all [Perm.coe_pow]

private lemma perm_sameCycle_fin4 {β : Type*} (φ : Perm β) {d₁ d₂ : β}
    (h4 : (φ ^ 4) d₁ = d₁) (hs : φ.SameCycle d₁ d₂) : ∃ k : Fin 4, (φ ^ k.val) d₁ = d₂ := by
  obtain ⟨z, hz⟩ := hs
  have h4z : (φ ^ (4 : ℤ)) d₁ = d₁ := by simpa [zpow_natCast] using h4
  have hneg4 : (φ ^ (-4 : ℤ)) d₁ = d₁ := by
    have h := congrArg (φ ^ (-4 : ℤ)) h4z
    rwa [← Perm.mul_apply, ← zpow_add, neg_add_cancel, zpow_zero, Perm.one_apply, eq_comm] at h
  have hpow4k : ∀ q : ℤ, (φ ^ (4 * q)) d₁ = d₁ := fun q ↦ Int.induction_on q rfl
    (fun _ ih ↦ by rw [mul_add, mul_one, zpow_add, Perm.mul_apply, h4z, ih])
    (fun _ ih ↦ by rw [mul_sub, mul_one, sub_eq_add_neg, zpow_add, Perm.mul_apply, hneg4, ih])
  have hper : (φ ^ z) d₁ = (φ ^ (z % 4)) d₁ := by
    conv_lhs => rw [show z = z % 4 + 4 * (z / 4) by omega, zpow_add, Perm.mul_apply, hpow4k]
  have := Int.emod_lt_of_pos z (by decide : (0 : ℤ) < 4)
  have hnn := Int.emod_nonneg z (by decide : (4 : ℤ) ≠ 0)
  exact ⟨⟨(z % 4).toNat, by omega⟩, by rw [← zpow_natCast, Int.toNat_of_nonneg hnn, ← hper, hz]⟩

private lemma isGraphRotation_of_step {V : Type*} {G : SimpleGraph V} (ρ : Perm G.Dart)
    (hfst : ∀ d, (ρ d).fst = d.fst) (hinv : ∀ d, (ρ⁻¹ d).fst = d.fst)
    (hcyc : ∀ d₁ d₂ : G.Dart, d₁.fst = d₂.fst → ∃ t : ℕ, (ρ ^ t) d₁ = d₂) :
    IsGraphRotation G ρ := by
  rw [isGraphRotation_iff]; intro d₁ d₂; refine ⟨fun ⟨z, hz⟩ ↦ ?_, fun h ↦ ?_⟩
  · have hpow : ∀ k : ℤ, ((ρ ^ k) d₁).fst = d₁.fst := fun k ↦ Int.induction_on k rfl
      (fun _ ih ↦ by rw [add_comm _ (1 : ℤ), zpow_add, zpow_one, Perm.mul_apply, hfst, ih])
      (fun _ ih ↦ by
        rw [sub_eq_add_neg, add_comm _ (-1 : ℤ), zpow_add, zpow_neg_one, Perm.mul_apply, hinv,
          ih])
    exact (hpow z).symm.trans (congrArg (fun d : G.Dart ↦ d.fst) hz)
  · obtain ⟨t, ht⟩ := hcyc d₁ d₂ h; exact ⟨(t : ℤ), by rw [zpow_natCast, ht]⟩

private structure SlotRotationSpec {V : Type*} (G : SimpleGraph V) (N : ℕ) where
  avail : V → Fin N → Bool
  nextSlot : V → Fin N → Fin N
  prevSlot : V → Fin N → Fin N
  oppSlot : Fin N → Fin N
  mkDart : (v : V) → (s : Fin N) → avail v s = true → G.Dart
  mkDart_fst : ∀ v s hs, (mkDart v s hs).fst = v
  dartSlot : G.Dart → Fin N
  laws : ∀ v s, avail v s = true → avail v (nextSlot v s) = true ∧
    avail v (prevSlot v s) = true ∧ prevSlot v (nextSlot v s) = s ∧ nextSlot v (prevSlot v s) = s
  reach : ∀ v s₁ s₂, avail v s₁ = true → avail v s₂ = true →
    ∃ t : ℕ, (nextSlot v)^[t] s₁ = s₂
  avail_dart : ∀ d : G.Dart, avail d.fst (dartSlot d) = true
  dartSlot_symm : ∀ d : G.Dart, dartSlot d.symm = oppSlot (dartSlot d)
  dartSlot_mk : ∀ v s (hs : avail v s = true), dartSlot (mkDart v s hs) = s
  mk_eta : ∀ d : G.Dart, mkDart d.fst (dartSlot d) (avail_dart d) = d

private lemma SlotRotationSpec.mkDart_congr {V : Type*} {G : SimpleGraph V} {N : ℕ}
    (S : SlotRotationSpec G N) {v₁ v₂ : V} (hv : v₁ = v₂) {s₁ s₂ : Fin N} (hs : s₁ = s₂)
    (h₁ : S.avail v₁ s₁ = true) (h₂ : S.avail v₂ s₂ = true) :
    S.mkDart v₁ s₁ h₁ = S.mkDart v₂ s₂ h₂ := by subst hv hs; rfl

private def SlotRotationSpec.rot {V : Type*} {G : SimpleGraph V} {N : ℕ}
    (S : SlotRotationSpec G N) : Perm G.Dart where
  toFun d := S.mkDart d.fst (S.nextSlot d.fst (S.dartSlot d))
    (S.laws d.fst (S.dartSlot d) (S.avail_dart d)).1
  invFun d := S.mkDart d.fst (S.prevSlot d.fst (S.dartSlot d))
    (S.laws d.fst (S.dartSlot d) (S.avail_dart d)).2.1
  left_inv d := (S.mkDart_congr (S.mkDart_fst _ _ _)
    (by rw [S.mkDart_fst, S.dartSlot_mk]; exact (S.laws d.fst _ (S.avail_dart d)).2.2.1)
    _ (S.avail_dart d)).trans (S.mk_eta d)
  right_inv d := (S.mkDart_congr (S.mkDart_fst _ _ _)
    (by rw [S.mkDart_fst, S.dartSlot_mk]; exact (S.laws d.fst _ (S.avail_dart d)).2.2.2)
    _ (S.avail_dart d)).trans (S.mk_eta d)

private lemma SlotRotationSpec.rot_fst {V : Type*} {G : SimpleGraph V} {N : ℕ}
    (S : SlotRotationSpec G N) (d : G.Dart) : (S.rot d).fst = d.fst :=
  S.mkDart_fst _ _ _

private lemma SlotRotationSpec.isGraphRotation {V : Type*} {G : SimpleGraph V} {N : ℕ}
    (S : SlotRotationSpec G N) : IsGraphRotation G S.rot := by
  have hpow : ∀ (t : ℕ) (d : G.Dart), ((S.rot ^ t) d).fst = d.fst ∧
      S.dartSlot ((S.rot ^ t) d) = (S.nextSlot d.fst)^[t] (S.dartSlot d) := fun t d ↦ by
    induction t with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', Perm.mul_apply]
      refine ⟨(S.rot_fst _).trans ih.1, ?_⟩
      change S.dartSlot (S.mkDart _ _ (S.laws _ _ (S.avail_dart _)).1) = _
      rw [S.dartSlot_mk, ih.1, ih.2, Function.iterate_succ_apply']
  refine isGraphRotation_of_step S.rot S.rot_fst (fun d ↦ S.mkDart_fst _ _ _)
    (fun d₁ d₂ hfst ↦ ?_)
  obtain ⟨t, ht⟩ := S.reach d₁.fst (S.dartSlot d₁) (S.dartSlot d₂)
    (S.avail_dart d₁) (hfst ▸ S.avail_dart d₂)
  have hp := hpow t d₁
  refine ⟨t, (S.mk_eta ((S.rot ^ t) d₁)).symm.trans <|
    (S.mkDart_congr hp.1 (hp.2.trans ht) (S.avail_dart _) (hfst ▸ S.avail_dart d₂)).trans <|
    (S.mkDart_congr hfst rfl (hfst ▸ S.avail_dart d₂) (S.avail_dart d₂)).trans (S.mk_eta d₂)⟩

private lemma SlotRotationSpec.facePerm_mk {V : Type*} {G : SimpleGraph V} {N : ℕ}
    (S : SlotRotationSpec G N) {v v' : V} {s s' : Fin N}
    (hs : S.avail v s = true) (hs' : S.avail v' s' = true)
    (hx : (S.mkDart v s hs).snd = v') (hstep : S.prevSlot v' (S.oppSlot s) = s') :
    rotationFacePerm G S.rot (S.mkDart v s hs) = S.mkDart v' s' hs' := by
  rw [rotationFacePerm_apply]
  change S.mkDart (S.mkDart v s hs).symm.fst _
    (S.laws _ _ (S.avail_dart _)).2.1 = S.mkDart v' s' hs'
  have hfst : (S.mkDart v s hs).symm.fst = v' := hx
  exact S.mkDart_congr hfst (by rw [hfst, S.dartSlot_symm, S.dartSlot_mk, hstep]) _ hs'

private lemma SlotRotationSpec.fourFace_of_cycle {V : Type*} {G : SimpleGraph V} {N : ℕ}
    (S : SlotRotationSpec G N) {v₀ v₁ v₂ v₃ : V} {s₀ s₁ s₂ s₃ : Fin N}
    (hs₀ : S.avail v₀ s₀ = true) (hs₁ : S.avail v₁ s₁ = true)
    (hs₂ : S.avail v₂ s₂ = true) (hs₃ : S.avail v₃ s₃ = true)
    (hx₁ : (S.mkDart v₀ s₀ hs₀).snd = v₁) (hx₂ : (S.mkDart v₁ s₁ hs₁).snd = v₂)
    (hx₃ : (S.mkDart v₂ s₂ hs₂).snd = v₃) (hx₄ : (S.mkDart v₃ s₃ hs₃).snd = v₀)
    (hu₁ : S.prevSlot v₁ (S.oppSlot s₀) = s₁) (hu₂ : S.prevSlot v₂ (S.oppSlot s₁) = s₂)
    (hu₃ : S.prevSlot v₃ (S.oppSlot s₂) = s₃) (hu₄ : S.prevSlot v₀ (S.oppSlot s₃) = s₀)
    (hne₁ : v₁ ≠ v₀) (hne₂ : v₂ ≠ v₀) :
    let φ := rotationFacePerm G S.rot; let d := S.mkDart v₀ s₀ hs₀
    φ d = S.mkDart v₁ s₁ hs₁ ∧ (φ ^ 2) d = S.mkDart v₂ s₂ hs₂ ∧
      (φ ^ 3) d = S.mkDart v₃ s₃ hs₃ ∧ (φ ^ 4) d = d ∧ φ d ≠ d ∧ (φ ^ 2) d ≠ d := by
  intro φ d
  have h1 := S.facePerm_mk hs₀ hs₁ hx₁ hu₁; have h2 := S.facePerm_mk hs₁ hs₂ hx₂ hu₂
  have h3 := S.facePerm_mk hs₂ hs₃ hx₃ hu₃; have h4 := S.facePerm_mk hs₃ hs₀ hx₄ hu₄
  have hφ2 : (φ ^ 2) d = S.mkDart v₂ s₂ hs₂ := by rw [pow_two, Perm.mul_apply, h1, h2]
  have hφ3 : (φ ^ 3) d = S.mkDart v₃ s₃ hs₃ := by rw [pow_succ', Perm.mul_apply, hφ2, h3]
  have hφ4 : (φ ^ 4) d = d := by rw [pow_succ', Perm.mul_apply, hφ3, h4]
  refine ⟨h1, hφ2, hφ3, hφ4, fun heq ↦ hne₁ ?_, fun heq ↦ hne₂ ?_⟩
  · have hv := congrArg (fun z : G.Dart ↦ z.fst) heq
    rw [h1, S.mkDart_fst, S.mkDart_fst] at hv; exact hv
  · have hv := congrArg (fun z : G.Dart ↦ z.fst) heq
    rw [hφ2, S.mkDart_fst, S.mkDart_fst] at hv; exact hv

private lemma SlotRotationSpec.faceDegree_eq_four {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {N : ℕ} (S : SlotRotationSpec G N) (d : G.Dart)
    (h : let φ := rotationFacePerm G S.rot; (φ ^ 4) d = d ∧ φ d ≠ d ∧ (φ ^ 2) d ≠ d) :
    rotationFaceDegree G S.rot (rotationFaceOf G S.rot d) = 4 := by
  rw [rotationFaceDegree_eq_minimalPeriod]
  exact minimalPeriod_eq_four_of_perm _ d h.1 h.2.1 h.2.2

end Helpers

/-! ### 2. Explicit Planar Rotation System on 2D Rectangular Grids -/

section RectGridPlanar

private def update2 {α : Fin 2 → ℕ} (x : ∀ i : Fin 2, Fin (α i + 1))
    (i : Fin 2) (v : ℕ) (hv : v < α i + 1) : ∀ j : Fin 2, Fin (α j + 1) :=
  fun j ↦ if h : j = i then ⟨v, h ▸ hv⟩ else x j

private lemma update2_val {α : Fin 2 → ℕ} (x : ∀ i : Fin 2, Fin (α i + 1))
    (i j : Fin 2) (v : ℕ) (hv : v < α i + 1) :
    (update2 x i v hv j).val = if j = i then v else (x j).val := by
  by_cases h : j = i
  · subst h; simp [update2]
  · simp [update2, h]

private lemma gridGraph_adj_update2 {α : Fin 2 → ℕ} (x : ∀ i : Fin 2, Fin (α i + 1))
    (i : Fin 2) (v : ℕ) (hv : v < α i + 1) (hadj : (x i).val + 1 = v ∨ v + 1 = (x i).val) :
    (gridGraph α).Adj x (update2 x i v hv) := by
  rw [gridGraph_adj]; refine ⟨i, ?_, fun j hj ↦ Fin.ext ?_⟩
  · rw [SimpleGraph.pathGraph_adj]; simpa [update2_val] using hadj
  · rw [update2_val, ite_eq_right_iff.mpr fun h ↦ absurd h hj]

private def rectMaskAvail (m : Bool × Bool × Bool × Bool) : Fin 4 → Bool
  | 0 => m.1 | 1 => m.2.1 | 2 => m.2.2.1 | 3 => m.2.2.2

private def rectNextSlot (m : Bool × Bool × Bool × Bool) (s : Fin 4) : Fin 4 :=
  if rectMaskAvail m (s + 1) then s + 1
  else if rectMaskAvail m (s + 2) then s + 2
  else if rectMaskAvail m (s + 3) then s + 3 else s

private def rectPrevSlot (m : Bool × Bool × Bool × Bool) (s : Fin 4) : Fin 4 :=
  if rectMaskAvail m (s + 3) then s + 3
  else if rectMaskAvail m (s + 2) then s + 2
  else if rectMaskAvail m (s + 1) then s + 1 else s

private lemma rectSlot_laws : ∀ (m : Bool × Bool × Bool × Bool) (s : Fin 4),
    rectMaskAvail m s = true →
    rectMaskAvail m (rectNextSlot m s) = true ∧ rectMaskAvail m (rectPrevSlot m s) = true ∧
    rectPrevSlot m (rectNextSlot m s) = s ∧ rectNextSlot m (rectPrevSlot m s) = s := by
  decide

private lemma rectSlot_reach : ∀ (m : Bool × Bool × Bool × Bool) (s₁ s₂ : Fin 4),
    rectMaskAvail m s₁ = true → rectMaskAvail m s₂ = true →
    s₂ = s₁ ∨ s₂ = rectNextSlot m s₁ ∨ s₂ = (rectNextSlot m)^[2] s₁ ∨
      s₂ = (rectNextSlot m)^[3] s₁ := by decide

private lemma rectPrev_face_0 : ∀ b0 b3 : Bool, rectPrevSlot (b0, true, true, b3) 2 = 1 := by
  decide

private lemma rectPrev_face_1 : ∀ b0 b1 : Bool, rectPrevSlot (b0, b1, true, true) 3 = 2 := by
  decide

private lemma rectPrev_face_2 : ∀ b1 b2 : Bool, rectPrevSlot (true, b1, b2, true) 0 = 3 := by
  decide

private lemma rectPrev_face_3 : ∀ b2 b3 : Bool, rectPrevSlot (true, true, b2, b3) 1 = 0 := by
  decide

private def rectAvail (a b : ℕ) (x : ∀ i : Fin 2, Fin (![a, b] i + 1)) :
    Bool × Bool × Bool × Bool :=
  (decide ((x 0).val < a), decide ((x 1).val < b), decide (0 < (x 0).val), decide (0 < (x 1).val))

private def rectSlotAxis : Fin 4 → Fin 2 | 0 => 0 | 1 => 1 | 2 => 0 | 3 => 1

private def rectOppSlot : Fin 4 → Fin 4 := fun s ↦ s + 2

private def rectFlipVal : Fin 4 → ℕ → ℕ
  | 0, v => v + 1 | 1, v => v + 1 | 2, v => v - 1 | 3, v => v - 1

private def rectDartSlot {a b : ℕ} (d : (gridGraph ![a, b]).Dart) : Fin 4 :=
  if (d.fst 0).val + 1 = (d.snd 0).val then 0
  else if (d.fst 1).val + 1 = (d.snd 1).val then 1
  else if (d.snd 0).val + 1 = (d.fst 0).val then 2 else 3

private lemma rectDartSlot_eq_cases {a b : ℕ} (d : (gridGraph ![a, b]).Dart) :
    ((d.fst 0).val + 1 = (d.snd 0).val ∧ d.fst 1 = d.snd 1 ∧ rectDartSlot d = 0) ∨
    (d.fst 0 = d.snd 0 ∧ (d.fst 1).val + 1 = (d.snd 1).val ∧ rectDartSlot d = 1) ∨
    ((d.snd 0).val + 1 = (d.fst 0).val ∧ d.fst 1 = d.snd 1 ∧ rectDartSlot d = 2) ∨
    (d.fst 0 = d.snd 0 ∧ (d.snd 1).val + 1 = (d.fst 1).val ∧ rectDartSlot d = 3) := by
  obtain ⟨i, hi, heq⟩ := gridGraph_adj.mp d.adj; rw [SimpleGraph.pathGraph_adj] at hi
  rcases fin2_cases i with rfl | rfl <;> dsimp at hi
  · have h1 := heq 1 (by decide)
    rcases hi with h | h
    · exact Or.inl ⟨h, h1, by simp [rectDartSlot, h]⟩
    · exact Or.inr <| Or.inr <| Or.inl ⟨h, h1, by
        simp [rectDartSlot, h, show (d.fst 0).val + 1 ≠ (d.snd 0).val by omega,
          congrArg Fin.val h1]⟩
  · have h0 := heq 0 (by decide)
    rcases hi with h | h
    · exact Or.inr <| Or.inl ⟨h0, h, by
        simp [rectDartSlot, congrArg Fin.val h0, h]⟩
    · exact Or.inr <| Or.inr <| Or.inr ⟨h0, h, by
        simp [rectDartSlot, congrArg Fin.val h0, show (d.fst 1).val + 1 ≠ (d.snd 1).val by omega]⟩

private lemma rectAvail_dart {a b : ℕ} (d : (gridGraph ![a, b]).Dart) :
    rectMaskAvail (rectAvail a b d.fst) (rectDartSlot d) = true := by
  rcases rectDartSlot_eq_cases d with ⟨h, _, hs⟩ | ⟨_, h, hs⟩ | ⟨h, _, hs⟩ | ⟨_, h, hs⟩ <;>
    rw [hs] <;> simp only [rectMaskAvail, rectAvail, decide_eq_true_eq]
  · have := (d.snd 0).isLt; dsimp at this; omega
  · have := (d.snd 1).isLt; dsimp at this; omega
  · omega
  · omega

private lemma rectDartSlot_symm {a b : ℕ} (d : (gridGraph ![a, b]).Dart) :
    rectDartSlot d.symm = rectOppSlot (rectDartSlot d) := by
  rcases rectDartSlot_eq_cases d with ⟨h, h1, hs⟩ | ⟨h0, h, hs⟩ | ⟨h, h1, hs⟩ | ⟨h0, h, hs⟩ <;>
    rw [hs, rectDartSlot, show d.symm.fst = d.snd from rfl, show d.symm.snd = d.fst from rfl] <;>
    dsimp only [rectOppSlot]
  · simp [show (d.snd 0).val + 1 ≠ (d.fst 0).val by omega, congrArg Fin.val h1, h]
  · simp [congrArg Fin.val h0, show (d.snd 1).val + 1 ≠ (d.fst 1).val by omega]
  · simp [h]
  · simp [congrArg Fin.val h0, h]

private lemma rectFlipVal_lt {a b : ℕ} (x : ∀ i : Fin 2, Fin (![a, b] i + 1)) (s : Fin 4)
    (hs : rectMaskAvail (rectAvail a b x) s = true) :
    rectFlipVal s (x (rectSlotAxis s)).val < ![a, b] (rectSlotAxis s) + 1 := by
  rcases fin4_cases s with rfl | rfl | rfl | rfl <;> dsimp [rectSlotAxis, rectFlipVal]
  · have : (x 0).val < a := by simpa [rectMaskAvail, rectAvail] using hs
    omega
  · have : (x 1).val < b := by simpa [rectMaskAvail, rectAvail] using hs
    omega
  · have := (x 0).isLt; dsimp at this; omega
  · have := (x 1).isLt; dsimp at this; omega

private lemma rectFlipVal_adj {a b : ℕ} (x : ∀ i : Fin 2, Fin (![a, b] i + 1)) (s : Fin 4)
    (hs : rectMaskAvail (rectAvail a b x) s = true) :
    (x (rectSlotAxis s)).val + 1 = rectFlipVal s (x (rectSlotAxis s)).val ∨
      rectFlipVal s (x (rectSlotAxis s)).val + 1 = (x (rectSlotAxis s)).val := by
  rcases fin4_cases s with rfl | rfl | rfl | rfl <;> dsimp [rectSlotAxis, rectFlipVal]
  · left; rfl
  · left; rfl
  · have : 0 < (x 0).val := by simpa [rectMaskAvail, rectAvail] using hs
    right; omega
  · have : 0 < (x 1).val := by simpa [rectMaskAvail, rectAvail] using hs
    right; omega

private def mkRectDart (a b : ℕ) (x : ∀ i : Fin 2, Fin (![a, b] i + 1)) (s : Fin 4)
    (hs : rectMaskAvail (rectAvail a b x) s = true) : (gridGraph ![a, b]).Dart :=
  ⟨(x, update2 x (rectSlotAxis s) (rectFlipVal s (x (rectSlotAxis s)).val)
      (rectFlipVal_lt x s hs)),
    gridGraph_adj_update2 x (rectSlotAxis s) _
      (rectFlipVal_lt x s hs) (rectFlipVal_adj x s hs)⟩

private lemma mkRectDart_snd_val (a b : ℕ) (x : ∀ i : Fin 2, Fin (![a, b] i + 1)) (s : Fin 4)
    (hs : rectMaskAvail (rectAvail a b x) s = true) (j : Fin 2) :
    ((mkRectDart a b x s hs).snd j).val =
      if j = rectSlotAxis s then rectFlipVal s (x (rectSlotAxis s)).val else (x j).val :=
  update2_val x (rectSlotAxis s) j _ (rectFlipVal_lt x s hs)

private lemma rectDartSlot_mk (a b : ℕ) (x : ∀ i : Fin 2, Fin (![a, b] i + 1)) (s : Fin 4)
    (hs : rectMaskAvail (rectAvail a b x) s = true) :
    rectDartSlot (mkRectDart a b x s hs) = s := by
  have hfst0 : ((mkRectDart a b x s hs).fst 0).val = (x 0).val := rfl
  have hfst1 : ((mkRectDart a b x s hs).fst 1).val = (x 1).val := rfl
  rw [rectDartSlot, hfst0, hfst1, mkRectDart_snd_val, mkRectDart_snd_val]
  rcases fin4_cases s with rfl | rfl | rfl | rfl
  · simp [rectSlotAxis, rectFlipVal]
  · simp [rectSlotAxis, rectFlipVal]
  · have : 0 < (x 0).val := by simpa [rectMaskAvail, rectAvail] using hs
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, rectSlotAxis, rectFlipVal,
      one_ne_zero, ↓reduceIte]
    split_ifs <;> omega
  · have : 0 < (x 1).val := by simpa [rectMaskAvail, rectAvail] using hs
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, rectSlotAxis, rectFlipVal,
      zero_ne_one, ↓reduceIte]
    split_ifs <;> omega

private lemma rect_mk_eta {a b : ℕ} (d : (gridGraph ![a, b]).Dart) :
    mkRectDart a b d.fst (rectDartSlot d) (rectAvail_dart d) = d := by
  refine Dart.ext _ _ (Prod.ext rfl (fin2_eq ?_ ?_)) <;>
    dsimp only [mkRectDart] <;> rw [update2_val] <;>
    rcases rectDartSlot_eq_cases d with
      ⟨h0, h1, hs⟩ | ⟨h0, h1, hs⟩ | ⟨h0, h1, hs⟩ | ⟨h0, h1, hs⟩ <;>
    rw [hs] <;> dsimp [rectSlotAxis, rectFlipVal]
  all_goals first
    | exact h0 | exact h1 | exact congrArg Fin.val h0 | exact congrArg Fin.val h1 | omega

private def rectSlotSpec (a b : ℕ) : SlotRotationSpec (gridGraph ![a, b]) 4 where
  avail x := rectMaskAvail (rectAvail a b x)
  nextSlot x := rectNextSlot (rectAvail a b x)
  prevSlot x := rectPrevSlot (rectAvail a b x)
  oppSlot := rectOppSlot
  mkDart := mkRectDart a b
  mkDart_fst _ _ _ := rfl
  dartSlot := rectDartSlot
  laws x := rectSlot_laws (rectAvail a b x)
  reach x s₁ s₂ h₁ h₂ := by
    rcases rectSlot_reach (rectAvail a b x) s₁ s₂ h₁ h₂ with h | h | h | h
    · exact ⟨0, h.symm⟩
    · exact ⟨1, h.symm⟩
    · exact ⟨2, h.symm⟩
    · exact ⟨3, h.symm⟩
  avail_dart := rectAvail_dart
  dartSlot_symm := rectDartSlot_symm
  dartSlot_mk := rectDartSlot_mk a b
  mk_eta := rect_mk_eta

/-- The explicit $4$-slot planar counterclockwise graph rotation system on the $2$-dimensional
grid graph `gridGraph ![a, b]` using cyclic order `(+e₀, +e₁, -e₀, -e₁)`. -/
def rectGridPlanarRotation (a b : ℕ) : Equiv.Perm (gridGraph ![a, b]).Dart :=
  (rectSlotSpec a b).rot

/-- `Combinatorics.Grid.rectGridPlanarRotation` preserves dart tails. -/
@[simp]
theorem rectGridPlanarRotation_fst (a b : ℕ) (d : (gridGraph ![a, b]).Dart) :
    (rectGridPlanarRotation a b d).fst = d.fst := by
  rfl

/-- `Combinatorics.Grid.rectGridPlanarRotation a b` is a valid graph rotation system on
`gridGraph ![a, b]`. -/
theorem isGraphRotation_rectGridPlanarRotation (a b : ℕ) :
    SimpleGraph.IsGraphRotation (gridGraph ![a, b]) (rectGridPlanarRotation a b) :=
  (rectSlotSpec a b).isGraphRotation

private def rectCorner (a b x y : ℕ) (hx : x < a + 1) (hy : y < b + 1) :
    ∀ i : Fin 2, Fin (![a, b] i + 1)
  | 0 => ⟨x, hx⟩ | 1 => ⟨y, hy⟩

/-- Anchor dart for the interior $1 \times 1$ square face `(p, q)` of
`Combinatorics.Grid.rectGridPlanarRotation a b`, directed from `(p, q)` to `(p + 1, q)`. -/
def rectGridInteriorDart (a b : ℕ) (p : Fin a) (q : Fin b) : (gridGraph ![a, b]).Dart :=
  mkRectDart a b (rectCorner a b p.val q.val (by omega) (by omega)) 0
    (by simp [rectMaskAvail, rectAvail, rectCorner])

/-- Tail coordinate `0` of `Combinatorics.Grid.rectGridInteriorDart`. -/
@[simp]
theorem rectGridInteriorDart_fst_val_zero (a b : ℕ) (p : Fin a) (q : Fin b) :
    ((rectGridInteriorDart a b p q).fst 0).val = p.val := by
  rfl

/-- Tail coordinate `1` of `Combinatorics.Grid.rectGridInteriorDart`. -/
@[simp]
theorem rectGridInteriorDart_fst_val_one (a b : ℕ) (p : Fin a) (q : Fin b) :
    ((rectGridInteriorDart a b p q).fst 1).val = q.val := by
  rfl

/-- Anchor dart on the outer boundary face of `Combinatorics.Grid.rectGridPlanarRotation a b`
when `1 ≤ b`, directed from `(0, 0)` to `(0, 1)`. -/
def rectGridOuterDart (a b : ℕ) (hb : 1 ≤ b) : (gridGraph ![a, b]).Dart :=
  mkRectDart a b (rectCorner a b 0 0 (Nat.zero_lt_succ a) (Nat.zero_lt_succ b)) 1
    (by change decide (0 < b) = true; exact decide_eq_true hb)

/-- Tail coordinate `0` of `Combinatorics.Grid.rectGridOuterDart`. -/
@[simp]
theorem rectGridOuterDart_fst_val_zero (a b : ℕ) (hb : 1 ≤ b) :
    ((rectGridOuterDart a b hb).fst 0).val = 0 := by
  rfl

/-- Tail coordinate `1` of `Combinatorics.Grid.rectGridOuterDart`. -/
@[simp]
theorem rectGridOuterDart_fst_val_one (a b : ℕ) (hb : 1 ≤ b) :
    ((rectGridOuterDart a b hb).fst 1).val = 0 := by
  rfl

private lemma rectAvail_mk (a b x y : ℕ) (hx : x < a + 1) (hy : y < b + 1) :
    rectAvail a b (rectCorner a b x y hx hy) =
      (decide (x < a), decide (y < b), decide (0 < x), decide (0 < y)) := by
  rfl

private lemma rectGridInterior_cycle (a b : ℕ) (p : Fin a) (q : Fin b) :
    let d₀ := rectGridInteriorDart a b p q
    let d₁ := mkRectDart a b (rectCorner a b (p.val + 1) q.val (by omega) (by omega)) 1
      (by simp [rectMaskAvail, rectAvail, rectCorner])
    let d₂ := mkRectDart a b (rectCorner a b (p.val + 1) (q.val + 1) (by omega) (by omega)) 2
      (by simp [rectMaskAvail, rectAvail, rectCorner])
    let d₃ := mkRectDart a b (rectCorner a b p.val (q.val + 1) (by omega) (by omega)) 3
      (by simp [rectMaskAvail, rectAvail, rectCorner])
    let φ := rotationFacePerm (gridGraph ![a, b]) (rectGridPlanarRotation a b)
    φ d₀ = d₁ ∧ (φ ^ 2) d₀ = d₂ ∧ (φ ^ 3) d₀ = d₃ ∧ (φ ^ 4) d₀ = d₀ ∧ φ d₀ ≠ d₀ ∧
      (φ ^ 2) d₀ ≠ d₀ := by
  intro d₀ d₁ d₂ d₃ φ
  have hs₀' : rectMaskAvail (rectAvail a b (rectCorner a b p.val q.val (by omega) (by omega))) 0 =
      true := by simp [rectMaskAvail, rectAvail, rectCorner]
  have hs₁' : rectMaskAvail (rectAvail a b
      (rectCorner a b (p.val + 1) q.val (by omega) (by omega))) 1 = true :=
    by simp [rectMaskAvail, rectAvail, rectCorner]
  have hs₂' : rectMaskAvail (rectAvail a b
      (rectCorner a b (p.val + 1) (q.val + 1) (by omega) (by omega))) 2 = true :=
    by simp [rectMaskAvail, rectAvail, rectCorner]
  have hs₃' : rectMaskAvail (rectAvail a b
      (rectCorner a b p.val (q.val + 1) (by omega) (by omega))) 3 = true :=
    by simp [rectMaskAvail, rectAvail, rectCorner]
  have hs₀ : (rectSlotSpec a b).avail (rectCorner a b p.val q.val (by omega) (by omega)) 0 = true :=
    hs₀'
  have hs₁ : (rectSlotSpec a b).avail
      (rectCorner a b (p.val + 1) q.val (by omega) (by omega)) 1 = true := hs₁'
  have hs₂ : (rectSlotSpec a b).avail
      (rectCorner a b (p.val + 1) (q.val + 1) (by omega) (by omega)) 2 = true := hs₂'
  have hs₃ : (rectSlotSpec a b).avail
      (rectCorner a b p.val (q.val + 1) (by omega) (by omega)) 3 = true := hs₃'
  refine (rectSlotSpec a b).fourFace_of_cycle hs₀ hs₁ hs₂ hs₃ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · refine fin2_eq ?_ ?_
    · change ((mkRectDart a b _ 0 hs₀').snd 0).val = _
      rw [mkRectDart_snd_val]; simp [rectSlotAxis, rectFlipVal, rectCorner]
    · change ((mkRectDart a b _ 0 hs₀').snd 1).val = _
      rw [mkRectDart_snd_val]; simp [rectSlotAxis, rectCorner]
  · refine fin2_eq ?_ ?_
    · change ((mkRectDart a b _ 1 hs₁').snd 0).val = _
      rw [mkRectDart_snd_val]; simp [rectSlotAxis, rectCorner]
    · change ((mkRectDart a b _ 1 hs₁').snd 1).val = _
      rw [mkRectDart_snd_val]; simp [rectSlotAxis, rectFlipVal, rectCorner]
  · refine fin2_eq ?_ ?_
    · change ((mkRectDart a b _ 2 hs₂').snd 0).val = _
      rw [mkRectDart_snd_val]; simp [rectSlotAxis, rectFlipVal, rectCorner]
    · change ((mkRectDart a b _ 2 hs₂').snd 1).val = _
      rw [mkRectDart_snd_val]; simp [rectSlotAxis, rectCorner]
  · refine fin2_eq ?_ ?_
    · change ((mkRectDart a b _ 3 hs₃').snd 0).val = _
      rw [mkRectDart_snd_val]; simp [rectSlotAxis, rectCorner]
    · change ((mkRectDart a b _ 3 hs₃').snd 1).val = _
      rw [mkRectDart_snd_val]; simp [rectSlotAxis, rectFlipVal, rectCorner]
  · dsimp only [rectSlotSpec, rectOppSlot]; rw [rectAvail_mk, decide_eq_true q.isLt]
    exact rectPrev_face_0 _ _
  · dsimp only [rectSlotSpec, rectOppSlot]; rw [rectAvail_mk]
    simp only [Nat.zero_lt_succ, decide_true]; exact rectPrev_face_1 _ _
  · dsimp only [rectSlotSpec, rectOppSlot]; rw [rectAvail_mk]
    simp only [Nat.zero_lt_succ, decide_true]; exact rectPrev_face_2 _ _
  · dsimp only [rectSlotSpec, rectOppSlot]; rw [rectAvail_mk, decide_eq_true p.isLt]
    exact rectPrev_face_3 _ _
  · intro h; have := congrArg (fun z ↦ (z 0).val) h; simp [rectCorner] at this
  · intro h; have := congrArg (fun z ↦ (z 0).val) h; simp [rectCorner] at this

/-- The facial walk around `Combinatorics.Grid.rectGridInteriorDart a b p q` closes in four
steps. -/
theorem rotationFacePerm_four_rectGridInteriorDart (a b : ℕ) (p : Fin a) (q : Fin b) :
    (SimpleGraph.rotationFacePerm (gridGraph ![a, b]) (rectGridPlanarRotation a b) ^ 4)
      (rectGridInteriorDart a b p q) = rectGridInteriorDart a b p q :=
  (rectGridInterior_cycle a b p q).2.2.2.1

/-- Exact vertex trajectory around the interior $1 \times 1$ face `(p, q)` of
`Combinatorics.Grid.rectGridPlanarRotation a b`. -/
theorem rotationFacePerm_pow_rectGridInteriorDart_fst (a b : ℕ) (p : Fin a) (q : Fin b)
    (k : Fin 4) :
    let v := ((SimpleGraph.rotationFacePerm (gridGraph ![a, b]) (rectGridPlanarRotation a b) ^
      k.val) (rectGridInteriorDart a b p q)).fst
    (v 0).val = (if k = 0 ∨ k = 3 then p.val else p.val + 1) ∧
      (v 1).val = (if k = 0 ∨ k = 1 then q.val else q.val + 1) := by
  obtain ⟨h1, h2, h3, -, -, -⟩ := rectGridInterior_cycle a b p q
  fin_cases k <;> dsimp only
  · simp
  · rw [pow_one, h1]; simp [mkRectDart, rectCorner]
  · rw [h2]; simp [mkRectDart, rectCorner]
  · rw [h3]; simp [mkRectDart, rectCorner]

/-- Every interior $1 \times 1$ face `(p, q)` of `Combinatorics.Grid.rectGridPlanarRotation a b`
has degree `4`. -/
theorem rotationFaceDegree_rectGridInteriorDart (a b : ℕ) (p : Fin a) (q : Fin b) :
    SimpleGraph.rotationFaceDegree (gridGraph ![a, b]) (rectGridPlanarRotation a b)
      (SimpleGraph.rotationFaceOf (gridGraph ![a, b]) (rectGridPlanarRotation a b)
        (rectGridInteriorDart a b p q)) = 4 :=
  (rectSlotSpec a b).faceDegree_eq_four _ (rectGridInterior_cycle a b p q).2.2.2

/-- Distinct interior squares `(p, q) ∈ Fin a × Fin b` induce distinct faces of
`Combinatorics.Grid.rectGridPlanarRotation a b`. -/
theorem rotationFaceOf_rectGridInteriorDart_inj (a b : ℕ) :
    Function.Injective (fun t : Fin a × Fin b ↦
      SimpleGraph.rotationFaceOf (gridGraph ![a, b]) (rectGridPlanarRotation a b)
        (rectGridInteriorDart a b t.1 t.2)) := by
  rintro ⟨p₁, q₁⟩ ⟨p₂, q₂⟩ h
  obtain ⟨-, -, -, h4, -, -⟩ := rectGridInterior_cycle a b p₁ q₁
  obtain ⟨k, hk⟩ := perm_sameCycle_fin4 _ h4 ((rotationFaceOf_eq_iff _ _).mp h)
  have hslot := congrArg rectDartSlot hk
  have hpow_slot : ∀ m : Fin 4,
      rectDartSlot ((rotationFacePerm (gridGraph ![a, b]) (rectGridPlanarRotation a b) ^ m.val)
        (rectGridInteriorDart a b p₁ q₁)) = m := by
    obtain ⟨h1, h2, h3, -, -, -⟩ := rectGridInterior_cycle a b p₁ q₁
    intro m; fin_cases m
    · exact rectDartSlot_mk a b _ 0 (by simp [rectMaskAvail, rectAvail, rectCorner])
    · rw [pow_one, h1]; exact rectDartSlot_mk a b _ 1 _
    · rw [h2]; exact rectDartSlot_mk a b _ 2 _
    · rw [h3]; exact rectDartSlot_mk a b _ 3 _
  rw [hpow_slot k] at hslot
  have h0_slot : rectDartSlot (rectGridInteriorDart a b p₂ q₂) = 0 :=
    rectDartSlot_mk a b _ 0 (by simp [rectMaskAvail, rectAvail, rectCorner])
  rw [h0_slot] at hslot; subst hslot
  have h0 := congrArg (fun d : (gridGraph ![a, b]).Dart ↦ (d.fst 0).val) hk
  have h1 := congrArg (fun d : (gridGraph ![a, b]).Dart ↦ (d.fst 1).val) hk
  simp only [rectGridInteriorDart_fst_val_zero, rectGridInteriorDart_fst_val_one] at h0 h1
  exact Prod.ext (Fin.ext h0) (Fin.ext h1)

/-- The outer face anchored by `Combinatorics.Grid.rectGridOuterDart` is disjoint from every
interior $1 \times 1$ face of `Combinatorics.Grid.rectGridPlanarRotation`. -/
theorem rotationFaceOf_rectGridOuterDart_ne_interior (a b : ℕ) (hb : 1 ≤ b)
    (p : Fin a) (q : Fin b) :
    SimpleGraph.rotationFaceOf (gridGraph ![a, b]) (rectGridPlanarRotation a b)
        (rectGridOuterDart a b hb) ≠
      SimpleGraph.rotationFaceOf (gridGraph ![a, b]) (rectGridPlanarRotation a b)
        (rectGridInteriorDart a b p q) := by
  intro h
  obtain ⟨h1, h2, h3, h4, -, -⟩ := rectGridInterior_cycle a b p q
  obtain ⟨k, hk⟩ := perm_sameCycle_fin4 _ h4 ((rotationFaceOf_eq_iff _ _).mp h.symm)
  have hslot := congrArg rectDartSlot hk
  have ho_slot : rectDartSlot (rectGridOuterDart a b hb) = 1 := by
    dsimp only [rectGridOuterDart]; rw [rectDartSlot_mk]
  fin_cases k
  · have h0_slot : rectDartSlot (rectGridInteriorDart a b p q) = 0 := by
      dsimp only [rectGridInteriorDart]; rw [rectDartSlot_mk]
    rw [pow_zero, Perm.one_apply, h0_slot, ho_slot] at hslot; cases hslot
  · have h0 := congrArg (fun d : (gridGraph ![a, b]).Dart ↦ (d.fst 0).val) hk
    rw [pow_one, h1] at h0; simp [mkRectDart, rectCorner, rectGridOuterDart] at h0
  · rw [h2, rectDartSlot_mk a b _ 2 _, ho_slot] at hslot; cases hslot
  · rw [h3, rectDartSlot_mk a b _ 3 _, ho_slot] at hslot; cases hslot

private lemma card_edgeFinset_gridGraph_two (a b : ℕ) :
    (gridGraph ![a, b]).edgeFinset.card = a * (b + 1) + (a + 1) * b := by
  rw [card_edgeFinset_gridGraph, Fin.sum_univ_two]
  simp [show Finset.univ.erase (0 : Fin 2) = {1} by decide,
    show Finset.univ.erase (1 : Fin 2) = {0} by decide]
  ring

private lemma rectGrid_face_euler (a b : ℕ) (hb : 1 ≤ b) :
    let G := gridGraph ![a, b]; let ρ := rectGridPlanarRotation a b
    Fintype.card (RotationFace G ρ) = a * b + 1 ∧ rotationGenus G ρ = 0 := by
  intro G ρ
  let embed : Option (Fin a × Fin b) → RotationFace G ρ
    | none => rotationFaceOf G ρ (rectGridOuterDart a b hb)
    | some (p, q) => rotationFaceOf G ρ (rectGridInteriorDart a b p q)
  have hinj : Function.Injective embed := by
    rintro (_ | ⟨p₁, q₁⟩) (_ | ⟨p₂, q₂⟩) heq
    · rfl
    · exact absurd heq (rotationFaceOf_rectGridOuterDart_ne_interior a b hb p₂ q₂)
    · exact absurd heq.symm (rotationFaceOf_rectGridOuterDart_ne_interior a b hb p₁ q₁)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (rotationFaceOf_rectGridInteriorDart_inj a b heq)
      rfl
  have hFle : a * b + 1 ≤ Fintype.card (RotationFace G ρ) := by
    have hle := Fintype.card_le_of_injective embed hinj
    simpa [Fintype.card_option, Fintype.card_prod, Fintype.card_fin] using hle
  have hV : Fintype.card (∀ i : Fin 2, Fin (![a, b] i + 1)) = (a + 1) * (b + 1) := by
    rw [card_gridGraph_vertex, Fin.prod_univ_two]; rfl
  have hE := card_edgeFinset_gridGraph_two a b
  have heul := euler_formula_of_isGraphRotation (connected_gridGraph ![a, b])
    ⟨rectGridOuterDart a b hb⟩ (isGraphRotation_rectGridPlanarRotation a b)
  change (Fintype.card (∀ i : Fin 2, Fin (![a, b] i + 1)) : ℤ) - G.edgeFinset.card +
      Fintype.card (RotationFace G ρ) = 2 - 2 * (rotationGenus G ρ : ℤ) at heul
  rw [hV, hE] at heul
  have halg : (((a + 1) * (b + 1) : ℕ) : ℤ) - ((a * (b + 1) + (a + 1) * b : ℕ) : ℤ) +
      ((a * b + 1 : ℕ) : ℤ) = 2 := by push_cast; ring
  omega

/-- Exact face count `a * b + 1` for `Combinatorics.Grid.rectGridPlanarRotation a b` when
`1 ≤ b`. -/
theorem card_rotationFace_rectGridPlanarRotation (a b : ℕ) (hb : 1 ≤ b) :
    Fintype.card (SimpleGraph.RotationFace (gridGraph ![a, b]) (rectGridPlanarRotation a b)) =
      a * b + 1 :=
  (rectGrid_face_euler a b hb).1

/-- `Combinatorics.Grid.rectGridPlanarRotation a b` has rotation genus `0` whenever `1 ≤ b`. -/
theorem rotationGenus_rectGridPlanarRotation (a b : ℕ) (hb : 1 ≤ b) :
    SimpleGraph.rotationGenus (gridGraph ![a, b]) (rectGridPlanarRotation a b) = 0 :=
  (rectGrid_face_euler a b hb).2

private lemma rectGrid_embed_bijective (a b : ℕ) (hb : 1 ≤ b) :
    Function.Bijective (fun x : Option (Fin a × Fin b) ↦ match x with
      | none => rotationFaceOf (gridGraph ![a, b]) (rectGridPlanarRotation a b)
          (rectGridOuterDart a b hb)
      | some (p, q) => rotationFaceOf (gridGraph ![a, b]) (rectGridPlanarRotation a b)
          (rectGridInteriorDart a b p q)) := by
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, ?_⟩
  · rintro (_ | ⟨p₁, q₁⟩) (_ | ⟨p₂, q₂⟩) heq
    · rfl
    · exact absurd heq (rotationFaceOf_rectGridOuterDart_ne_interior a b hb p₂ q₂)
    · exact absurd heq.symm (rotationFaceOf_rectGridOuterDart_ne_interior a b hb p₁ q₁)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (rotationFaceOf_rectGridInteriorDart_inj a b heq)
      rfl
  · rw [card_rotationFace_rectGridPlanarRotation a b hb]
    simp [Fintype.card_option, Fintype.card_prod, Fintype.card_fin]

/-- Every face of `Combinatorics.Grid.rectGridPlanarRotation a b` other than the outer face has
degree `4`. -/
theorem rotationFaceDegree_rectGridPlanarRotation_ne_outer (a b : ℕ) (hb : 1 ≤ b)
    {f : SimpleGraph.RotationFace (gridGraph ![a, b]) (rectGridPlanarRotation a b)}
    (hf : f ≠ SimpleGraph.rotationFaceOf (gridGraph ![a, b]) (rectGridPlanarRotation a b)
      (rectGridOuterDart a b hb)) :
    SimpleGraph.rotationFaceDegree (gridGraph ![a, b]) (rectGridPlanarRotation a b) f = 4 := by
  obtain ⟨x, rfl⟩ := (rectGrid_embed_bijective a b hb).2 f
  rcases x with _ | ⟨p, q⟩
  · exact absurd rfl hf
  · exact rotationFaceDegree_rectGridInteriorDart a b p q

/-- The outer boundary face of `Combinatorics.Grid.rectGridPlanarRotation a b` has degree
`2 * a + 2 * b`. -/
theorem rotationFaceDegree_rectGridOuterDart (a b : ℕ) (hb : 1 ≤ b) :
    SimpleGraph.rotationFaceDegree (gridGraph ![a, b]) (rectGridPlanarRotation a b)
      (SimpleGraph.rotationFaceOf (gridGraph ![a, b]) (rectGridPlanarRotation a b)
        (rectGridOuterDart a b hb)) = 2 * a + 2 * b := by
  let G := gridGraph ![a, b]; let ρ := rectGridPlanarRotation a b
  let f₀ := rotationFaceOf G ρ (rectGridOuterDart a b hb)
  have hsum := sum_rotationFaceDegree_eq_two_mul_card_edges G ρ
  rw [← Finset.add_sum_erase Finset.univ (rotationFaceDegree G ρ) (Finset.mem_univ f₀)] at hsum
  have hother : ∑ f ∈ Finset.univ.erase f₀, rotationFaceDegree G ρ f =
      (Fintype.card (RotationFace G ρ) - 1) * 4 := by
    calc ∑ f ∈ Finset.univ.erase f₀, rotationFaceDegree G ρ f
        = ∑ _f ∈ Finset.univ.erase f₀, (4 : ℕ) :=
          Finset.sum_congr rfl fun f hf ↦
            rotationFaceDegree_rectGridPlanarRotation_ne_outer a b hb (Finset.ne_of_mem_erase hf)
      _ = (Finset.univ.erase f₀).card * 4 := by
          rw [Finset.sum_const, smul_eq_mul]
      _ = (Fintype.card (RotationFace G ρ) - 1) * 4 := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ f₀), Finset.card_univ]
  rw [hother] at hsum
  dsimp only [G, ρ] at hsum
  rw [card_rotationFace_rectGridPlanarRotation a b hb, card_edgeFinset_gridGraph_two a b] at hsum
  have hE2 : 2 * (a * (b + 1) + (a + 1) * b) = 4 * (a * b) + 2 * a + 2 * b := by ring
  have hF4 : (a * b + 1 - 1) * 4 = 4 * (a * b) := by simp [Nat.mul_comm]
  linarith [hsum, hE2, hF4]

end RectGridPlanar

end Combinatorics.Grid
