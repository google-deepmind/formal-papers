module

public import PaperLib.Combinatorics.Grid.GridGraph
public import PaperLib.Combinatorics.SurfaceEmbedding.AlternatingGluing

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# All-Odd 3D Grid Rotation Systems, Boundary Walls, and White's Theorem 4

This module constructs the explicit $6$-slot rotation system
`Combinatorics.Grid.allOddCubeRotation` and its `SimpleGraph.DoubleFourCyclePacking` on all-odd
$3$-dimensional grids, provides the $4$-cycle boundary wall face API, and proves White's (1970)
quadrilateral genus theorem for $k$-dimensional grids with at least three odd parameters.

## Main declarations

- `Combinatorics.Grid.allOddCubeRotation`,
  `Combinatorics.Grid.isGraphRotation_allOddCubeRotation`,
  `Combinatorics.Grid.rotationFaceDegree_allOddCubeRotation`,
  `Combinatorics.Grid.allOddCubePacking`: all-odd $3$-dimensional rotation system and packing.
- `Combinatorics.Grid.allOddWall0Dart`, `Combinatorics.Grid.allOddWall1Dart`,
  `Combinatorics.Grid.allOddWall2Dart` with boundary-wall trajectories, injectivity, and
  pairwise disjointness.
- `Combinatorics.Grid.admitsQuadrilateralEmbedding_gridGraph_three_odd`,
  `Combinatorics.Grid.graphGenus_gridGraph_three_odd`,
  `Combinatorics.Grid.admitsQuadrilateralEmbedding_gridGraph_of_three_odd`,
  `Combinatorics.Grid.graphGenus_gridGraph_of_three_odd`: White's Theorem 4 under standard Lean
  axioms.

## References

* Christian Millichap, Fabian Salinas, *Embedding Grid Graphs on Surfaces*, arXiv:2104.12270
  (2021) (source licensed under CC BY 4.0).
-/

public section

namespace Combinatorics.Grid

open SimpleGraph Equiv Equiv.Perm

/-! ### 1. Slot Helpers -/

section SharedHelpers
private lemma fin3_cases (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by revert i; decide

private lemma fin4_cases (s : Fin 4) : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 := by revert s; decide

private lemma fin6_cases (s : Fin 6) : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 ∨ s = 5 := by
  revert s; decide

private lemma fin3_eq {α : Fin 3 → ℕ} {x y : ∀ i : Fin 3, Fin (α i + 1)}
    (h0 : (x 0).val = (y 0).val) (h1 : (x 1).val = (y 1).val) (h2 : (x 2).val = (y 2).val) :
    x = y :=
  funext fun j ↦ Fin.ext <| by rcases fin3_cases j with rfl | rfl | rfl <;> assumption

private def update3 {α : Fin 3 → ℕ} (x : ∀ i : Fin 3, Fin (α i + 1))
    (i : Fin 3) (v : ℕ) (hv : v < α i + 1) : ∀ j : Fin 3, Fin (α j + 1) :=
  fun j ↦ if h : j = i then ⟨v, h ▸ hv⟩ else x j

private lemma update3_val {α : Fin 3 → ℕ} (x : ∀ i : Fin 3, Fin (α i + 1))
    (i j : Fin 3) (v : ℕ) (hv : v < α i + 1) :
    (update3 x i v hv j).val = if j = i then v else (x j).val := by
  by_cases h : j = i
  · subst h; simp [update3]
  · simp [update3, h]

private lemma gridGraph_adj_update3 {α : Fin 3 → ℕ} (x : ∀ i : Fin 3, Fin (α i + 1))
    (i : Fin 3) (v : ℕ) (hv : v < α i + 1) (hadj : (x i).val + 1 = v ∨ v + 1 = (x i).val) :
    (gridGraph α).Adj x (update3 x i v hv) := by
  rw [gridGraph_adj]; refine ⟨i, ?_, fun j hj ↦ Fin.ext ?_⟩
  · rw [SimpleGraph.pathGraph_adj]; simpa [update3_val] using hadj
  · rw [update3_val, ite_eq_right_iff.mpr fun h ↦ absurd h hj]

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

private lemma exists_fin4_pair (p₀ p₁ : Prop) :
    ∃ k : Fin 4, ((k = 0 ∨ k = 3) ↔ p₀) ∧ ((k = 0 ∨ k = 1) ↔ p₁) := by
  classical
  by_cases h₀ : p₀ <;> by_cases h₁ : p₁
  · exact ⟨0, by simp [h₀], by simp [h₁]⟩
  · exact ⟨3, by simp [h₀], by simp [h₁]⟩
  · exact ⟨1, by simp [h₀], by simp [h₁]⟩
  · exact ⟨2, by simp [h₀], by simp [h₁]⟩

private structure Grid3DSlot (α : Fin 3 → ℕ) (N : ℕ) where
  avail : (∀ i : Fin 3, Fin (α i + 1)) → Fin N → Bool
  parity : (∀ i : Fin 3, Fin (α i + 1)) → Bool
  nextSlot : (∀ i : Fin 3, Fin (α i + 1)) → Fin N → Fin N
  prevSlot : (∀ i : Fin 3, Fin (α i + 1)) → Fin N → Fin N
  oppSlot : Fin N → Fin N
  slotAxis : Fin N → Fin 3
  flipVal : Fin N → ℕ → ℕ
  dartSlot : (gridGraph α).Dart → Fin N
  laws : ∀ x s, avail x s = true → avail x (nextSlot x s) = true ∧
    avail x (prevSlot x s) = true ∧ prevSlot x (nextSlot x s) = s ∧ nextSlot x (prevSlot x s) = s
  reach : ∀ x s₁ s₂, avail x s₁ = true → avail x s₂ = true →
    ∃ t : ℕ, (if parity x then nextSlot x else prevSlot x)^[t] s₁ = s₂
  avail_dart : ∀ d : (gridGraph α).Dart, avail d.fst (dartSlot d) = true
  dartSlot_symm : ∀ d : (gridGraph α).Dart, dartSlot d.symm = oppSlot (dartSlot d)
  flip_lt : ∀ x s, avail x s = true → flipVal s (x (slotAxis s)).val < α (slotAxis s) + 1
  flip_adj : ∀ x s, avail x s = true → (x (slotAxis s)).val + 1 = flipVal s (x (slotAxis s)).val
    ∨ flipVal s (x (slotAxis s)).val + 1 = (x (slotAxis s)).val
  dartSlot_mk : ∀ x s (hs : avail x s = true),
    dartSlot ⟨(x, update3 x (slotAxis s) (flipVal s (x (slotAxis s)).val) (flip_lt x s hs)),
      gridGraph_adj_update3 x (slotAxis s) _ (flip_lt x s hs) (flip_adj x s hs)⟩ = s
  mk_eta : ∀ d : (gridGraph α).Dart,
    (⟨(d.fst, update3 d.fst (slotAxis (dartSlot d))
        (flipVal (dartSlot d) (d.fst (slotAxis (dartSlot d))).val)
        (flip_lt d.fst (dartSlot d) (avail_dart d))),
      gridGraph_adj_update3 d.fst (slotAxis (dartSlot d)) _
        (flip_lt d.fst (dartSlot d) (avail_dart d))
        (flip_adj d.fst (dartSlot d) (avail_dart d))⟩ : (gridGraph α).Dart) = d

private def Grid3DSlot.mkDart {α : Fin 3 → ℕ} {N : ℕ} (G : Grid3DSlot α N)
    (x : ∀ i : Fin 3, Fin (α i + 1)) (s : Fin N) (hs : G.avail x s = true) :
    (gridGraph α).Dart :=
  ⟨(x, update3 x (G.slotAxis s) (G.flipVal s (x (G.slotAxis s)).val) (G.flip_lt x s hs)),
    gridGraph_adj_update3 x (G.slotAxis s) _ (G.flip_lt x s hs) (G.flip_adj x s hs)⟩

private lemma Grid3DSlot.mkDart_fst {α : Fin 3 → ℕ} {N : ℕ} (G : Grid3DSlot α N)
    (x : ∀ i : Fin 3, Fin (α i + 1)) (s : Fin N) (hs : G.avail x s = true) :
    (G.mkDart x s hs).fst = x := rfl

private lemma Grid3DSlot.mkDart_snd_val {α : Fin 3 → ℕ} {N : ℕ} (G : Grid3DSlot α N)
    (x : ∀ i : Fin 3, Fin (α i + 1)) (s : Fin N) (hs : G.avail x s = true) (j : Fin 3) :
    ((G.mkDart x s hs).snd j).val =
      if j = G.slotAxis s then G.flipVal s (x (G.slotAxis s)).val else (x j).val :=
  update3_val x (G.slotAxis s) j _ (G.flip_lt x s hs)

private lemma Grid3DSlot.mkDart_snd_eq {α : Fin 3 → ℕ} {N : ℕ} (G : Grid3DSlot α N)
    (x : ∀ i : Fin 3, Fin (α i + 1)) (s : Fin N) (hs : G.avail x s = true)
    {j : Fin 3} (hj : j = G.slotAxis s) :
    ((G.mkDart x s hs).snd j).val = G.flipVal s (x j).val := by subst hj; simp [G.mkDart_snd_val]

private lemma Grid3DSlot.mkDart_snd_ne {α : Fin 3 → ℕ} {N : ℕ} (G : Grid3DSlot α N)
    (x : ∀ i : Fin 3, Fin (α i + 1)) (s : Fin N) (hs : G.avail x s = true)
    {j : Fin 3} (hj : j ≠ G.slotAxis s) :
    ((G.mkDart x s hs).snd j).val = (x j).val := by simp [G.mkDart_snd_val, hj]

private lemma Grid3DSlot.dartSlot_mkDart {α : Fin 3 → ℕ} {N : ℕ} (G : Grid3DSlot α N)
    (x : ∀ i : Fin 3, Fin (α i + 1)) (s : Fin N) (hs : G.avail x s = true) :
    G.dartSlot (G.mkDart x s hs) = s := G.dartSlot_mk x s hs

private lemma Grid3DSlot.mkDart_eta {α : Fin 3 → ℕ} {N : ℕ} (G : Grid3DSlot α N)
    (d : (gridGraph α).Dart) : G.mkDart d.fst (G.dartSlot d) (G.avail_dart d) = d := G.mk_eta d

private lemma Grid3DSlot.mkDart_congr {α : Fin 3 → ℕ} {N : ℕ} (G : Grid3DSlot α N)
    {x₁ x₂ : ∀ i : Fin 3, Fin (α i + 1)} (hx : x₁ = x₂) {s₁ s₂ : Fin N} (hs : s₁ = s₂)
    (h₁ : G.avail x₁ s₁ = true) (h₂ : G.avail x₂ s₂ = true) :
    G.mkDart x₁ s₁ h₁ = G.mkDart x₂ s₂ h₂ := by subst hx hs; rfl

private def Grid3DSlot.stepSlot {α : Fin 3 → ℕ} {N : ℕ} (G : Grid3DSlot α N)
    (x : ∀ i : Fin 3, Fin (α i + 1)) (s : Fin N) : Fin N :=
  if G.parity x then G.nextSlot x s else G.prevSlot x s

private def Grid3DSlot.unstepSlot {α : Fin 3 → ℕ} {N : ℕ} (G : Grid3DSlot α N)
    (x : ∀ i : Fin 3, Fin (α i + 1)) (s : Fin N) : Fin N :=
  if G.parity x then G.prevSlot x s else G.nextSlot x s

private lemma Grid3DSlot.step_laws {α : Fin 3 → ℕ} {N : ℕ} (G : Grid3DSlot α N)
    (x : ∀ i : Fin 3, Fin (α i + 1)) {s : Fin N} (hs : G.avail x s = true) :
    G.avail x (G.stepSlot x s) = true ∧ G.avail x (G.unstepSlot x s) = true ∧
    G.unstepSlot x (G.stepSlot x s) = s ∧ G.stepSlot x (G.unstepSlot x s) = s := by
  have h := G.laws x s hs; dsimp only [Grid3DSlot.stepSlot, Grid3DSlot.unstepSlot]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> split_ifs <;> simp [h]

private def Grid3DSlot.rot {α : Fin 3 → ℕ} {N : ℕ} (G : Grid3DSlot α N) :
    Perm (gridGraph α).Dart where
  toFun d := G.mkDart d.fst (G.stepSlot d.fst (G.dartSlot d))
    (G.step_laws d.fst (G.avail_dart d)).1
  invFun d := G.mkDart d.fst (G.unstepSlot d.fst (G.dartSlot d))
    (G.step_laws d.fst (G.avail_dart d)).2.1
  left_inv d := (G.mkDart_congr (G.mkDart_fst _ _ _)
    (by rw [G.mkDart_fst, G.dartSlot_mkDart]; exact (G.step_laws d.fst (G.avail_dart d)).2.2.1)
    _ (G.avail_dart d)).trans (G.mkDart_eta d)
  right_inv d := (G.mkDart_congr (G.mkDart_fst _ _ _)
    (by rw [G.mkDart_fst, G.dartSlot_mkDart]; exact (G.step_laws d.fst (G.avail_dart d)).2.2.2)
    _ (G.avail_dart d)).trans (G.mkDart_eta d)

private lemma Grid3DSlot.isGraphRotation {α : Fin 3 → ℕ} {N : ℕ} (G : Grid3DSlot α N) :
    IsGraphRotation (gridGraph α) G.rot := by
  have hpow : ∀ (t : ℕ) (d : (gridGraph α).Dart), ((G.rot ^ t) d).fst = d.fst ∧
      G.dartSlot ((G.rot ^ t) d) = (G.stepSlot d.fst)^[t] (G.dartSlot d) := fun t d ↦ by
    induction t with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', Perm.mul_apply]; refine ⟨ih.1, ?_⟩
      change G.dartSlot (G.mkDart _ _ (G.step_laws _ (G.avail_dart _)).1) = _
      rw [G.dartSlot_mkDart, ih.1, ih.2, Function.iterate_succ_apply']
  refine isGraphRotation_of_step G.rot (fun _ ↦ rfl) (fun _ ↦ rfl) (fun d₁ d₂ hfst ↦ ?_)
  obtain ⟨t, ht⟩ := G.reach d₁.fst (G.dartSlot d₁) (G.dartSlot d₂)
    (G.avail_dart d₁) (hfst ▸ G.avail_dart d₂)
  have hstep : G.stepSlot d₁.fst =
      if G.parity d₁.fst then G.nextSlot d₁.fst else G.prevSlot d₁.fst :=
    funext fun _ ↦ by dsimp [Grid3DSlot.stepSlot]; split_ifs <;> rfl
  have hp := hpow t d₁
  refine ⟨t, (G.mkDart_eta ((G.rot ^ t) d₁)).symm.trans <|
    (G.mkDart_congr hp.1 (hp.2.trans (by rw [hstep]; exact ht))
      (G.avail_dart _) (hfst ▸ G.avail_dart d₂)).trans <|
    (G.mkDart_congr hfst rfl (hfst ▸ G.avail_dart d₂) (G.avail_dart d₂)).trans (G.mkDart_eta d₂)⟩

private lemma Grid3DSlot.dartSlot_facePerm {α : Fin 3 → ℕ} {N : ℕ} (G : Grid3DSlot α N)
    (d : (gridGraph α).Dart) :
    G.dartSlot (rotationFacePerm (gridGraph α) G.rot d) =
      G.unstepSlot d.snd (G.oppSlot (G.dartSlot d)) := by
  rw [rotationFacePerm_apply]
  change G.dartSlot (G.mkDart d.symm.fst (G.unstepSlot d.symm.fst (G.dartSlot d.symm))
    (G.step_laws _ (G.avail_dart _)).2.1) = _
  rw [G.dartSlot_mkDart, G.dartSlot_symm]; rfl

private lemma Grid3DSlot.facePerm_mk {α : Fin 3 → ℕ} {N : ℕ} (G : Grid3DSlot α N)
    {x x' : ∀ i : Fin 3, Fin (α i + 1)} {s s' : Fin N}
    (hs : G.avail x s = true) (hs' : G.avail x' s' = true)
    (hx : (G.mkDart x s hs).snd = x') (hstep : G.unstepSlot x' (G.oppSlot s) = s') :
    rotationFacePerm (gridGraph α) G.rot (G.mkDart x s hs) = G.mkDart x' s' hs' := by
  rw [rotationFacePerm_apply]
  change G.mkDart (G.mkDart x s hs).symm.fst _
    (G.step_laws _ (G.avail_dart _)).2.1 = G.mkDart x' s' hs'
  have hfst : (G.mkDart x s hs).symm.fst = x' := hx
  exact G.mkDart_congr hfst (by rw [hfst, G.dartSlot_symm, G.dartSlot_mkDart, hstep]) _ hs'

private lemma Grid3DSlot.fourFace_of_cycle {α : Fin 3 → ℕ} {N : ℕ} (G : Grid3DSlot α N)
    {x₀ x₁ x₂ x₃ : ∀ i : Fin 3, Fin (α i + 1)} {s₀ s₁ s₂ s₃ : Fin N}
    (hs₀ : G.avail x₀ s₀ = true) (hs₁ : G.avail x₁ s₁ = true)
    (hs₂ : G.avail x₂ s₂ = true) (hs₃ : G.avail x₃ s₃ = true)
    (hx₁ : (G.mkDart x₀ s₀ hs₀).snd = x₁) (hx₂ : (G.mkDart x₁ s₁ hs₁).snd = x₂)
    (hx₃ : (G.mkDart x₂ s₂ hs₂).snd = x₃) (hx₄ : (G.mkDart x₃ s₃ hs₃).snd = x₀)
    (hu₁ : G.unstepSlot x₁ (G.oppSlot s₀) = s₁) (hu₂ : G.unstepSlot x₂ (G.oppSlot s₁) = s₂)
    (hu₃ : G.unstepSlot x₃ (G.oppSlot s₂) = s₃) (hu₄ : G.unstepSlot x₀ (G.oppSlot s₃) = s₀)
    (hne₁ : x₁ ≠ x₀) (hne₂ : x₂ ≠ x₀) :
    let φ := rotationFacePerm (gridGraph α) G.rot; let d := G.mkDart x₀ s₀ hs₀
    φ d = G.mkDart x₁ s₁ hs₁ ∧ (φ ^ 2) d = G.mkDart x₂ s₂ hs₂ ∧
      (φ ^ 3) d = G.mkDart x₃ s₃ hs₃ ∧ (φ ^ 4) d = d ∧ φ d ≠ d ∧ (φ ^ 2) d ≠ d := by
  intro φ d
  have h1 := G.facePerm_mk hs₀ hs₁ hx₁ hu₁; have h2 := G.facePerm_mk hs₁ hs₂ hx₂ hu₂
  have h3 := G.facePerm_mk hs₂ hs₃ hx₃ hu₃; have h4 := G.facePerm_mk hs₃ hs₀ hx₄ hu₄
  have hφ2 : (φ ^ 2) d = G.mkDart x₂ s₂ hs₂ := by rw [pow_two, Perm.mul_apply, h1, h2]
  have hφ3 : (φ ^ 3) d = G.mkDart x₃ s₃ hs₃ := by rw [pow_succ', Perm.mul_apply, hφ2, h3]
  have hφ4 : (φ ^ 4) d = d := by rw [pow_succ', Perm.mul_apply, hφ3, h4]
  refine ⟨h1, hφ2, hφ3, hφ4, fun heq ↦ hne₁ ?_, fun heq ↦ hne₂ ?_⟩
  · have hv := congrArg (fun z : (gridGraph α).Dart ↦ z.fst) heq; rwa [h1] at hv
  · have hv := congrArg (fun z : (gridGraph α).Dart ↦ z.fst) heq; rwa [hφ2] at hv

private lemma Grid3DSlot.faceDegree_eq_four {α : Fin 3 → ℕ} {N : ℕ} (G : Grid3DSlot α N)
    (d : (gridGraph α).Dart)
    (h : let φ := rotationFacePerm (gridGraph α) G.rot
      (φ ^ 4) d = d ∧ φ d ≠ d ∧ (φ ^ 2) d ≠ d) :
    rotationFaceDegree (gridGraph α) G.rot (rotationFaceOf (gridGraph α) G.rot d) = 4 := by
  rw [rotationFaceDegree_eq_minimalPeriod]
  exact minimalPeriod_eq_four_of_perm _ d h.1 h.2.1 h.2.2

end SharedHelpers

/-! ### 2. All-Odd 3D Grid Rotation System and Double Four-Cycle Packing -/

section AllOddCube

private def cubeSlotAxis : Fin 6 → Fin 3 | 0 => 0 | 1 => 2 | 2 => 1 | 3 => 0 | 4 => 2 | 5 => 1

private def cubeSlotIsEven : Fin 6 → Bool
  | 0 => true | 1 => false | 2 => true | 3 => false | 4 => true | 5 => false

private def cubeSlotAvail (m : Bool × Bool × Bool) : Fin 6 → Bool
  | 0 => true | 1 => m.1 | 2 => true | 3 => m.2.1 | 4 => true | 5 => m.2.2

private def cubeNextSlot (m : Bool × Bool × Bool) (s : Fin 6) : Fin 6 :=
  if cubeSlotAvail m (s + 1) then s + 1 else s + 2

private def cubePrevSlot (m : Bool × Bool × Bool) (s : Fin 6) : Fin 6 :=
  if cubeSlotAvail m (s + 5) then s + 5 else s + 4

private lemma cubeSlot_laws : ∀ (m : Bool × Bool × Bool) (s : Fin 6), cubeSlotAvail m s = true →
    cubeSlotAvail m (cubeNextSlot m s) = true ∧ cubeSlotAvail m (cubePrevSlot m s) = true ∧
    cubePrevSlot m (cubeNextSlot m s) = s ∧ cubeNextSlot m (cubePrevSlot m s) = s := by decide

private lemma cubeReach_next : ∀ (m : Bool × Bool × Bool) (s₁ s₂ : Fin 6),
    cubeSlotAvail m s₁ = true → cubeSlotAvail m s₂ = true →
    ∃ t : Fin 6, (cubeNextSlot m)^[t.val] s₁ = s₂ := by decide

private lemma cubeReach_prev : ∀ (m : Bool × Bool × Bool) (s₁ s₂ : Fin 6),
    cubeSlotAvail m s₁ = true → cubeSlotAvail m s₂ = true →
    ∃ t : Fin 6, (cubePrevSlot m)^[t.val] s₁ = s₂ := by decide

private lemma cubeSlotAvail_of_even : ∀ (m : Bool × Bool × Bool) (s : Fin 6),
    cubeSlotIsEven s = true → cubeSlotAvail m s = true := by decide

private lemma cubeOdd_next_prev : ∀ (m : Bool × Bool × Bool) (s : Fin 6),
    cubeSlotIsEven s = false →
    cubeSlotIsEven (cubeNextSlot m s) = true ∧ cubeSlotIsEven (cubePrevSlot m s) = true := by
  decide

private lemma cubeSlotIsEven_shift : ∀ s : Fin 6, cubeSlotIsEven s = true →
    cubeSlotIsEven (s + 2) = true ∧ cubeSlotIsEven (s + 4) = true := by decide

private lemma cubeEven_axes : ∀ (m : Bool × Bool × Bool) (s : Fin 6), cubeSlotIsEven s = true →
    cubeSlotAxis (cubeNextSlot m s) ≠ cubeSlotAxis s ∧
    cubeSlotAxis (cubePrevSlot m s) ≠ cubeSlotAxis s ∧
    cubeSlotAxis (s + 1) ≠ cubeSlotAxis s ∧ cubeSlotAxis (s + 5) ≠ cubeSlotAxis s ∧
    cubeSlotIsEven (s + 1) = false ∧ cubeSlotIsEven (s + 5) = false ∧
    cubeSlotAxis (s + 2) ≠ cubeSlotAxis (s + 1) ∧
    cubeSlotAxis (s + 4) ≠ cubeSlotAxis (s + 5) := by decide

private lemma cubeCongr_laws : ∀ (m₁ m₂ : Bool × Bool × Bool) (s : Fin 6),
    (cubeSlotAvail m₁ (s + 1) = cubeSlotAvail m₂ (s + 1) → cubeNextSlot m₁ s = cubeNextSlot m₂ s ∧
      (cubeSlotIsEven s = true → cubePrevSlot m₂ (cubeNextSlot m₁ s) = s)) ∧
    (cubeSlotAvail m₁ (s + 5) = cubeSlotAvail m₂ (s + 5) → cubePrevSlot m₁ s = cubePrevSlot m₂ s ∧
      (cubeSlotIsEven s = true → cubeNextSlot m₂ (cubePrevSlot m₁ s) = s)) := by decide

private def cubeAvail (α : Fin 3 → ℕ) (x : ∀ i : Fin 3, Fin (α i + 1)) : Bool × Bool × Bool :=
  (decide (0 < (x 2).val ∧ (x 2).val < α 2),
   decide (0 < (x 0).val ∧ (x 0).val < α 0),
   decide (0 < (x 1).val ∧ (x 1).val < α 1))

private def cubeParity {α : Fin 3 → ℕ} (x : ∀ i : Fin 3, Fin (α i + 1)) : Bool :=
  decide (((x 0).val + (x 1).val + (x 2).val) % 2 = 0)

private def cubeDartSlot {α : Fin 3 → ℕ} (d : (gridGraph α).Dart) : Fin 6 :=
  if (d.fst 0).val ≠ (d.snd 0).val then if min (d.fst 0).val (d.snd 0).val % 2 = 0 then 0 else 3
  else if (d.fst 1).val ≠ (d.snd 1).val then
    if min (d.fst 1).val (d.snd 1).val % 2 = 0 then 2 else 5
  else if min (d.fst 2).val (d.snd 2).val % 2 = 0 then 4 else 1

private lemma cubeDartSlot_symm {α : Fin 3 → ℕ} (d : (gridGraph α).Dart) :
    cubeDartSlot d.symm = cubeDartSlot d := by
  rw [cubeDartSlot, cubeDartSlot, show d.symm.fst = d.snd from rfl,
    show d.symm.snd = d.fst from rfl]
  simp only [ne_comm, Nat.min_comm]

private lemma cubeSlotAvail_odd_iff {α : Fin 3 → ℕ} (x : ∀ i : Fin 3, Fin (α i + 1))
    {s : Fin 6} (hs : cubeSlotIsEven s = false) :
    cubeSlotAvail (cubeAvail α x) s = true ↔
      0 < (x (cubeSlotAxis s)).val ∧ (x (cubeSlotAxis s)).val < α (cubeSlotAxis s) := by
  rcases fin6_cases s with rfl | rfl | rfl | rfl | rfl | rfl <;>
    first | exact absurd hs (by decide) | simp [cubeSlotAvail, cubeAvail, cubeSlotAxis]

private lemma cubeDartSlot_eq_cases {α : Fin 3 → ℕ} (d : (gridGraph α).Dart) :
    let i := cubeSlotAxis (cubeDartSlot d)
    ((d.fst i).val + 1 = (d.snd i).val ∨ (d.snd i).val + 1 = (d.fst i).val) ∧
    (∀ j : Fin 3, j ≠ i → d.fst j = d.snd j) ∧
    min (d.fst i).val (d.snd i).val % 2 = (if cubeSlotIsEven (cubeDartSlot d) then 0 else 1) := by
  obtain ⟨i, hi, heq⟩ := gridGraph_adj.mp d.adj; rw [SimpleGraph.pathGraph_adj] at hi
  have hslot : ∃ s₀ s₁ : Fin 6, cubeSlotAxis s₀ = i ∧ cubeSlotAxis s₁ = i ∧
      cubeSlotIsEven s₀ = true ∧ cubeSlotIsEven s₁ = false ∧
      cubeDartSlot d = if min (d.fst i).val (d.snd i).val % 2 = 0 then s₀ else s₁ := by
    rcases fin3_cases i with rfl | rfl | rfl
    · exact ⟨0, 3, rfl, rfl, rfl, rfl,
        by rw [cubeDartSlot, ite_eq_left_iff.mpr fun hc ↦ absurd (by omega) hc]⟩
    · have h0 := congrArg Fin.val (heq 0 (by decide))
      exact ⟨2, 5, rfl, rfl, rfl, rfl, by
        rw [cubeDartSlot, ite_eq_right_iff.mpr fun hc ↦ absurd h0 hc,
          ite_eq_left_iff.mpr fun hc ↦ absurd (by omega) hc]⟩
    · have h0 := congrArg Fin.val (heq 0 (by decide))
      have h1 := congrArg Fin.val (heq 1 (by decide))
      exact ⟨4, 1, rfl, rfl, rfl, rfl, by
        rw [cubeDartSlot, ite_eq_right_iff.mpr fun hc ↦ absurd h0 hc,
          ite_eq_right_iff.mpr fun hc ↦ absurd h1 hc]⟩
  obtain ⟨s₀, s₁, _, _, he0, he1, hs⟩ := hslot
  have hax : cubeSlotAxis (cubeDartSlot d) = i := by rw [hs]; split_ifs <;> assumption
  have hm : min (d.fst i).val (d.snd i).val % 2 =
      if cubeSlotIsEven (cubeDartSlot d) then 0 else 1 := by
    by_cases h : min (d.fst i).val (d.snd i).val % 2 = 0 <;>
      [simp [hs, h, he0]; (simp [hs, h, he1]; omega)]
  exact ⟨by rwa [hax], fun k hk ↦ heq k (hax ▸ hk), by rwa [hax]⟩

private lemma cubeSlotAvail_dart {α : Fin 3 → ℕ} (hodd : ∀ i, α i % 2 = 1)
    (d : (gridGraph α).Dart) : cubeSlotAvail (cubeAvail α d.fst) (cubeDartSlot d) = true := by
  obtain ⟨_, _, hm⟩ := cubeDartSlot_eq_cases d; cases hev : cubeSlotIsEven (cubeDartSlot d)
  · rw [cubeSlotAvail_odd_iff _ hev]
    have := (d.fst (cubeSlotAxis (cubeDartSlot d))).isLt
    have := (d.snd (cubeSlotAxis (cubeDartSlot d))).isLt
    have := hodd (cubeSlotAxis (cubeDartSlot d))
    simp only [hev, Bool.false_eq_true, ↓reduceIte] at hm; omega
  · exact cubeSlotAvail_of_even _ _ hev

private def cubeFlipVal (s : Fin 6) (v : ℕ) : ℕ :=
  if cubeSlotIsEven s then (if v % 2 = 0 then v + 1 else v - 1)
  else (if v % 2 = 1 then v + 1 else v - 1)

private lemma cubeFlipVal_twice (s : Fin 6) (v : ℕ) (hv : cubeSlotIsEven s = true ∨ 0 < v) :
    cubeFlipVal s (cubeFlipVal s v) = v := by
  rcases fin6_cases s with rfl | rfl | rfl | rfl | rfl | rfl <;>
    dsimp [cubeFlipVal, cubeSlotIsEven] at hv ⊢ <;> split_ifs <;> omega

private lemma cubeFlipVal_ne (s : Fin 6) (v : ℕ) (hv : cubeSlotIsEven s = true ∨ 0 < v) :
    cubeFlipVal s v ≠ v := by
  rcases fin6_cases s with rfl | rfl | rfl | rfl | rfl | rfl <;>
    (dsimp [cubeFlipVal, cubeSlotIsEven] at hv ⊢
     simp only [Bool.false_eq_true, false_or, true_or] at hv) <;> split_ifs <;> omega

private lemma cubeFlipVal_two_mul (s : Fin 6) (hs : cubeSlotIsEven s = true) (n : ℕ) :
    cubeFlipVal s (2 * n) = 2 * n + 1 := by simp [cubeFlipVal, hs]

private lemma cubeFlipVal_two_mul_add_one (s : Fin 6) (hs : cubeSlotIsEven s = true) (n : ℕ) :
    cubeFlipVal s (2 * n + 1) = 2 * n := by simp [cubeFlipVal, hs]

private lemma cubeFlipVal_even_parity (s : Fin 6) (hs : cubeSlotIsEven s = true) (n d : ℕ)
    (hd : d = 0 ∨ d = 1) : cubeFlipVal s (2 * n + d) = 2 * n + (1 - d) := by
  rcases hd with rfl | rfl <;> simp [cubeFlipVal, hs]

private lemma cubeFlipVal_odd_two_mul_add_one (s : Fin 6) (hs : cubeSlotIsEven s = false)
    (n : ℕ) : cubeFlipVal s (2 * n + 1) = 2 * n + 2 := by simp [cubeFlipVal, hs]

private lemma cubeFlipVal_lt {α : Fin 3 → ℕ} (hodd : ∀ i, α i % 2 = 1)
    (x : ∀ i : Fin 3, Fin (α i + 1)) (s : Fin 6) (hs : cubeSlotAvail (cubeAvail α x) s = true) :
    cubeFlipVal s (x (cubeSlotAxis s)).val < α (cubeSlotAxis s) + 1 := by
  have := (x (cubeSlotAxis s)).isLt; have := hodd (cubeSlotAxis s); dsimp only [cubeFlipVal]
  cases hev : cubeSlotIsEven s
  · rw [cubeSlotAvail_odd_iff _ hev] at hs; simp only [Bool.false_eq_true, ↓reduceIte]
    split_ifs <;> omega
  · simp only [↓reduceIte]; split_ifs <;> omega

private lemma cubeFlipVal_adj {α : Fin 3 → ℕ} (x : ∀ i : Fin 3, Fin (α i + 1)) (s : Fin 6)
    (hs : cubeSlotAvail (cubeAvail α x) s = true) :
    (x (cubeSlotAxis s)).val + 1 = cubeFlipVal s (x (cubeSlotAxis s)).val ∨
      cubeFlipVal s (x (cubeSlotAxis s)).val + 1 = (x (cubeSlotAxis s)).val := by
  dsimp only [cubeFlipVal]; cases hev : cubeSlotIsEven s
  · rw [cubeSlotAvail_odd_iff _ hev] at hs; simp only [Bool.false_eq_true, ↓reduceIte]
    split_ifs <;> omega
  · simp only [↓reduceIte]; split_ifs <;> omega

private lemma cubeDartSlot_mk (α : Fin 3 → ℕ) (hodd : ∀ i, α i % 2 = 1)
    (x : ∀ i : Fin 3, Fin (α i + 1)) (s : Fin 6) (hs : cubeSlotAvail (cubeAvail α x) s = true) :
    cubeDartSlot ⟨(x, update3 x (cubeSlotAxis s) (cubeFlipVal s (x (cubeSlotAxis s)).val)
        (cubeFlipVal_lt hodd x s hs)),
      gridGraph_adj_update3 x (cubeSlotAxis s) _
        (cubeFlipVal_lt hodd x s hs) (cubeFlipVal_adj x s hs)⟩ = s := by
  have h0 := update3_val x (cubeSlotAxis s) 0 _ (cubeFlipVal_lt hodd x s hs)
  have h1 := update3_val x (cubeSlotAxis s) 1 _ (cubeFlipVal_lt hodd x s hs)
  have h2 := update3_val x (cubeSlotAxis s) 2 _ (cubeFlipVal_lt hodd x s hs)
  rw [cubeDartSlot]; dsimp only; rw [h0, h1, h2]
  rcases fin6_cases s with rfl | rfl | rfl | rfl | rfl | rfl <;>
    (try have hlt := (cubeSlotAvail_odd_iff x rfl).mp hs) <;>
    dsimp [cubeSlotAxis, cubeSlotIsEven, cubeFlipVal] at * <;>
    simp only [not_true_eq_false, ↓reduceIte] <;> split_ifs <;> first | rfl | omega

private lemma cube_mk_eta {α : Fin 3 → ℕ} (hodd : ∀ i, α i % 2 = 1) (d : (gridGraph α).Dart) :
    (⟨(d.fst, update3 d.fst (cubeSlotAxis (cubeDartSlot d))
        (cubeFlipVal (cubeDartSlot d) (d.fst (cubeSlotAxis (cubeDartSlot d))).val)
        (cubeFlipVal_lt hodd d.fst (cubeDartSlot d) (cubeSlotAvail_dart hodd d))),
      gridGraph_adj_update3 d.fst (cubeSlotAxis (cubeDartSlot d)) _
        (cubeFlipVal_lt hodd d.fst (cubeDartSlot d) (cubeSlotAvail_dart hodd d))
        (cubeFlipVal_adj d.fst (cubeDartSlot d) (cubeSlotAvail_dart hodd d))⟩ :
      (gridGraph α).Dart) = d := by
  refine Dart.ext _ _ (Prod.ext rfl (funext fun j ↦ Fin.ext ?_))
  dsimp only; rw [update3_val]; obtain ⟨_, heq, hm⟩ := cubeDartSlot_eq_cases d
  by_cases hj : j = cubeSlotAxis (cubeDartSlot d)
  · subst hj; simp only [↓reduceIte]
    cases hev : cubeSlotIsEven (cubeDartSlot d) <;>
      simp only [cubeFlipVal, hev, ↓reduceIte, Bool.false_eq_true] at hm ⊢ <;> split_ifs <;> omega
  · simp only [hj, ↓reduceIte]; exact congrArg Fin.val (heq j hj)

private abbrev cubeSlotSpec (α : Fin 3 → ℕ) (hodd : ∀ i, α i % 2 = 1) : Grid3DSlot α 6 where
  avail x := cubeSlotAvail (cubeAvail α x); parity := cubeParity
  nextSlot x := cubeNextSlot (cubeAvail α x); prevSlot x := cubePrevSlot (cubeAvail α x)
  oppSlot := id; slotAxis := cubeSlotAxis; flipVal := cubeFlipVal; dartSlot := cubeDartSlot
  laws x := cubeSlot_laws (cubeAvail α x)
  reach x s₁ s₂ h₁ h₂ := by
    cases hp : cubeParity x <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · obtain ⟨t, ht⟩ := cubeReach_prev (cubeAvail α x) s₁ s₂ h₁ h₂; exact ⟨t.val, ht⟩
    · obtain ⟨t, ht⟩ := cubeReach_next (cubeAvail α x) s₁ s₂ h₁ h₂; exact ⟨t.val, ht⟩
  avail_dart := cubeSlotAvail_dart hodd; dartSlot_symm := cubeDartSlot_symm
  flip_lt := cubeFlipVal_lt hodd; flip_adj := cubeFlipVal_adj
  dartSlot_mk := cubeDartSlot_mk α hodd; mk_eta := cube_mk_eta hodd

private abbrev mkCubeDart (α : Fin 3 → ℕ) (hodd : ∀ i, α i % 2 = 1) :=
  (cubeSlotSpec α hodd).mkDart

private lemma cubeAvail_even (α : Fin 3 → ℕ) (hodd : ∀ i, α i % 2 = 1)
    (x : ∀ i : Fin 3, Fin (α i + 1)) (s : Fin 6) (hs : cubeSlotIsEven s = true) :
    (cubeSlotSpec α hodd).avail x s = true := cubeSlotAvail_of_even _ s hs

/-- The explicit $6$-slot rotation system on the all-odd $3$-dimensional grid graph `gridGraph α`,
using cyclic order `(e₀, o₂, e₁, o₀, e₂, o₁)` forward at even coordinate-sum vertices and backward
at odd coordinate-sum vertices. -/
def allOddCubeRotation (α : Fin 3 → ℕ) (hodd : ∀ i, α i % 2 = 1) :
    Equiv.Perm (gridGraph α).Dart :=
  (cubeSlotSpec α hodd).rot

/-- `Combinatorics.Grid.allOddCubeRotation` preserves dart tails. -/
@[simp]
theorem allOddCubeRotation_fst (α : Fin 3 → ℕ) (hodd : ∀ i, α i % 2 = 1)
    (d : (gridGraph α).Dart) :
    (allOddCubeRotation α hodd d).fst = d.fst := by
  rfl

/-- `Combinatorics.Grid.allOddCubeRotation α hodd` is a valid graph rotation system on
`gridGraph α`. -/
theorem isGraphRotation_allOddCubeRotation (α : Fin 3 → ℕ) (hodd : ∀ i, α i % 2 = 1) :
    SimpleGraph.IsGraphRotation (gridGraph α) (allOddCubeRotation α hodd) :=
  (cubeSlotSpec α hodd).isGraphRotation

private lemma cubeDartSlot_mkDart {α : Fin 3 → ℕ} {hodd : ∀ i, α i % 2 = 1}
    (x : ∀ i : Fin 3, Fin (α i + 1)) (s : Fin 6) (hs : (cubeSlotSpec α hodd).avail x s = true) :
    cubeDartSlot (mkCubeDart α hodd x s hs) = s := (cubeSlotSpec α hodd).dartSlot_mkDart x s hs

private lemma cubeDartSlot_facePerm {α : Fin 3 → ℕ} {hodd : ∀ i, α i % 2 = 1}
    (d : (gridGraph α).Dart) :
    cubeDartSlot (rotationFacePerm (gridGraph α) (allOddCubeRotation α hodd) d) =
      (cubeSlotSpec α hodd).unstepSlot d.snd (cubeDartSlot d) :=
  (cubeSlotSpec α hodd).dartSlot_facePerm d

private lemma cubeParity_dart_snd {α : Fin 3 → ℕ} (d : (gridGraph α).Dart) :
    cubeParity d.snd = !cubeParity d.fst := by
  obtain ⟨i, hi, heq⟩ := gridGraph_adj.mp d.adj; rw [SimpleGraph.pathGraph_adj] at hi
  have hsum : (d.snd 0).val + (d.snd 1).val + (d.snd 2).val =
      (d.fst 0).val + (d.fst 1).val + (d.fst 2).val + 1 ∨
      (d.snd 0).val + (d.snd 1).val + (d.snd 2).val + 1 =
      (d.fst 0).val + (d.fst 1).val + (d.fst 2).val := by
    rcases fin3_cases i with rfl | rfl | rfl <;>
      (try have := congrArg Fin.val (heq 0 (by decide))) <;>
      (try have := congrArg Fin.val (heq 1 (by decide))) <;>
      (try have := congrArg Fin.val (heq 2 (by decide))) <;> omega
  dsimp only [cubeParity]
  by_cases h : ((d.fst 0).val + (d.fst 1).val + (d.fst 2).val) % 2 = 0 <;>
    simp [h, show (((d.snd 0).val + (d.snd 1).val + (d.snd 2).val) % 2 = 0) ↔
      (((d.fst 0).val + (d.fst 1).val + (d.fst 2).val) % 2 ≠ 0) by omega]

private lemma cubeSlotAvail_of_axis_ne {α : Fin 3 → ℕ} (hodd : ∀ i, α i % 2 = 1)
    (x : ∀ i : Fin 3, Fin (α i + 1)) (s t : Fin 6)
    (hs : (cubeSlotSpec α hodd).avail x s = true) (hne : cubeSlotAxis t ≠ cubeSlotAxis s) :
    cubeSlotAvail (cubeAvail α (mkCubeDart α hodd x s hs).snd) t =
      cubeSlotAvail (cubeAvail α x) t := by
  have heq := (cubeSlotSpec α hodd).mkDart_snd_ne x s hs hne
  cases hev : cubeSlotIsEven t
  · rw [Bool.eq_iff_iff, cubeSlotAvail_odd_iff _ hev, cubeSlotAvail_odd_iff _ hev, heq]
  · rw [cubeSlotAvail_of_even _ _ hev, cubeSlotAvail_of_even _ _ hev]

private lemma cubeSlotAvail_flipOdd {α : Fin 3 → ℕ} (hodd : ∀ i, α i % 2 = 1)
    (x : ∀ i : Fin 3, Fin (α i + 1)) (t : Fin 6) (ht : cubeSlotIsEven t = false)
    (hs : (cubeSlotSpec α hodd).avail x t = true) :
    cubeSlotAvail (cubeAvail α (mkCubeDart α hodd x t hs).snd) t = true := by
  have hv := (cubeSlotSpec α hodd).mkDart_snd_eq x t hs rfl; have := hodd (cubeSlotAxis t)
  rw [cubeSlotAvail_odd_iff _ ht] at hs ⊢; rw [hv]
  simp only [cubeFlipVal, ht, Bool.false_eq_true, ↓reduceIte]; split_ifs <;> omega

private lemma cubeSlotAvail_step {α : Fin 3 → ℕ} (hodd : ∀ i, α i % 2 = 1)
    (x : ∀ i : Fin 3, Fin (α i + 1)) (s : Fin 6) (hs_ev : cubeSlotIsEven s = true) :
    (cubeSlotSpec α hodd).avail (mkCubeDart α hodd x s (cubeAvail_even α hodd x s hs_ev)).snd
        ((cubeSlotSpec α hodd).stepSlot x s) = true := by
  have hs := cubeAvail_even α hodd x s hs_ev; dsimp [Grid3DSlot.stepSlot]; split_ifs
  · rw [cubeSlotAvail_of_axis_ne hodd x s _ hs (cubeEven_axes (cubeAvail α x) s hs_ev).1]
    exact (cubeSlot_laws _ _ hs).1
  · rw [cubeSlotAvail_of_axis_ne hodd x s _ hs (cubeEven_axes (cubeAvail α x) s hs_ev).2.1]
    exact (cubeSlot_laws _ _ hs).2.1

private lemma cubeSlotAvail_d1_dir {α : Fin 3 → ℕ} (hodd : ∀ i, α i % 2 = 1)
    (x : ∀ i : Fin 3, Fin (α i + 1)) {s u v : Fin 6} (hs_ev : cubeSlotIsEven s = true)
    (hu_ev : cubeSlotIsEven u = false) (hsu : cubeSlotAxis u ≠ cubeSlotAxis s)
    (huv : cubeSlotAxis u ≠ cubeSlotAxis v)
    (hstep : (cubeSlotSpec α hodd).stepSlot x s =
      if cubeSlotAvail (cubeAvail α x) u then u else v) :
    let d₀ := mkCubeDart α hodd x s (cubeAvail_even α hodd x s hs_ev)
    let d₁ := mkCubeDart α hodd d₀.snd ((cubeSlotSpec α hodd).stepSlot x s)
      (cubeSlotAvail_step hodd x s hs_ev)
    cubeSlotAvail (cubeAvail α d₁.snd) u = cubeSlotAvail (cubeAvail α x) u := by
  intro d₀ d₁
  have h0u := cubeSlotAvail_of_axis_ne hodd x s u (cubeAvail_even α hodd x s hs_ev) hsu
  by_cases ha : cubeSlotAvail (cubeAvail α x) u = true
  · have hsub : (cubeSlotSpec α hodd).avail d₀.snd u = true := h0u.trans ha
    have heq : (mkCubeDart α hodd d₀.snd u hsub).snd = d₁.snd := congrArg
      (fun z : (gridGraph α).Dart ↦ z.snd)
      ((cubeSlotSpec α hodd).mkDart_congr rfl (by simp [hstep, ha]) hsub _)
    rw [← heq, cubeSlotAvail_flipOdd hodd d₀.snd u hu_ev hsub, ha]
  · have hne : cubeSlotAxis u ≠ cubeSlotAxis ((cubeSlotSpec α hodd).stepSlot x s) := by
      rw [hstep, ite_eq_right_iff.mpr fun hc ↦ absurd hc ha]; exact huv
    rw [cubeSlotAvail_of_axis_ne hodd d₀.snd _ u (cubeSlotAvail_step hodd x s hs_ev) hne, h0u]

private lemma cubeSlotAvail_d1_eq {α : Fin 3 → ℕ} (hodd : ∀ i, α i % 2 = 1)
    (x : ∀ i : Fin 3, Fin (α i + 1)) (s : Fin 6) (hs_ev : cubeSlotIsEven s = true) :
    let d₀ := mkCubeDart α hodd x s (cubeAvail_even α hodd x s hs_ev)
    let d₁ := mkCubeDart α hodd d₀.snd ((cubeSlotSpec α hodd).stepSlot x s)
      (cubeSlotAvail_step hodd x s hs_ev)
    (cubeParity x = true →
      cubeSlotAvail (cubeAvail α d₁.snd) (s + 1) = cubeSlotAvail (cubeAvail α x) (s + 1)) ∧
    (cubeParity x = false →
      cubeSlotAvail (cubeAvail α d₁.snd) (s + 5) = cubeSlotAvail (cubeAvail α x) (s + 5)) :=
  have hax := cubeEven_axes (cubeAvail α x) s hs_ev
  ⟨fun hp ↦ cubeSlotAvail_d1_dir hodd x hs_ev hax.2.2.2.2.1 hax.2.2.1 hax.2.2.2.2.2.2.1.symm
      (by simp [Grid3DSlot.stepSlot, hp, cubeNextSlot]),
    fun hp ↦ cubeSlotAvail_d1_dir hodd x hs_ev hax.2.2.2.2.2.1 hax.2.2.2.1 hax.2.2.2.2.2.2.2.symm
      (by simp [Grid3DSlot.stepSlot, hp, cubePrevSlot])⟩

private lemma cubeSlotAvail_step2 {α : Fin 3 → ℕ} (hodd : ∀ i, α i % 2 = 1)
    (x : ∀ i : Fin 3, Fin (α i + 1)) (s : Fin 6) (hs_ev : cubeSlotIsEven s = true) :
    let d₀ := mkCubeDart α hodd x s (cubeAvail_even α hodd x s hs_ev)
    let d₁ := mkCubeDart α hodd d₀.snd ((cubeSlotSpec α hodd).stepSlot x s)
      (cubeSlotAvail_step hodd x s hs_ev)
    let d₂ := mkCubeDart α hodd d₁.snd s (cubeAvail_even α hodd d₁.snd s hs_ev)
    (cubeSlotSpec α hodd).avail d₂.snd ((cubeSlotSpec α hodd).stepSlot x s) = true := by
  intro d₀ d₁ d₂; obtain ⟨h1, h5⟩ := cubeSlotAvail_d1_eq hodd x s hs_ev
  have hs2 := cubeAvail_even α hodd d₁.snd s hs_ev
  have hax := cubeEven_axes (cubeAvail α x) s hs_ev; have hsh := cubeSlotIsEven_shift s hs_ev
  cases hp : cubeParity x <;> dsimp [Grid3DSlot.stepSlot] <;>
    simp only [hp, ↓reduceIte, Bool.false_eq_true]
  · have h5' := (cubeSlotAvail_of_axis_ne hodd d₁.snd s (s + 5) hs2 hax.2.2.2.1).trans (h5 hp)
    dsimp [cubePrevSlot]; split_ifs with ha
    · exact h5'.trans ha
    · exact cubeSlotAvail_of_even _ _ hsh.2
  · have h1' := (cubeSlotAvail_of_axis_ne hodd d₁.snd s (s + 1) hs2 hax.2.2.1).trans (h1 hp)
    dsimp [cubeNextSlot]; split_ifs with ha
    · exact h1'.trans ha
    · exact cubeSlotAvail_of_even _ _ hsh.1

private lemma cube_fourFace_even_step {α : Fin 3 → ℕ} (hodd : ∀ i, α i % 2 = 1)
    (x : ∀ i : Fin 3, Fin (α i + 1)) (s : Fin 6) (hs_ev : cubeSlotIsEven s = true) :
    let φ := rotationFacePerm (gridGraph α) (allOddCubeRotation α hodd)
    let hs := cubeAvail_even α hodd x s hs_ev; let d₀ := mkCubeDart α hodd x s hs
    let s' := (cubeSlotSpec α hodd).stepSlot x s; let hs' := cubeSlotAvail_step hodd x s hs_ev
    let d₁ := mkCubeDart α hodd d₀.snd s' hs'; let hs2 := cubeAvail_even α hodd d₁.snd s hs_ev
    let d₂ := mkCubeDart α hodd d₁.snd s hs2; let hs3 := cubeSlotAvail_step2 hodd x s hs_ev
    let d₃ := mkCubeDart α hodd d₂.snd s' hs3
    φ d₀ = d₁ ∧ (φ ^ 2) d₀ = d₂ ∧ (φ ^ 3) d₀ = d₃ ∧ (φ ^ 4) d₀ = d₀ ∧
      φ d₀ ≠ d₀ ∧ (φ ^ 2) d₀ ≠ d₀ := by
  intro φ hs d₀ s' hs' d₁ hs2 d₂ hs3 d₃
  have hax := cubeEven_axes (cubeAvail α x) s hs_ev
  have hstep_match : ∀ y,
      (cubeParity x = true → cubeSlotAvail (cubeAvail α y) (s + 1) =
        cubeSlotAvail (cubeAvail α x) (s + 1)) →
      (cubeParity x = false → cubeSlotAvail (cubeAvail α y) (s + 5) =
        cubeSlotAvail (cubeAvail α x) (s + 5)) →
      (cubeParity y = cubeParity x → (cubeSlotSpec α hodd).unstepSlot y s' = s) ∧
      (cubeParity y = !cubeParity x → (cubeSlotSpec α hodd).unstepSlot y s = s') := by
    intro y h1 h5; cases hp : cubeParity x <;> refine ⟨fun hpy ↦ ?_, fun hpy ↦ ?_⟩ <;>
      dsimp only [Grid3DSlot.unstepSlot, Grid3DSlot.stepSlot, s']
    · simp only [hpy, hp, Bool.false_eq_true, ↓reduceIte]
      exact ((cubeCongr_laws _ _ s).2 (h5 hp).symm).2 hs_ev
    · simp only [hpy, hp, Bool.false_eq_true, ↓reduceIte, Bool.not_false]
      exact ((cubeCongr_laws _ _ s).2 (h5 hp).symm).1.symm
    · simp only [hpy, hp, ↓reduceIte]
      exact ((cubeCongr_laws _ _ s).1 (h1 hp).symm).2 hs_ev
    · simp only [hpy, hp, Bool.false_eq_true, ↓reduceIte, Bool.not_true]
      exact ((cubeCongr_laws _ _ s).1 (h1 hp).symm).1.symm
  have h01 := cubeSlotAvail_of_axis_ne hodd x s (s + 1) hs hax.2.2.1
  have h05 := cubeSlotAvail_of_axis_ne hodd x s (s + 5) hs hax.2.2.2.1
  obtain ⟨hd1_1, hd1_5⟩ := cubeSlotAvail_d1_eq hodd x s hs_ev
  have hp1 : cubeParity d₀.snd = !cubeParity x := cubeParity_dart_snd d₀
  have hp2 : cubeParity d₁.snd = cubeParity x := (cubeParity_dart_snd d₁).trans
    (by dsimp only [d₁]; rw [Grid3DSlot.mkDart_fst, hp1, Bool.not_not])
  have hp3 : cubeParity d₂.snd = !cubeParity x :=
    (cubeParity_dart_snd d₂).trans (by dsimp only [d₂]; rw [Grid3DSlot.mkDart_fst, hp2])
  have hax_ne : cubeSlotAxis s' ≠ cubeSlotAxis s := by
    dsimp [s', Grid3DSlot.stepSlot]; split_ifs <;> [exact hax.1; exact hax.2.1]
  have hx_s' : cubeSlotAvail (cubeAvail α x) s' = true := by
    dsimp [s', Grid3DSlot.stepSlot]
    split_ifs <;> [exact (cubeSlot_laws _ _ hs).1; exact (cubeSlot_laws _ _ hs).2.1]
  have hpos_s' : cubeSlotIsEven s' = true ∨ 0 < (x (cubeSlotAxis s')).val := by
    rcases hev' : cubeSlotIsEven s' with _ | _
    · exact Or.inr ((cubeSlotAvail_odd_iff x hev').mp hx_s').1
    · exact Or.inl rfl
  have hx4 : d₃.snd = x := funext fun j ↦ Fin.ext <| by
    dsimp only [d₃, d₂, d₁, d₀]; simp only [Grid3DSlot.mkDart_snd_val]
    by_cases hjs : j = cubeSlotAxis s
    · subst hjs; simp only [↓reduceIte, hax_ne.symm]; exact cubeFlipVal_twice s _ (Or.inl hs_ev)
    · by_cases hjs' : j = cubeSlotAxis s'
      · subst hjs'; simp only [↓reduceIte, hjs]; exact cubeFlipVal_twice s' _ hpos_s'
      · simp [hjs, hjs']
  have hne1 : d₀.snd ≠ x := fun h ↦ cubeFlipVal_ne s (x (cubeSlotAxis s)).val (Or.inl hs_ev) <| by
    have hv := congrArg (fun z : ∀ i, Fin (α i + 1) ↦ (z (cubeSlotAxis s)).val) h
    rwa [(cubeSlotSpec α hodd).mkDart_snd_eq _ _ _ (j := cubeSlotAxis s) rfl] at hv
  have hne2 : d₁.snd ≠ x := fun h ↦ cubeFlipVal_ne s' (x (cubeSlotAxis s')).val hpos_s' <| by
    have hv := congrArg (fun z : ∀ i, Fin (α i + 1) ↦ (z (cubeSlotAxis s')).val) h
    dsimp only [d₁, d₀] at hv
    rwa [(cubeSlotSpec α hodd).mkDart_snd_eq _ _ _ (j := cubeSlotAxis s') rfl,
      (cubeSlotSpec α hodd).mkDart_snd_ne _ _ _ hax_ne] at hv
  exact (cubeSlotSpec α hodd).fourFace_of_cycle hs hs' hs2 hs3 rfl rfl rfl hx4
    ((hstep_match d₀.snd (fun _ ↦ h01) (fun _ ↦ h05)).2 hp1)
    ((hstep_match d₁.snd hd1_1 hd1_5).1 hp2)
    ((hstep_match d₂.snd
      (fun hp ↦ (cubeSlotAvail_of_axis_ne hodd d₁.snd s (s + 1) hs2 hax.2.2.1).trans (hd1_1 hp))
      (fun hp ↦ (cubeSlotAvail_of_axis_ne hodd d₁.snd s (s + 5) hs2 hax.2.2.2.1).trans (hd1_5 hp))
      ).2 hp3)
    ((hstep_match x (fun _ ↦ rfl) (fun _ ↦ rfl)).1 rfl) hne1 hne2

private lemma cubeFourFace_slot_mem {α : Fin 3 → ℕ} (hodd : ∀ i, α i % 2 = 1)
    (x : ∀ i : Fin 3, Fin (α i + 1)) (s : Fin 6) (hs_ev : cubeSlotIsEven s = true) (k : Fin 4) :
    let d := mkCubeDart α hodd x s (cubeAvail_even α hodd x s hs_ev)
    let t := cubeDartSlot ((rotationFacePerm (gridGraph α) (allOddCubeRotation α hodd) ^ k.val) d)
    t = s ∨ t = (cubeSlotSpec α hodd).stepSlot x s := by
  obtain ⟨h1, h2, h3, -, -, -⟩ := cube_fourFace_even_step hodd x s hs_ev
  rcases fin4_cases k with rfl | rfl | rfl | rfl
  · left; exact cubeDartSlot_mkDart x s (cubeAvail_even α hodd x s hs_ev)
  · right; change cubeDartSlot ((rotationFacePerm _ _) _) = _; rw [h1, cubeDartSlot_mkDart]
  · left; change cubeDartSlot ((rotationFacePerm _ _ ^ 2) _) = _; rw [h2, cubeDartSlot_mkDart]
  · right; change cubeDartSlot ((rotationFacePerm _ _ ^ 3) _) = _; rw [h3, cubeDartSlot_mkDart]

private lemma rotationFaceOf_ne_of_slot {α : Fin 3 → ℕ} (hodd : ∀ i, α i % 2 = 1)
    (x : ∀ i : Fin 3, Fin (α i + 1)) {s : Fin 6} (hs_ev : cubeSlotIsEven s = true)
    (d : (gridGraph α).Dart) (hd_ne : cubeDartSlot d ≠ s)
    (hdp_ne : cubeDartSlot d ≠ (cubeSlotSpec α hodd).stepSlot x s) :
    rotationFaceOf (gridGraph α) (allOddCubeRotation α hodd)
        (mkCubeDart α hodd x s (cubeAvail_even α hodd x s hs_ev)) ≠
      rotationFaceOf (gridGraph α) (allOddCubeRotation α hodd) d := by
  intro h; obtain ⟨_, _, _, h4, _, _⟩ := cube_fourFace_even_step hodd x s hs_ev
  obtain ⟨k, hk⟩ := perm_sameCycle_fin4 _ h4 ((rotationFaceOf_eq_iff _ _).mp h)
  have hmem := cubeFourFace_slot_mem hodd x s hs_ev k
  change cubeDartSlot ((rotationFacePerm _ _ ^ k.val) _) = _ ∨ _ at hmem
  rw [hk] at hmem; rcases hmem with h1 | h1 <;> contradiction

/-- Every face of `Combinatorics.Grid.allOddCubeRotation α hodd` has degree `4`. -/
theorem rotationFaceDegree_allOddCubeRotation (α : Fin 3 → ℕ) (hodd : ∀ i, α i % 2 = 1)
    (f : SimpleGraph.RotationFace (gridGraph α) (allOddCubeRotation α hodd)) :
    SimpleGraph.rotationFaceDegree (gridGraph α) (allOddCubeRotation α hodd) f = 4 := by
  let φ := rotationFacePerm (gridGraph α) (allOddCubeRotation α hodd)
  have deg_even : ∀ d : (gridGraph α).Dart, cubeSlotIsEven (cubeDartSlot d) = true →
      rotationFaceDegree (gridGraph α) (allOddCubeRotation α hodd)
        (rotationFaceOf (gridGraph α) (allOddCubeRotation α hodd) d) = 4 := fun d hev ↦ by
    have hd := (cubeSlotSpec α hodd).mkDart_eta d
    obtain ⟨_, _, _, h4, h1, h2⟩ := cube_fourFace_even_step hodd d.fst (cubeDartSlot d) hev
    rw [show mkCubeDart α hodd d.fst (cubeDartSlot d)
      (cubeAvail_even α hodd _ _ hev) = d from hd] at h4 h1 h2
    exact (cubeSlotSpec α hodd).faceDegree_eq_four d ⟨h4, h1, h2⟩
  obtain ⟨d, rfl⟩ := rotationFaceOf_surjective _ _ f
  cases hev : cubeSlotIsEven (cubeDartSlot d)
  · rw [← rotationFaceOf_facePerm _ _ d]; refine deg_even (φ d) ?_
    dsimp only [φ]; rw [cubeDartSlot_facePerm]; dsimp only [Grid3DSlot.unstepSlot]
    split_ifs <;> [exact (cubeOdd_next_prev _ _ hev).2; exact (cubeOdd_next_prev _ _ hev).1]
  · exact deg_even d hev

private def cubePackingIdxA_fst (α : Fin 3 → ℕ)
    (p : Fin ((α 0 + 1) / 2) × Fin ((α 1 + 1) / 2) × Fin ((α 2 + 1) / 2) × Fin 2) :
    ∀ i : Fin 3, Fin (α i + 1) :=
  let (a, b, c, t) := p; let m₂ := (α 2 + 1) / 2
  fun
  | 0 => ⟨if c.val + 1 < m₂ then 2 * a.val + (1 - t.val) else 2 * a.val + t.val,
      by have := a.isLt; have := t.isLt; split_ifs <;> omega⟩
  | 1 => ⟨if c.val + 1 < m₂ then 2 * b.val + t.val else 2 * b.val,
      by have := b.isLt; have := t.isLt; split_ifs <;> omega⟩
  | 2 => ⟨if c.val + 1 < m₂ then 2 * c.val + 1 else if t.val = 0 then 0 else α 2,
      by have := c.isLt; split_ifs <;> omega⟩

private def cubePackingIdxB_fst (α : Fin 3 → ℕ)
    (p : Fin ((α 0 + 1) / 2) × Fin ((α 1 + 1) / 2) × Fin ((α 2 + 1) / 2) × Fin 2) :
    ∀ i : Fin 3, Fin (α i + 1) :=
  let (a, b, c, t) := p; let m₀ := (α 0 + 1) / 2
  fun
  | 0 => ⟨if a.val + 1 < m₀ then 2 * a.val + 1 else if t.val = 0 then 0 else α 0,
      by have := a.isLt; split_ifs <;> omega⟩
  | 1 => ⟨if a.val + 1 < m₀ then 2 * b.val + t.val else 2 * b.val,
      by have := b.isLt; have := t.isLt; split_ifs <;> omega⟩
  | 2 => ⟨if a.val + 1 < m₀ then 2 * c.val + t.val else 2 * c.val + (1 - t.val),
      by have := c.isLt; have := t.isLt; split_ifs <;> omega⟩

private lemma cubePackingIdxA_parity (α : Fin 3 → ℕ) (hodd : ∀ i, α i % 2 = 1)
    (p : Fin ((α 0 + 1) / 2) × Fin ((α 1 + 1) / 2) × Fin ((α 2 + 1) / 2) × Fin 2) :
    cubeParity (cubePackingIdxA_fst α p) = true := by
  rcases p with ⟨a, b, c, t⟩; dsimp only [cubeParity, cubePackingIdxA_fst]
  rw [decide_eq_true_eq]; have := hodd 2; have := t.isLt; split_ifs <;> omega

private lemma cubePackingIdxB_parity (α : Fin 3 → ℕ) (hodd : ∀ i, α i % 2 = 1)
    (p : Fin ((α 0 + 1) / 2) × Fin ((α 1 + 1) / 2) × Fin ((α 2 + 1) / 2) × Fin 2) :
    cubeParity (cubePackingIdxB_fst α p) = false := by
  rcases p with ⟨a, b, c, t⟩; dsimp only [cubeParity, cubePackingIdxB_fst]
  rw [decide_eq_false_iff_not]; have := hodd 0; have := t.isLt; split_ifs <;> omega

private lemma cubeFourFace_pow_val {α : Fin 3 → ℕ} (hodd : ∀ i, α i % 2 = 1)
    (x : ∀ i : Fin 3, Fin (α i + 1)) (s : Fin 6) (hs_ev : cubeSlotIsEven s = true) (k : Fin 4) :
    let d := mkCubeDart α hodd x s (cubeAvail_even α hodd x s hs_ev)
    let v := ((rotationFacePerm (gridGraph α) (allOddCubeRotation α hodd) ^ k.val) d).fst
    let s' := (cubeSlotSpec α hodd).stepSlot x s
    ∀ j : Fin 3, (v j).val =
      if j = cubeSlotAxis s then if k = 0 ∨ k = 3 then (x j).val else cubeFlipVal s (x j).val
      else if j = cubeSlotAxis s' then
        if k = 0 ∨ k = 1 then (x j).val else cubeFlipVal s' (x j).val
      else (x j).val := by
  intro d v s' j; obtain ⟨h1, h2, h3, -, -, -⟩ := cube_fourFace_even_step hodd x s hs_ev
  have hax_ne : cubeSlotAxis ((cubeSlotSpec α hodd).stepSlot x s) ≠ cubeSlotAxis s := by
    dsimp [Grid3DSlot.stepSlot]
    split_ifs <;> [exact (cubeEven_axes _ s hs_ev).1; exact (cubeEven_axes _ s hs_ev).2.1]
  dsimp only [s']; rcases fin4_cases k with rfl | rfl | rfl | rfl
  · dsimp only [v, d]; simp [Grid3DSlot.mkDart_fst]
  · change (((rotationFacePerm (gridGraph α) (allOddCubeRotation α hodd) ^ 1) _).fst j).val = _
    rw [pow_one, h1, Grid3DSlot.mkDart_fst, Grid3DSlot.mkDart_snd_val]
    by_cases hjs : j = cubeSlotAxis s
    · subst hjs; simp
    · simp [hjs]
  · change (((rotationFacePerm (gridGraph α) (allOddCubeRotation α hodd) ^ 2) _).fst j).val = _
    rw [h2, Grid3DSlot.mkDart_fst]; simp only [Grid3DSlot.mkDart_snd_val]
    by_cases hjs : j = cubeSlotAxis s
    · subst hjs; simp [hax_ne.symm]
    · by_cases hjs' : j = cubeSlotAxis ((cubeSlotSpec α hodd).stepSlot x s)
      · subst hjs'; simp [hjs]
      · simp [hjs, hjs']
  · change (((rotationFacePerm (gridGraph α) (allOddCubeRotation α hodd) ^ 3) _).fst j).val = _
    rw [h3, Grid3DSlot.mkDart_fst]; simp only [Grid3DSlot.mkDart_snd_val]
    by_cases hjs : j = cubeSlotAxis s
    · subst hjs; simp only [↓reduceIte, hax_ne.symm, Fin.reduceEq, or_true]
      exact cubeFlipVal_twice s _ (Or.inl hs_ev)
    · by_cases hjs' : j = cubeSlotAxis ((cubeSlotSpec α hodd).stepSlot x s)
      · subst hjs'; simp [hjs]
      · simp [hjs, hjs']

private lemma cubeStepSlot_idxA (α : Fin 3 → ℕ) (hodd : ∀ i, α i % 2 = 1)
    (a : Fin ((α 0 + 1) / 2)) (b : Fin ((α 1 + 1) / 2)) (c : Fin ((α 2 + 1) / 2)) (t : Fin 2) :
    (cubeSlotSpec α hodd).stepSlot (cubePackingIdxA_fst α (a, b, c, t)) 0 =
      if c.val + 1 < (α 2 + 1) / 2 then 1 else 2 := by
  have hp := cubePackingIdxA_parity α hodd (a, b, c, t); have := c.isLt; have := hodd 2
  by_cases h : c.val + 1 < (α 2 + 1) / 2
  · have hav : cubeSlotAvail (cubeAvail α (cubePackingIdxA_fst α (a, b, c, t))) 1 = true := by
      simp [cubeSlotAvail, cubeAvail, cubePackingIdxA_fst, h]; omega
    simp [Grid3DSlot.stepSlot, hp, cubeNextSlot, hav, h]
  · have hav : cubeSlotAvail (cubeAvail α (cubePackingIdxA_fst α (a, b, c, t))) 1 = false := by
      simp [cubeSlotAvail, cubeAvail, cubePackingIdxA_fst, h]; split_ifs <;> omega
    simp [Grid3DSlot.stepSlot, hp, cubeNextSlot, hav, h]

private lemma cubeStepSlot_idxB (α : Fin 3 → ℕ) (hodd : ∀ i, α i % 2 = 1)
    (a : Fin ((α 0 + 1) / 2)) (b : Fin ((α 1 + 1) / 2)) (c : Fin ((α 2 + 1) / 2)) (t : Fin 2) :
    (cubeSlotSpec α hodd).stepSlot (cubePackingIdxB_fst α (a, b, c, t)) 4 =
      if a.val + 1 < (α 0 + 1) / 2 then 3 else 2 := by
  have hp := cubePackingIdxB_parity α hodd (a, b, c, t); have := a.isLt; have := hodd 0
  by_cases h : a.val + 1 < (α 0 + 1) / 2
  · have hav : cubeSlotAvail (cubeAvail α (cubePackingIdxB_fst α (a, b, c, t))) 3 = true := by
      simp [cubeSlotAvail, cubeAvail, cubePackingIdxB_fst, h]; omega
    simp [Grid3DSlot.stepSlot, hp, cubePrevSlot, hav, h]
  · have hav : cubeSlotAvail (cubeAvail α (cubePackingIdxB_fst α (a, b, c, t))) 3 = false := by
      simp [cubeSlotAvail, cubeAvail, cubePackingIdxB_fst, h]; split_ifs <;> omega
    simp [Grid3DSlot.stepSlot, hp, cubePrevSlot, hav, h]

private lemma cubePackingA_surj (α : Fin 3 → ℕ) (hodd : ∀ i, α i % 2 = 1)
    (x : ∀ i : Fin 3, Fin (α i + 1)) :
    ∃ q : (Fin ((α 0 + 1) / 2) × Fin ((α 1 + 1) / 2) × Fin ((α 2 + 1) / 2) × Fin 2) × Fin 4,
      ((rotationFacePerm (gridGraph α) (allOddCubeRotation α hodd) ^ q.2.val)
        (mkCubeDart α hodd (cubePackingIdxA_fst α q.1) 0
          (cubeAvail_even α hodd _ 0 rfl))).fst = x := by
  have := (x 0).isLt; have := (x 1).isLt; have := (x 2).isLt
  have := hodd 0; have := hodd 1; have := hodd 2
  let a : Fin ((α 0 + 1) / 2) := ⟨(x 0).val / 2, by omega⟩
  let b : Fin ((α 1 + 1) / 2) := ⟨(x 1).val / 2, by omega⟩
  by_cases hzb : (x 2).val = 0 ∨ (x 2).val = α 2
  · let c : Fin ((α 2 + 1) / 2) := ⟨(α 2 + 1) / 2 - 1, by omega⟩
    let t : Fin 2 := if (x 2).val = 0 then 0 else 1
    have hc : ¬ (c.val + 1 < (α 2 + 1) / 2) := by dsimp [c]; omega
    have hns : (cubeSlotSpec α hodd).stepSlot (cubePackingIdxA_fst α (a, b, c, t)) 0 = 2 := by
      simp [cubeStepSlot_idxA α hodd, hc]
    obtain ⟨k, hk0, hk1⟩ := exists_fin4_pair ((x 0).val % 2 = t.val) ((x 1).val % 2 = 0)
    have hfv := cubeFourFace_pow_val hodd (cubePackingIdxA_fst α (a, b, c, t)) 0 rfl k
    have h0v := hfv 0; have h1v := hfv 1; have h2v := hfv 2; rw [hns] at h0v h1v h2v
    simp only [cubeSlotAxis, Fin.reduceEq, ↓reduceIte] at h0v h1v h2v
    refine ⟨((a, b, c, t), k), fin3_eq ?_ ?_ ?_⟩
    · rw [h0v]; simp only [cubePackingIdxA_fst, hc, ↓reduceIte, hk0,
        cubeFlipVal_even_parity 0 rfl a.val t.val (by have := t.isLt; omega)]
      have := t.isLt; split_ifs <;> dsimp [a] <;> omega
    · rw [h1v]; simp only [cubePackingIdxA_fst, hc, ↓reduceIte, hk1,
        cubeFlipVal_two_mul 2 rfl b.val]; split_ifs <;> dsimp [b] <;> omega
    · rw [h2v]; simp only [cubePackingIdxA_fst, hc, ↓reduceIte]
      rcases hzb with hz | hz <;> simp [hz, t, show α 2 ≠ 0 by omega]
  · let c : Fin ((α 2 + 1) / 2) := ⟨((x 2).val - 1) / 2, by omega⟩
    let t : Fin 2 := ⟨(x 1).val % 2, Nat.mod_lt _ (by decide)⟩
    have hc : c.val + 1 < (α 2 + 1) / 2 := by dsimp [c]; omega
    have hns : (cubeSlotSpec α hodd).stepSlot (cubePackingIdxA_fst α (a, b, c, t)) 0 = 1 := by
      simp [cubeStepSlot_idxA α hodd, hc]
    obtain ⟨k, hk0, hk1⟩ := exists_fin4_pair ((x 0).val % 2 = 1 - t.val) ((x 2).val % 2 = 1)
    have hfv := cubeFourFace_pow_val hodd (cubePackingIdxA_fst α (a, b, c, t)) 0 rfl k
    have h0v := hfv 0; have h1v := hfv 1; have h2v := hfv 2; rw [hns] at h0v h1v h2v
    simp only [cubeSlotAxis, Fin.reduceEq, ↓reduceIte] at h0v h1v h2v
    refine ⟨((a, b, c, t), k), fin3_eq ?_ ?_ ?_⟩
    · rw [h0v]; simp only [cubePackingIdxA_fst, hc, ↓reduceIte, hk0,
        cubeFlipVal_even_parity 0 rfl a.val (1 - t.val) (by have := t.isLt; omega)]
      have := t.isLt; split_ifs <;> dsimp [a] <;> omega
    · rw [h1v]; simp only [cubePackingIdxA_fst, hc, ↓reduceIte]; dsimp [b, t]; omega
    · rw [h2v]; simp only [cubePackingIdxA_fst, hc, ↓reduceIte, hk1,
        cubeFlipVal_odd_two_mul_add_one 1 rfl c.val]; split_ifs <;> dsimp [c] <;> omega

private lemma cubePackingB_surj (α : Fin 3 → ℕ) (hodd : ∀ i, α i % 2 = 1)
    (x : ∀ i : Fin 3, Fin (α i + 1)) :
    ∃ q : (Fin ((α 0 + 1) / 2) × Fin ((α 1 + 1) / 2) × Fin ((α 2 + 1) / 2) × Fin 2) × Fin 4,
      ((rotationFacePerm (gridGraph α) (allOddCubeRotation α hodd) ^ q.2.val)
        (mkCubeDart α hodd (cubePackingIdxB_fst α q.1) 4
          (cubeAvail_even α hodd _ 4 rfl))).fst = x := by
  have := (x 0).isLt; have := (x 1).isLt; have := (x 2).isLt
  have := hodd 0; have := hodd 1; have := hodd 2
  let b : Fin ((α 1 + 1) / 2) := ⟨(x 1).val / 2, by omega⟩
  let c : Fin ((α 2 + 1) / 2) := ⟨(x 2).val / 2, by omega⟩
  by_cases hxb : (x 0).val = 0 ∨ (x 0).val = α 0
  · let a : Fin ((α 0 + 1) / 2) := ⟨(α 0 + 1) / 2 - 1, by omega⟩
    let t : Fin 2 := if (x 0).val = 0 then 0 else 1
    have ha : ¬ (a.val + 1 < (α 0 + 1) / 2) := by dsimp [a]; omega
    have hns : (cubeSlotSpec α hodd).stepSlot (cubePackingIdxB_fst α (a, b, c, t)) 4 = 2 := by
      simp [cubeStepSlot_idxB α hodd, ha]
    obtain ⟨k, hk0, hk1⟩ := exists_fin4_pair ((x 2).val % 2 = 1 - t.val) ((x 1).val % 2 = 0)
    have hfv := cubeFourFace_pow_val hodd (cubePackingIdxB_fst α (a, b, c, t)) 4 rfl k
    have h0v := hfv 0; have h1v := hfv 1; have h2v := hfv 2; rw [hns] at h0v h1v h2v
    simp only [cubeSlotAxis, Fin.reduceEq, ↓reduceIte] at h0v h1v h2v
    refine ⟨((a, b, c, t), k), fin3_eq ?_ ?_ ?_⟩
    · rw [h0v]; simp only [cubePackingIdxB_fst, ha, ↓reduceIte]
      rcases hxb with hx | hx <;> simp [hx, t, show α 0 ≠ 0 by omega]
    · rw [h1v]; simp only [cubePackingIdxB_fst, ha, ↓reduceIte, hk1,
        cubeFlipVal_two_mul 2 rfl b.val]; split_ifs <;> dsimp [b] <;> omega
    · rw [h2v]; simp only [cubePackingIdxB_fst, ha, ↓reduceIte, hk0,
        cubeFlipVal_even_parity 4 rfl c.val (1 - t.val) (by have := t.isLt; omega)]
      have := t.isLt; split_ifs <;> dsimp [c] <;> omega
  · let a : Fin ((α 0 + 1) / 2) := ⟨((x 0).val - 1) / 2, by omega⟩
    let t : Fin 2 := ⟨(x 1).val % 2, Nat.mod_lt _ (by decide)⟩
    have ha : a.val + 1 < (α 0 + 1) / 2 := by dsimp [a]; omega
    have hns : (cubeSlotSpec α hodd).stepSlot (cubePackingIdxB_fst α (a, b, c, t)) 4 = 3 := by
      simp [cubeStepSlot_idxB α hodd, ha]
    obtain ⟨k, hk0, hk1⟩ := exists_fin4_pair ((x 2).val % 2 = t.val) ((x 0).val % 2 = 1)
    have hfv := cubeFourFace_pow_val hodd (cubePackingIdxB_fst α (a, b, c, t)) 4 rfl k
    have h0v := hfv 0; have h1v := hfv 1; have h2v := hfv 2; rw [hns] at h0v h1v h2v
    simp only [cubeSlotAxis, Fin.reduceEq, ↓reduceIte] at h0v h1v h2v
    refine ⟨((a, b, c, t), k), fin3_eq ?_ ?_ ?_⟩
    · rw [h0v]; simp only [cubePackingIdxB_fst, ha, ↓reduceIte, hk1,
        cubeFlipVal_odd_two_mul_add_one 3 rfl a.val]; split_ifs <;> dsimp [a] <;> omega
    · rw [h1v]; simp only [cubePackingIdxB_fst, ha, ↓reduceIte]; dsimp [b, t]; omega
    · rw [h2v]; simp only [cubePackingIdxB_fst, ha, ↓reduceIte, hk0,
        cubeFlipVal_even_parity 4 rfl c.val t.val (by have := t.isLt; omega)]
      have := t.isLt; split_ifs <;> dsimp [c] <;> omega

/-- The canonical `SimpleGraph.DoubleFourCyclePacking` on `gridGraph α` for every triple of odd
side lengths `α : Fin 3 → ℕ`, induced by `Combinatorics.Grid.allOddCubeRotation α hodd`. -/
noncomputable def allOddCubePacking (α : Fin 3 → ℕ) (hodd : ∀ i, α i % 2 = 1) :
    SimpleGraph.DoubleFourCyclePacking (gridGraph α) :=
  let m₀ := (α 0 + 1) / 2; let m₁ := (α 1 + 1) / 2; let m₂ := (α 2 + 1) / 2
  let Idx := Fin m₀ × Fin m₁ × Fin m₂ × Fin 2; let rot := allOddCubeRotation α hodd
  let dartA : Idx → (gridGraph α).Dart := fun p ↦
    mkCubeDart α hodd (cubePackingIdxA_fst α p) 0 (cubeAvail_even α hodd _ 0 rfl)
  let dartB : Idx → (gridGraph α).Dart := fun p ↦
    mkCubeDart α hodd (cubePackingIdxB_fst α p) 4 (cubeAvail_even α hodd _ 4 rfl)
  let φ := rotationFacePerm (gridGraph α) rot
  have hcard : Fintype.card (Idx × Fin 4) = Fintype.card (∀ i : Fin 3, Fin (α i + 1)) := by
    rw [card_gridGraph_vertex, Fin.prod_univ_three]
    simp only [Idx, Fintype.card_prod, Fintype.card_fin]
    have h0 : 2 * m₀ = α 0 + 1 := by have := hodd 0; omega
    have h1 : 2 * m₁ = α 1 + 1 := by have := hodd 1; omega
    have h2 : 2 * m₂ = α 2 + 1 := by have := hodd 2; omega
    calc m₀ * (m₁ * (m₂ * 2)) * 4 = (2 * m₀) * (2 * m₁) * (2 * m₂) := by ring
      _ = (α 0 + 1) * (α 1 + 1) * (α 2 + 1) := by rw [h0, h1, h2]
  have hvertA : Function.Bijective (fun q : Idx × Fin 4 ↦ ((φ ^ q.2.val) (dartA q.1)).fst) :=
    (Fintype.bijective_iff_surjective_and_card _).mpr ⟨cubePackingA_surj α hodd, hcard⟩
  have hvertB : Function.Bijective (fun q : Idx × Fin 4 ↦ ((φ ^ q.2.val) (dartB q.1)).fst) :=
    (Fintype.bijective_iff_surjective_and_card _).mpr ⟨cubePackingB_surj α hodd, hcard⟩
  have face_inj : ∀ {s : Fin 6} (hs : cubeSlotIsEven s = true)
      (f : Idx → ∀ i : Fin 3, Fin (α i + 1))
      (hb : Function.Bijective (fun q : Idx × Fin 4 ↦
        ((φ ^ q.2.val) (mkCubeDart α hodd (f q.1) s (cubeAvail_even α hodd _ s hs))).fst)),
      Function.Injective (fun i ↦ rotationFaceOf (gridGraph α) rot
        (mkCubeDart α hodd (f i) s (cubeAvail_even α hodd _ s hs))) :=
    fun {s} hs f hb i₁ i₂ hface ↦ by
      obtain ⟨_, _, _, h4, _, _⟩ := cube_fourFace_even_step hodd (f i₁) s hs
      obtain ⟨k, hk⟩ := perm_sameCycle_fin4 φ h4 ((rotationFaceOf_eq_iff _ _).mp hface)
      have hfst : ((φ ^ k.val)
            (mkCubeDart α hodd (f i₁) s (cubeAvail_even α hodd _ s hs))).fst =
          ((φ ^ (0 : Fin 4).val)
            (mkCubeDart α hodd (f i₂) s (cubeAvail_even α hodd _ s hs))).fst := by
        simpa using congrArg (fun z : (gridGraph α).Dart ↦ z.fst) hk
      exact (Prod.mk.inj (hb.1 hfst)).1
  { rot := rot, isRot := isGraphRotation_allOddCubeRotation α hodd
    connected := connected_gridGraph α
    minDeg := two_le_degree_gridGraph α ⟨0, 1, by decide, by have := hodd 0; omega,
      by have := hodd 1; omega⟩
    allFour := rotationFaceDegree_allOddCubeRotation α hodd
    IdxA := Idx, finA := inferInstance, dartA := dartA
    IdxB := Idx, finB := inferInstance, dartB := dartB
    faceA_inj := face_inj rfl _ hvertA, faceB_inj := face_inj rfl _ hvertB
    faceA_ne_faceB := fun i j hface ↦
      have hs : cubeDartSlot (dartB j) = 4 := cubeDartSlot_mkDart _ 4 _
      rotationFaceOf_ne_of_slot hodd _ rfl (dartB j) (by rw [hs]; decide)
        (by rw [hs, cubeStepSlot_idxA α hodd]; split_ifs <;> decide) hface
    vertA_bij := hvertA, vertB_bij := hvertB }

/-- The underlying rotation system of `Combinatorics.Grid.allOddCubePacking` is
`Combinatorics.Grid.allOddCubeRotation`. -/
@[simp]
theorem allOddCubePacking_rot (α : Fin 3 → ℕ) (hodd : ∀ i, α i % 2 = 1) :
    (allOddCubePacking α hodd).rot = allOddCubeRotation α hodd := by rfl

end AllOddCube

/-! ### 3. Boundary Wall 4-Face API -/

section AllOddWalls

private def wall0Fst (α : Fin 3 → ℕ) (hodd : ∀ i, α i % 2 = 1)
    (q : Fin ((α 1 + 1) / 2)) (r : Fin ((α 2 + 1) / 2)) : ∀ i : Fin 3, Fin (α i + 1)
  | 0 => ⟨α 0, Nat.lt_succ_self _⟩ | 1 => ⟨2 * q.val + 1, by have := q.isLt; have := hodd 1; omega⟩
  | 2 => ⟨2 * r.val, by have := r.isLt; have := hodd 2; omega⟩

private def wall1Fst (α : Fin 3 → ℕ) (hodd : ∀ i, α i % 2 = 1)
    (p : Fin ((α 0 + 1) / 2)) (r : Fin ((α 2 + 1) / 2)) : ∀ i : Fin 3, Fin (α i + 1)
  | 0 => ⟨2 * p.val, by have := p.isLt; have := hodd 0; omega⟩ | 1 => ⟨α 1, Nat.lt_succ_self _⟩
  | 2 => ⟨2 * r.val + 1, by have := r.isLt; have := hodd 2; omega⟩

private def wall2Fst (α : Fin 3 → ℕ) (hodd : ∀ i, α i % 2 = 1)
    (p : Fin ((α 0 + 1) / 2)) (q : Fin ((α 1 + 1) / 2)) : ∀ i : Fin 3, Fin (α i + 1)
  | 0 => ⟨2 * p.val + 1, by have := p.isLt; have := hodd 0; omega⟩
  | 1 => ⟨2 * q.val, by have := q.isLt; have := hodd 1; omega⟩ | 2 => ⟨α 2, Nat.lt_succ_self _⟩

/-- Boundary wall $4$-face base dart on the face $x_0 = \alpha_0$ directed from
$(\alpha_0, 2q+1, 2r)$ to $(\alpha_0, 2q, 2r)$. -/
def allOddWall0Dart (α : Fin 3 → ℕ) (hodd : ∀ i, α i % 2 = 1)
    (q : Fin ((α 1 + 1) / 2)) (r : Fin ((α 2 + 1) / 2)) : (gridGraph α).Dart :=
  mkCubeDart α hodd (wall0Fst α hodd q r) 2 (cubeAvail_even α hodd _ 2 rfl)

/-- Boundary wall $4$-face base dart on the face $x_1 = \alpha_1$ directed from
$(2p, \alpha_1, 2r+1)$ to $(2p, \alpha_1, 2r)$. -/
def allOddWall1Dart (α : Fin 3 → ℕ) (hodd : ∀ i, α i % 2 = 1)
    (p : Fin ((α 0 + 1) / 2)) (r : Fin ((α 2 + 1) / 2)) : (gridGraph α).Dart :=
  mkCubeDart α hodd (wall1Fst α hodd p r) 4 (cubeAvail_even α hodd _ 4 rfl)

/-- Boundary wall $4$-face base dart on the face $x_2 = \alpha_2$ directed from
$(2p+1, 2q, \alpha_2)$ to $(2p, 2q, \alpha_2)$. -/
def allOddWall2Dart (α : Fin 3 → ℕ) (hodd : ∀ i, α i % 2 = 1)
    (p : Fin ((α 0 + 1) / 2)) (q : Fin ((α 1 + 1) / 2)) : (gridGraph α).Dart :=
  mkCubeDart α hodd (wall2Fst α hodd p q) 0 (cubeAvail_even α hodd _ 0 rfl)

/-- Tail coordinate `0` of `Combinatorics.Grid.allOddWall0Dart`. -/
@[simp]
theorem allOddWall0Dart_fst_val_zero (α : Fin 3 → ℕ) (hodd : ∀ i, α i % 2 = 1)
    (q : Fin ((α 1 + 1) / 2)) (r : Fin ((α 2 + 1) / 2)) :
    ((allOddWall0Dart α hodd q r).fst 0).val = α 0 := by rfl

/-- Tail coordinate `1` of `Combinatorics.Grid.allOddWall0Dart`. -/
@[simp]
theorem allOddWall0Dart_fst_val_one (α : Fin 3 → ℕ) (hodd : ∀ i, α i % 2 = 1)
    (q : Fin ((α 1 + 1) / 2)) (r : Fin ((α 2 + 1) / 2)) :
    ((allOddWall0Dart α hodd q r).fst 1).val = 2 * q.val + 1 := by rfl

/-- Tail coordinate `2` of `Combinatorics.Grid.allOddWall0Dart`. -/
@[simp]
theorem allOddWall0Dart_fst_val_two (α : Fin 3 → ℕ) (hodd : ∀ i, α i % 2 = 1)
    (q : Fin ((α 1 + 1) / 2)) (r : Fin ((α 2 + 1) / 2)) :
    ((allOddWall0Dart α hodd q r).fst 2).val = 2 * r.val := by rfl

/-- Tail coordinate `0` of `Combinatorics.Grid.allOddWall1Dart`. -/
@[simp]
theorem allOddWall1Dart_fst_val_zero (α : Fin 3 → ℕ) (hodd : ∀ i, α i % 2 = 1)
    (p : Fin ((α 0 + 1) / 2)) (r : Fin ((α 2 + 1) / 2)) :
    ((allOddWall1Dart α hodd p r).fst 0).val = 2 * p.val := by rfl

/-- Tail coordinate `1` of `Combinatorics.Grid.allOddWall1Dart`. -/
@[simp]
theorem allOddWall1Dart_fst_val_one (α : Fin 3 → ℕ) (hodd : ∀ i, α i % 2 = 1)
    (p : Fin ((α 0 + 1) / 2)) (r : Fin ((α 2 + 1) / 2)) :
    ((allOddWall1Dart α hodd p r).fst 1).val = α 1 := by rfl

/-- Tail coordinate `2` of `Combinatorics.Grid.allOddWall1Dart`. -/
@[simp]
theorem allOddWall1Dart_fst_val_two (α : Fin 3 → ℕ) (hodd : ∀ i, α i % 2 = 1)
    (p : Fin ((α 0 + 1) / 2)) (r : Fin ((α 2 + 1) / 2)) :
    ((allOddWall1Dart α hodd p r).fst 2).val = 2 * r.val + 1 := by rfl

/-- Tail coordinate `0` of `Combinatorics.Grid.allOddWall2Dart`. -/
@[simp]
theorem allOddWall2Dart_fst_val_zero (α : Fin 3 → ℕ) (hodd : ∀ i, α i % 2 = 1)
    (p : Fin ((α 0 + 1) / 2)) (q : Fin ((α 1 + 1) / 2)) :
    ((allOddWall2Dart α hodd p q).fst 0).val = 2 * p.val + 1 := by rfl

/-- Tail coordinate `1` of `Combinatorics.Grid.allOddWall2Dart`. -/
@[simp]
theorem allOddWall2Dart_fst_val_one (α : Fin 3 → ℕ) (hodd : ∀ i, α i % 2 = 1)
    (p : Fin ((α 0 + 1) / 2)) (q : Fin ((α 1 + 1) / 2)) :
    ((allOddWall2Dart α hodd p q).fst 1).val = 2 * q.val := by rfl

/-- Tail coordinate `2` of `Combinatorics.Grid.allOddWall2Dart`. -/
@[simp]
theorem allOddWall2Dart_fst_val_two (α : Fin 3 → ℕ) (hodd : ∀ i, α i % 2 = 1)
    (p : Fin ((α 0 + 1) / 2)) (q : Fin ((α 1 + 1) / 2)) :
    ((allOddWall2Dart α hodd p q).fst 2).val = α 2 := by rfl

private lemma wall0_step (α : Fin 3 → ℕ) (hodd : ∀ i, α i % 2 = 1)
    (q : Fin ((α 1 + 1) / 2)) (r : Fin ((α 2 + 1) / 2)) :
    (cubeSlotSpec α hodd).stepSlot (wall0Fst α hodd q r) 2 = 4 := by
  have hp : cubeParity (wall0Fst α hodd q r) = true :=
    decide_eq_true_eq.mpr (by dsimp [wall0Fst]; have := hodd 0; omega)
  simp [Grid3DSlot.stepSlot, hp, cubeNextSlot, cubeSlotAvail, cubeAvail, wall0Fst]

private lemma wall1_step (α : Fin 3 → ℕ) (hodd : ∀ i, α i % 2 = 1)
    (p : Fin ((α 0 + 1) / 2)) (r : Fin ((α 2 + 1) / 2)) :
    (cubeSlotSpec α hodd).stepSlot (wall1Fst α hodd p r) 4 = 0 := by
  have hp : cubeParity (wall1Fst α hodd p r) = true :=
    decide_eq_true_eq.mpr (by dsimp [wall1Fst]; have := hodd 1; omega)
  simp [Grid3DSlot.stepSlot, hp, cubeNextSlot, cubeSlotAvail, cubeAvail, wall1Fst]

private lemma wall2_step (α : Fin 3 → ℕ) (hodd : ∀ i, α i % 2 = 1)
    (p : Fin ((α 0 + 1) / 2)) (q : Fin ((α 1 + 1) / 2)) :
    (cubeSlotSpec α hodd).stepSlot (wall2Fst α hodd p q) 0 = 2 := by
  have hp : cubeParity (wall2Fst α hodd p q) = true :=
    decide_eq_true_eq.mpr (by dsimp [wall2Fst]; have := hodd 2; omega)
  simp [Grid3DSlot.stepSlot, hp, cubeNextSlot, cubeSlotAvail, cubeAvail, wall2Fst]

/-- Exact coordinate trajectory around the boundary wall $4$-face rooted at
`Combinatorics.Grid.allOddWall0Dart`. -/
theorem rotationFacePerm_pow_allOddWall0Dart_fst (α : Fin 3 → ℕ) (hodd : ∀ i, α i % 2 = 1)
    (q : Fin ((α 1 + 1) / 2)) (r : Fin ((α 2 + 1) / 2)) (k : Fin 4) :
    let v := ((rotationFacePerm (gridGraph α) (allOddCubeRotation α hodd) ^ k.val)
      (allOddWall0Dart α hodd q r)).fst
    (v 0).val = α 0 ∧ (v 1).val = (if k = 0 ∨ k = 3 then 2 * q.val + 1 else 2 * q.val) ∧
      (v 2).val = (if k = 0 ∨ k = 1 then 2 * r.val else 2 * r.val + 1) := by
  have hfv := cubeFourFace_pow_val hodd (wall0Fst α hodd q r) 2 rfl k
  have h0 := hfv 0; have h1 := hfv 1; have h2 := hfv 2; rw [wall0_step] at h0 h1 h2
  dsimp [cubeSlotAxis, wall0Fst] at h0 h1 h2
  rw [cubeFlipVal_two_mul_add_one 2 rfl q.val] at h1
  rw [cubeFlipVal_two_mul 4 rfl r.val] at h2; exact ⟨h0, h1, h2⟩

/-- Exact coordinate trajectory around the boundary wall $4$-face rooted at
`Combinatorics.Grid.allOddWall1Dart`. -/
theorem rotationFacePerm_pow_allOddWall1Dart_fst (α : Fin 3 → ℕ) (hodd : ∀ i, α i % 2 = 1)
    (p : Fin ((α 0 + 1) / 2)) (r : Fin ((α 2 + 1) / 2)) (k : Fin 4) :
    let v := ((rotationFacePerm (gridGraph α) (allOddCubeRotation α hodd) ^ k.val)
      (allOddWall1Dart α hodd p r)).fst
    (v 0).val = (if k = 0 ∨ k = 1 then 2 * p.val else 2 * p.val + 1) ∧ (v 1).val = α 1 ∧
      (v 2).val = (if k = 0 ∨ k = 3 then 2 * r.val + 1 else 2 * r.val) := by
  have hfv := cubeFourFace_pow_val hodd (wall1Fst α hodd p r) 4 rfl k
  have h0 := hfv 0; have h1 := hfv 1; have h2 := hfv 2; rw [wall1_step] at h0 h1 h2
  dsimp [cubeSlotAxis, wall1Fst] at h0 h1 h2
  rw [cubeFlipVal_two_mul 0 rfl p.val] at h0
  rw [cubeFlipVal_two_mul_add_one 4 rfl r.val] at h2; exact ⟨h0, h1, h2⟩

/-- Exact coordinate trajectory around the boundary wall $4$-face rooted at
`Combinatorics.Grid.allOddWall2Dart`. -/
theorem rotationFacePerm_pow_allOddWall2Dart_fst (α : Fin 3 → ℕ) (hodd : ∀ i, α i % 2 = 1)
    (p : Fin ((α 0 + 1) / 2)) (q : Fin ((α 1 + 1) / 2)) (k : Fin 4) :
    let v := ((rotationFacePerm (gridGraph α) (allOddCubeRotation α hodd) ^ k.val)
      (allOddWall2Dart α hodd p q)).fst
    (v 0).val = (if k = 0 ∨ k = 3 then 2 * p.val + 1 else 2 * p.val) ∧
      (v 1).val = (if k = 0 ∨ k = 1 then 2 * q.val else 2 * q.val + 1) ∧ (v 2).val = α 2 := by
  have hfv := cubeFourFace_pow_val hodd (wall2Fst α hodd p q) 0 rfl k
  have h0 := hfv 0; have h1 := hfv 1; have h2 := hfv 2; rw [wall2_step] at h0 h1 h2
  dsimp [cubeSlotAxis, wall2Fst] at h0 h1 h2
  rw [cubeFlipVal_two_mul_add_one 0 rfl p.val] at h0
  rw [cubeFlipVal_two_mul 2 rfl q.val] at h1; exact ⟨h0, h1, h2⟩

private lemma wall_pair_eq_of_face {α : Fin 3 → ℕ} (hodd : ∀ i, α i % 2 = 1)
    {i j : Fin 3} {s : Fin 6} (hs : cubeSlotIsEven s = true)
    (x₁ x₂ : ∀ l : Fin 3, Fin (α l + 1)) (u₁ u₂ v₁ v₂ : ℕ)
    (hu₂ : (x₂ i).val = 2 * u₂ ∨ (x₂ i).val = 2 * u₂ + 1)
    (hv₂ : (x₂ j).val = 2 * v₂ ∨ (x₂ j).val = 2 * v₂ + 1)
    (hface : rotationFaceOf (gridGraph α) (allOddCubeRotation α hodd)
        (mkCubeDart α hodd x₁ s (cubeAvail_even α hodd x₁ s hs)) =
      rotationFaceOf (gridGraph α) (allOddCubeRotation α hodd)
        (mkCubeDart α hodd x₂ s (cubeAvail_even α hodd x₂ s hs)))
    (htraj : ∀ k : Fin 4,
      let w := ((rotationFacePerm (gridGraph α) (allOddCubeRotation α hodd) ^ k.val)
        (mkCubeDart α hodd x₁ s (cubeAvail_even α hodd x₁ s hs))).fst
      ((w i).val = 2 * u₁ ∨ (w i).val = 2 * u₁ + 1) ∧
      ((w j).val = 2 * v₁ ∨ (w j).val = 2 * v₁ + 1)) : u₁ = u₂ ∧ v₁ = v₂ := by
  obtain ⟨_, _, _, h4, _, _⟩ := cube_fourFace_even_step hodd x₁ s hs
  obtain ⟨k, hk⟩ := perm_sameCycle_fin4 _ h4 ((rotationFaceOf_eq_iff _ _).mp hface)
  obtain ⟨hi, hj⟩ := htraj k
  have hw1 := congrArg (fun z : (gridGraph α).Dart ↦ (z.fst i).val) hk
  have hw2 := congrArg (fun z : (gridGraph α).Dart ↦ (z.fst j).val) hk
  rw [Grid3DSlot.mkDart_fst] at hw1 hw2; omega

/-- Distinct pairs `(q, r)` select distinct faces of `Combinatorics.Grid.allOddCubeRotation`. -/
theorem rotationFaceOf_allOddWall0Dart_inj (α : Fin 3 → ℕ) (hodd : ∀ i, α i % 2 = 1) :
    Function.Injective (fun t : Fin ((α 1 + 1) / 2) × Fin ((α 2 + 1) / 2) ↦
      rotationFaceOf (gridGraph α) (allOddCubeRotation α hodd)
        (allOddWall0Dart α hodd t.1 t.2)) := by
  rintro ⟨q₁, r₁⟩ ⟨q₂, r₂⟩ h
  obtain ⟨hq, hr⟩ := wall_pair_eq_of_face hodd (i := 1) (j := 2) rfl
    (wall0Fst α hodd q₁ r₁) (wall0Fst α hodd q₂ r₂) q₁.val q₂.val r₁.val r₂.val
    (Or.inr rfl) (Or.inl rfl) h fun k ↦ by
      obtain ⟨_, h1, h2⟩ := rotationFacePerm_pow_allOddWall0Dart_fst α hodd q₁ r₁ k
      dsimp only [allOddWall0Dart] at h1 h2
      exact ⟨by split_ifs at h1 <;> omega, by split_ifs at h2 <;> omega⟩
  exact Prod.ext (Fin.ext hq) (Fin.ext hr)

/-- Distinct pairs `(p, r)` select distinct faces of `Combinatorics.Grid.allOddCubeRotation`. -/
theorem rotationFaceOf_allOddWall1Dart_inj (α : Fin 3 → ℕ) (hodd : ∀ i, α i % 2 = 1) :
    Function.Injective (fun t : Fin ((α 0 + 1) / 2) × Fin ((α 2 + 1) / 2) ↦
      rotationFaceOf (gridGraph α) (allOddCubeRotation α hodd)
        (allOddWall1Dart α hodd t.1 t.2)) := by
  rintro ⟨p₁, r₁⟩ ⟨p₂, r₂⟩ h
  obtain ⟨hp, hr⟩ := wall_pair_eq_of_face hodd (i := 0) (j := 2) rfl
    (wall1Fst α hodd p₁ r₁) (wall1Fst α hodd p₂ r₂) p₁.val p₂.val r₁.val r₂.val
    (Or.inl rfl) (Or.inr rfl) h fun k ↦ by
      obtain ⟨h0, _, h2⟩ := rotationFacePerm_pow_allOddWall1Dart_fst α hodd p₁ r₁ k
      dsimp only [allOddWall1Dart] at h0 h2
      exact ⟨by split_ifs at h0 <;> omega, by split_ifs at h2 <;> omega⟩
  exact Prod.ext (Fin.ext hp) (Fin.ext hr)

/-- Distinct pairs `(p, q)` select distinct faces of `Combinatorics.Grid.allOddCubeRotation`. -/
theorem rotationFaceOf_allOddWall2Dart_inj (α : Fin 3 → ℕ) (hodd : ∀ i, α i % 2 = 1) :
    Function.Injective (fun t : Fin ((α 0 + 1) / 2) × Fin ((α 1 + 1) / 2) ↦
      rotationFaceOf (gridGraph α) (allOddCubeRotation α hodd)
        (allOddWall2Dart α hodd t.1 t.2)) := by
  rintro ⟨p₁, q₁⟩ ⟨p₂, q₂⟩ h
  obtain ⟨hp, hq⟩ := wall_pair_eq_of_face hodd (i := 0) (j := 1) rfl
    (wall2Fst α hodd p₁ q₁) (wall2Fst α hodd p₂ q₂) p₁.val p₂.val q₁.val q₂.val
    (Or.inr rfl) (Or.inl rfl) h fun k ↦ by
      obtain ⟨h0, h1, _⟩ := rotationFacePerm_pow_allOddWall2Dart_fst α hodd p₁ q₁ k
      dsimp only [allOddWall2Dart] at h0 h1
      exact ⟨by split_ifs at h0 <;> omega, by split_ifs at h1 <;> omega⟩
  exact Prod.ext (Fin.ext hp) (Fin.ext hq)

/-- The $x_0$-boundary wall faces are disjoint from the $x_1$-boundary wall faces. -/
theorem rotationFaceOf_allOddWall0Dart_ne_wall1 (α : Fin 3 → ℕ) (hodd : ∀ i, α i % 2 = 1)
    (q : Fin ((α 1 + 1) / 2)) (r : Fin ((α 2 + 1) / 2))
    (p : Fin ((α 0 + 1) / 2)) (r' : Fin ((α 2 + 1) / 2)) :
    rotationFaceOf (gridGraph α) (allOddCubeRotation α hodd) (allOddWall0Dart α hodd q r) ≠
      rotationFaceOf (gridGraph α) (allOddCubeRotation α hodd)
        (allOddWall1Dart α hodd p r') :=
  have hs : cubeDartSlot (allOddWall0Dart α hodd q r) = 2 :=
    cubeDartSlot_mkDart _ 2 (cubeAvail_even α hodd _ 2 rfl)
  (rotationFaceOf_ne_of_slot hodd _ rfl (allOddWall0Dart α hodd q r)
    (by rw [hs]; decide) (by rw [hs, wall1_step]; decide)).symm

/-- The $x_0$-boundary wall faces are disjoint from the $x_2$-boundary wall faces. -/
theorem rotationFaceOf_allOddWall0Dart_ne_wall2 (α : Fin 3 → ℕ) (hodd : ∀ i, α i % 2 = 1)
    (q : Fin ((α 1 + 1) / 2)) (r : Fin ((α 2 + 1) / 2))
    (p : Fin ((α 0 + 1) / 2)) (q' : Fin ((α 1 + 1) / 2)) :
    rotationFaceOf (gridGraph α) (allOddCubeRotation α hodd) (allOddWall0Dart α hodd q r) ≠
      rotationFaceOf (gridGraph α) (allOddCubeRotation α hodd)
        (allOddWall2Dart α hodd p q') :=
  have hs : cubeDartSlot (allOddWall2Dart α hodd p q') = 0 :=
    cubeDartSlot_mkDart _ 0 (cubeAvail_even α hodd _ 0 rfl)
  rotationFaceOf_ne_of_slot hodd _ rfl (allOddWall2Dart α hodd p q')
    (by rw [hs]; decide) (by rw [hs, wall0_step]; decide)

/-- The $x_1$-boundary wall faces are disjoint from the $x_2$-boundary wall faces. -/
theorem rotationFaceOf_allOddWall1Dart_ne_wall2 (α : Fin 3 → ℕ) (hodd : ∀ i, α i % 2 = 1)
    (p : Fin ((α 0 + 1) / 2)) (r : Fin ((α 2 + 1) / 2))
    (p' : Fin ((α 0 + 1) / 2)) (q : Fin ((α 1 + 1) / 2)) :
    rotationFaceOf (gridGraph α) (allOddCubeRotation α hodd) (allOddWall1Dart α hodd p r) ≠
      rotationFaceOf (gridGraph α) (allOddCubeRotation α hodd)
        (allOddWall2Dart α hodd p' q) :=
  have hs : cubeDartSlot (allOddWall1Dart α hodd p r) = 4 :=
    cubeDartSlot_mkDart _ 4 (cubeAvail_even α hodd _ 4 rfl)
  (rotationFaceOf_ne_of_slot hodd _ rfl (allOddWall1Dart α hodd p r)
    (by rw [hs]; decide) (by rw [hs, wall2_step]; decide)).symm

end AllOddWalls

/-! ### 4. White's Theorem 4 (Three or More Odd Parameters) -/

section WhiteTheorem4

/-- Every all-odd $3$-dimensional grid graph `gridGraph α` admits a strong orientable
quadrilateral surface embedding. -/
theorem admitsQuadrilateralEmbedding_gridGraph_three_odd (α : Fin 3 → ℕ)
    (hodd : ∀ i, α i % 2 = 1) : (gridGraph α).AdmitsQuadrilateralEmbedding :=
  (allOddCubePacking α hodd).admitsQuadrilateralEmbedding

/-- White's quadrilateral orientable genus formula for every all-odd $3$-dimensional grid graph
`gridGraph α`. -/
theorem graphGenus_gridGraph_three_odd (α : Fin 3 → ℕ) (hodd : ∀ i, α i % 2 = 1) :
    ((gridGraph α).graphGenus : ℚ) =
      1 + ((gridGraph α).edgeFinset.card : ℚ) / 4 -
        (Fintype.card (∀ i : Fin 3, Fin (α i + 1)) : ℚ) / 2 :=
  (graphGenus_eq_euler_girth_iff (gridGraph α) (connected_gridGraph α)
    (by rw [girth_gridGraph α ⟨0, 1, by decide, by have := hodd 0; omega,
      by have := hodd 1; omega⟩])).mpr (admitsQuadrilateralEmbedding_gridGraph_three_odd α hodd)

private lemma doubleFourCyclePacking_of_head_three_odd :
    ∀ {k : ℕ} (hk : 3 ≤ k) (β : Fin k → ℕ),
      (∀ i : Fin 3, β ⟨i.val, by omega⟩ % 2 = 1) →
      Nonempty (DoubleFourCyclePacking (gridGraph β)) := by
  intro k hk; induction k, hk using Nat.le_induction with
  | base => intro β h3; exact ⟨allOddCubePacking β fun i ↦ by simpa using h3 i⟩
  | succ k hk ih =>
    intro β h3; obtain ⟨P⟩ := ih (Fin.init β) fun i ↦ by simpa [Fin.init] using h3 i
    let _ : DecidableRel (gridGraph (Fin.init β) □ pathGraph (β (Fin.last k) + 1)).Adj :=
      Classical.decRel _
    obtain ⟨Q⟩ := P.boxProd_pathGraph_add_one (β (Fin.last k))
    exact Fin.snoc_init_self β ▸ ⟨Q.iso (gridGraphSnocIso (Fin.init β) (β (Fin.last k))).symm⟩

private lemma exists_three_odd_equiv {k : ℕ} (hk : 3 ≤ k) (i₀ i₁ i₂ : Fin k)
    (h01 : i₀ ≠ i₁) (h02 : i₀ ≠ i₂) (h12 : i₁ ≠ i₂) :
    ∃ e : Fin k ≃ Fin k,
      e ⟨0, by omega⟩ = i₀ ∧ e ⟨1, by omega⟩ = i₁ ∧ e ⟨2, by omega⟩ = i₂ := by
  let a₀ : Fin k := ⟨0, by omega⟩; let a₁ : Fin k := ⟨1, by omega⟩
  let a₂ : Fin k := ⟨2, by omega⟩; let e₀ := Equiv.swap a₀ i₀; let j₁ := e₀.symm i₁
  have hj1 : j₁ ≠ a₀ := fun h ↦ h01 (by simpa [j₁, e₀] using congrArg e₀ h.symm)
  let e₀₁ := (Equiv.swap a₁ j₁).trans e₀
  have ha0 : e₀₁ a₀ = i₀ := by
    dsimp [e₀₁]; rw [Equiv.swap_apply_of_ne_of_ne (by simp [a₀, a₁, Fin.ext_iff]) hj1.symm]
    exact Equiv.swap_apply_left _ _
  have ha1 : e₀₁ a₁ = i₁ := by dsimp [e₀₁, j₁]; simp
  let j₂ := e₀₁.symm i₂
  have hj20 : j₂ ≠ a₀ := fun h ↦ h02 (by simpa [j₂, ha0] using congrArg e₀₁ h.symm)
  have hj21 : j₂ ≠ a₁ := fun h ↦ h12 (by simpa [j₂, ha1] using congrArg e₀₁ h.symm)
  refine ⟨(Equiv.swap a₂ j₂).trans e₀₁,
    by dsimp; rwa [Equiv.swap_apply_of_ne_of_ne (by simp [a₀, a₂, Fin.ext_iff]) hj20.symm],
    by dsimp; rwa [Equiv.swap_apply_of_ne_of_ne (by simp [a₁, a₂, Fin.ext_iff]) hj21.symm],
    by dsimp [j₂]; change e₀₁ ((Equiv.swap a₂ (e₀₁.symm i₂)) a₂) = i₂
       rw [Equiv.swap_apply_left, Equiv.apply_symm_apply]⟩

/-- White's Theorem 4 (embedding form): every $k$-dimensional grid graph with $k \ge 3$, positive
side lengths, and at least three odd parameters admits a strong orientable quadrilateral surface
embedding. -/
theorem admitsQuadrilateralEmbedding_gridGraph_of_three_odd {k : ℕ} (α : Fin k → ℕ) (hk : 3 ≤ k)
    (hpos : ∀ i, 1 ≤ α i)
    (hodd : ∃ i₀ i₁ i₂ : Fin k, i₀ ≠ i₁ ∧ i₀ ≠ i₂ ∧ i₁ ≠ i₂ ∧
      α i₀ % 2 = 1 ∧ α i₁ % 2 = 1 ∧ α i₂ % 2 = 1) :
    (gridGraph α).AdmitsQuadrilateralEmbedding := by
  obtain ⟨i₀, i₁, i₂, h01, h02, h12, ho0, ho1, ho2⟩ := hodd
  obtain ⟨e, he0, he1, he2⟩ := exists_three_odd_equiv hk i₀ i₁ i₂ h01 h02 h12
  obtain ⟨P⟩ := doubleFourCyclePacking_of_head_three_odd hk (α ∘ e) fun i ↦ by
    rcases fin3_cases i with rfl | rfl | rfl
    · simpa [he0] using ho0
    · simpa [he1] using ho1
    · simpa [he2] using ho2
  let Q := P.iso (gridGraphCongr e α)
  exact admitsQuadrilateralEmbedding_of_forall_faceDegree_eq_four Q.connected
    (two_le_degree_gridGraph α ⟨i₀, i₁, h01, hpos i₀, hpos i₁⟩) Q.isRot Q.allFour

/-- White's Theorem 4 (genus formula): every $k$-dimensional grid graph with $k \ge 3$, positive
side lengths, and at least three odd parameters attains the quadrilateral Euler lower bound on its
orientable genus. -/
theorem graphGenus_gridGraph_of_three_odd {k : ℕ} (α : Fin k → ℕ) (hk : 3 ≤ k)
    (hpos : ∀ i, 1 ≤ α i)
    (hodd : ∃ i₀ i₁ i₂ : Fin k, i₀ ≠ i₁ ∧ i₀ ≠ i₂ ∧ i₁ ≠ i₂ ∧
      α i₀ % 2 = 1 ∧ α i₁ % 2 = 1 ∧ α i₂ % 2 = 1) :
    ((gridGraph α).graphGenus : ℚ) =
      1 + ((gridGraph α).edgeFinset.card : ℚ) / 4 -
        (Fintype.card (∀ i : Fin k, Fin (α i + 1)) : ℚ) / 2 := by
  have ⟨i₀, i₁, _, h01, _⟩ := hodd
  exact (graphGenus_eq_euler_girth_iff (gridGraph α) (connected_gridGraph α)
    (by rw [girth_gridGraph α ⟨i₀, i₁, h01, hpos i₀, hpos i₁⟩])).mpr
    (admitsQuadrilateralEmbedding_gridGraph_of_three_odd α hk hpos hodd)

end WhiteTheorem4

end Combinatorics.Grid
