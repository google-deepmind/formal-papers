module

public import PaperLib.Combinatorics.Grid.GridGraph
public import PaperLib.Combinatorics.RibbonGraph.RotationMap.Planarity
public import PaperLib.Combinatorics.SurfaceEmbedding.BridgeGluing

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring

/-!
# Planar Low-Dimensional Grids and Rectangular Prisms

This module proves planarity for $1$- and $2$-dimensional grids and rectangular prisms
$G(\\alpha, 1, 1)$, constructs the explicit $4$-slot quadrilateral rotation system
`Combinatorics.Grid.prismGridPlanarRotation`, proves every face has degree $4$ and rotation genus
`0`, and deduces quadrilateral embeddability and genus `0` for `gridGraph ![α, 1, 1]`.

## Main declarations

- `Combinatorics.Grid.graphGenus_gridGraph_two_eq_zero`,
  `Combinatorics.Grid.graphGenus_gridGraph_one_eq_zero`: planarity of $1$- and $2$-dimensional
  grid graphs.
- `Combinatorics.Grid.prismGridPlanarRotation`,
  `Combinatorics.Grid.isGraphRotation_prismGridPlanarRotation`,
  `Combinatorics.Grid.rotationFaceDegree_prismGridPlanarRotation`,
  `Combinatorics.Grid.rotationGenus_prismGridPlanarRotation`,
  `Combinatorics.Grid.admitsQuadrilateralEmbedding_gridGraph_one_one`,
  `Combinatorics.Grid.graphGenus_gridGraph_one_one_eq_zero`: explicit planar quadrilateral
  rotation system and genus `0` for rectangular prisms.

## References

* Christian Millichap, Fabian Salinas, *Embedding Grid Graphs on Surfaces*, arXiv:2104.12270
  (2021) (source licensed under CC BY 4.0).
-/

public section

namespace Combinatorics.Grid

open SimpleGraph Equiv Equiv.Perm

/-! ### 1. Slot Helpers -/

section SlotHelpers
private lemma fin3_cases (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by revert i; decide

private lemma fin4_cases (s : Fin 4) : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 := by revert s; decide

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

private lemma decide_mod2_eq_zero_flip {a b c : ℕ} (hsum : b + c = 1) :
    decide ((a + c) % 2 = 0) = !decide ((a + b) % 2 = 0) := by
  by_cases h : (a + b) % 2 = 0 <;> simp [h, show ((a + c) % 2 = 0) ↔ ((a + b) % 2 ≠ 0) by omega]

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

end SlotHelpers

/-! ### 2. Planar 1D, 2D, and Prism Grid Genus -/

section PlanarPrisms

/-- Every finite $2$-dimensional grid graph `gridGraph ![m, n]` has orientable combinatorial genus
`0`. -/
theorem graphGenus_gridGraph_two_eq_zero (m n : ℕ) : (gridGraph ![m, n]).graphGenus = 0 :=
  (Iso.graphGenus_eq (gridGraphTwoIsoRectGrid m n)).trans
    (graphGenus_rectGridGraph (m + 1) (n + 1))

/-- Every finite $1$-dimensional grid graph `gridGraph ![n]` has orientable combinatorial genus
`0`. -/
theorem graphGenus_gridGraph_one_eq_zero (n : ℕ) : (gridGraph ![n]).graphGenus = 0 := by
  let f : (∀ i : Fin 1, Fin (![n] i + 1)) → Fin (n + 1) × Fin 1 := fun x ↦ (x 0, 0)
  have hinj : Function.Injective f := fun _ _ h ↦ funext fun i ↦ by
    fin_cases i; exact (Prod.mk.inj h).1
  have hadj : ∀ ⦃x y : ∀ i : Fin 1, Fin (![n] i + 1)⦄,
      (gridGraph ![n]).Adj x y → (rectGridGraph (n + 1) 1).Adj (f x) (f y) := by
    intro x y hxy; obtain ⟨i, hi, _⟩ := gridGraph_adj.mp hxy; fin_cases i
    rw [rectGridGraph_eq_boxProd, SimpleGraph.boxProd_adj]; exact Or.inl ⟨hi, rfl⟩
  have hle := (IsMinor.of_injective_of_adj hinj hadj).graphGenus_le
  rw [graphGenus_rectGridGraph (n + 1) 1] at hle; exact Nat.eq_zero_of_le_zero hle

private def prismSlotAvail (m : Bool × Bool) : Fin 4 → Bool
  | 0 => m.1 | 1 => true | 2 => m.2 | 3 => true

private def prismNextSlot (m : Bool × Bool) (s : Fin 4) : Fin 4 :=
  if prismSlotAvail m (s + 1) then s + 1 else s + 2

private def prismPrevSlot (m : Bool × Bool) (s : Fin 4) : Fin 4 :=
  if prismSlotAvail m (s + 3) then s + 3 else s + 2

private def prismOppSlot : Fin 4 → Fin 4 | 0 => 2 | 1 => 1 | 2 => 0 | 3 => 3

private def prismSlotAxis : Fin 4 → Fin 3 | 0 => 0 | 1 => 1 | 2 => 0 | 3 => 2

private def prismFlipVal : Fin 4 → ℕ → ℕ
  | 0, v => v + 1 | 1, v => 1 - v | 2, v => v - 1 | 3, v => 1 - v

private def prismSideSlot (p : Bool) : Fin 4 := if p then 1 else 3

private lemma prismSlot_laws : ∀ (m : Bool × Bool) (s : Fin 4), prismSlotAvail m s = true →
    prismSlotAvail m (prismNextSlot m s) = true ∧ prismSlotAvail m (prismPrevSlot m s) = true ∧
    prismPrevSlot m (prismNextSlot m s) = s ∧ prismNextSlot m (prismPrevSlot m s) = s := by
  decide

private lemma prismReach : ∀ (m : Bool × Bool) (s₁ s₂ : Fin 4),
    prismSlotAvail m s₁ = true → prismSlotAvail m s₂ = true →
    (s₂ = s₁ ∨ s₂ = prismNextSlot m s₁ ∨ s₂ = (prismNextSlot m)^[2] s₁ ∨
      s₂ = (prismNextSlot m)^[3] s₁) ∧
    (s₂ = s₁ ∨ s₂ = prismPrevSlot m s₁ ∨ s₂ = (prismPrevSlot m)^[2] s₁ ∨
      s₂ = (prismPrevSlot m)^[3] s₁) := by decide

private def prismAvail (α : ℕ) (x : ∀ i : Fin 3, Fin (![α, 1, 1] i + 1)) : Bool × Bool :=
  (decide ((x 0).val < α), decide (0 < (x 0).val))

private def prismParity {α : ℕ} (x : ∀ i : Fin 3, Fin (![α, 1, 1] i + 1)) : Bool :=
  decide (((x 1).val + (x 2).val) % 2 = 0)

private def prismDartSlot {α : ℕ} (d : (gridGraph ![α, 1, 1]).Dart) : Fin 4 :=
  if (d.fst 0).val + 1 = (d.snd 0).val then 0
  else if (d.snd 0).val + 1 = (d.fst 0).val then 2
  else if (d.fst 1).val ≠ (d.snd 1).val then 1 else 3

private lemma prismDartSlot_eq_cases {α : ℕ} (d : (gridGraph ![α, 1, 1]).Dart) :
    ((d.fst 0).val + 1 = (d.snd 0).val ∧ d.fst 1 = d.snd 1 ∧ d.fst 2 = d.snd 2 ∧
      prismDartSlot d = 0) ∨
    ((d.snd 0).val + 1 = (d.fst 0).val ∧ d.fst 1 = d.snd 1 ∧ d.fst 2 = d.snd 2 ∧
      prismDartSlot d = 2) ∨
    (d.fst 0 = d.snd 0 ∧ (d.fst 1).val + (d.snd 1).val = 1 ∧ d.fst 2 = d.snd 2 ∧
      prismDartSlot d = 1) ∨
    (d.fst 0 = d.snd 0 ∧ d.fst 1 = d.snd 1 ∧ (d.fst 2).val + (d.snd 2).val = 1 ∧
      prismDartSlot d = 3) := by
  obtain ⟨i, hi, heq⟩ := gridGraph_adj.mp d.adj; rw [SimpleGraph.pathGraph_adj] at hi
  rcases fin3_cases i with rfl | rfl | rfl <;> dsimp at hi
  · have h1 := heq 1 (by decide); have h2 := heq 2 (by decide)
    rcases hi with h | h
    · exact Or.inl ⟨h, h1, h2, by simp [prismDartSlot, h]⟩
    · exact Or.inr <| Or.inl ⟨h, h1, h2,
        by simp [prismDartSlot, h, show (d.fst 0).val + 1 ≠ (d.snd 0).val by omega]⟩
  · have h0 := heq 0 (by decide)
    have : (d.fst 1).val < 2 := (d.fst 1).isLt; have : (d.snd 1).val < 2 := (d.snd 1).isLt
    exact Or.inr <| Or.inr <| Or.inl ⟨h0, by omega, heq 2 (by decide), by
      simp [prismDartSlot, congrArg Fin.val h0, show (d.fst 1).val ≠ (d.snd 1).val by omega]⟩
  · have h0 := heq 0 (by decide); have h1 := heq 1 (by decide)
    have : (d.fst 2).val < 2 := (d.fst 2).isLt; have : (d.snd 2).val < 2 := (d.snd 2).isLt
    exact Or.inr <| Or.inr <| Or.inr
      ⟨h0, h1, by omega, by simp [prismDartSlot, congrArg Fin.val h0, congrArg Fin.val h1]⟩

private lemma prismSlotAvail_dart {α : ℕ} (d : (gridGraph ![α, 1, 1]).Dart) :
    prismSlotAvail (prismAvail α d.fst) (prismDartSlot d) = true := by
  rcases prismDartSlot_eq_cases d with
      ⟨h, _, _, hs⟩ | ⟨h, _, _, hs⟩ | ⟨_, _, _, hs⟩ | ⟨_, _, _, hs⟩ <;> rw [hs]
  · have hlt : (d.snd 0).val < α + 1 := (d.snd 0).isLt
    simp only [prismSlotAvail, prismAvail, decide_eq_true_eq]; omega
  · simp only [prismSlotAvail, prismAvail, decide_eq_true_eq]; omega
  · rfl
  · rfl

private lemma prismDartSlot_symm {α : ℕ} (d : (gridGraph ![α, 1, 1]).Dart) :
    prismDartSlot d.symm = prismOppSlot (prismDartSlot d) := by
  rcases prismDartSlot_eq_cases d with
      ⟨h, _, _, hs⟩ | ⟨h, _, _, hs⟩ | ⟨h0, h1, _, hs⟩ | ⟨h0, h1, _, hs⟩ <;>
    rw [hs, prismDartSlot, show d.symm.fst = d.snd from rfl, show d.symm.snd = d.fst from rfl] <;>
    dsimp only [prismOppSlot]
  · simp [h, show (d.snd 0).val + 1 ≠ (d.fst 0).val by omega]
  · simp [h]
  · simp [congrArg Fin.val h0, show (d.snd 1).val ≠ (d.fst 1).val by omega]
  · simp [congrArg Fin.val h0, congrArg Fin.val h1]

private lemma prismFlipVal_lt {α : ℕ} (x : ∀ i : Fin 3, Fin (![α, 1, 1] i + 1)) (s : Fin 4)
    (hs : prismSlotAvail (prismAvail α x) s = true) :
    prismFlipVal s (x (prismSlotAxis s)).val < ![α, 1, 1] (prismSlotAxis s) + 1 := by
  rcases fin4_cases s with rfl | rfl | rfl | rfl <;> dsimp [prismSlotAxis, prismFlipVal]
  · have : (x 0).val < α := by simpa [prismSlotAvail, prismAvail] using hs
    omega
  · omega
  · have : 0 < (x 0).val := by simpa [prismSlotAvail, prismAvail] using hs
    have hlt : (x 0).val < α + 1 := (x 0).isLt; omega
  · omega

private lemma prismFlipVal_adj {α : ℕ} (x : ∀ i : Fin 3, Fin (![α, 1, 1] i + 1)) (s : Fin 4)
    (hs : prismSlotAvail (prismAvail α x) s = true) :
    (x (prismSlotAxis s)).val + 1 = prismFlipVal s (x (prismSlotAxis s)).val ∨
      prismFlipVal s (x (prismSlotAxis s)).val + 1 = (x (prismSlotAxis s)).val := by
  rcases fin4_cases s with rfl | rfl | rfl | rfl <;> dsimp [prismSlotAxis, prismFlipVal]
  · left; rfl
  · have : (x 1).val < 2 := (x 1).isLt; omega
  · have : 0 < (x 0).val := by simpa [prismSlotAvail, prismAvail] using hs
    right; omega
  · have : (x 2).val < 2 := (x 2).isLt; omega

private lemma prismDartSlot_mk (α : ℕ) (x : ∀ i : Fin 3, Fin (![α, 1, 1] i + 1)) (s : Fin 4)
    (hs : prismSlotAvail (prismAvail α x) s = true) :
    prismDartSlot ⟨(x, update3 x (prismSlotAxis s) (prismFlipVal s (x (prismSlotAxis s)).val)
        (prismFlipVal_lt x s hs)),
      gridGraph_adj_update3 x (prismSlotAxis s) _
        (prismFlipVal_lt x s hs) (prismFlipVal_adj x s hs)⟩ = s := by
  have h0 := update3_val x (prismSlotAxis s) 0 _ (prismFlipVal_lt x s hs)
  have h1 := update3_val x (prismSlotAxis s) 1 _ (prismFlipVal_lt x s hs)
  have : (x 1).val < 2 := (x 1).isLt; rw [prismDartSlot]; dsimp only; rw [h0, h1]
  rcases fin4_cases s with rfl | rfl | rfl | rfl
  · simp [prismSlotAxis, prismFlipVal]
  · simp only [prismSlotAxis, prismFlipVal, Fin.reduceEq, ↓reduceIte]
    split_ifs <;> first | rfl | omega
  · have : 0 < (x 0).val := by simpa [prismSlotAvail, prismAvail] using hs
    simp only [prismSlotAxis, prismFlipVal, Fin.reduceEq, ↓reduceIte]
    split_ifs <;> first | rfl | omega
  · simp only [prismSlotAxis, Fin.reduceEq, ↓reduceIte]; split_ifs <;> first | rfl | omega

private lemma prism_mk_eta {α : ℕ} (d : (gridGraph ![α, 1, 1]).Dart) :
    (⟨(d.fst, update3 d.fst (prismSlotAxis (prismDartSlot d))
        (prismFlipVal (prismDartSlot d) (d.fst (prismSlotAxis (prismDartSlot d))).val)
        (prismFlipVal_lt d.fst (prismDartSlot d) (prismSlotAvail_dart d))),
      gridGraph_adj_update3 d.fst (prismSlotAxis (prismDartSlot d)) _
        (prismFlipVal_lt d.fst (prismDartSlot d) (prismSlotAvail_dart d))
        (prismFlipVal_adj d.fst (prismDartSlot d) (prismSlotAvail_dart d))⟩ :
      (gridGraph ![α, 1, 1]).Dart) = d := by
  refine Dart.ext _ _ (Prod.ext rfl (fin3_eq ?_ ?_ ?_)) <;> dsimp only <;> rw [update3_val] <;>
    rcases prismDartSlot_eq_cases d with
      ⟨h0, h1, h2, hs⟩ | ⟨h0, h1, h2, hs⟩ | ⟨h0, h1, h2, hs⟩ | ⟨h0, h1, h2, hs⟩ <;>
    rw [hs] <;> dsimp [prismSlotAxis, prismFlipVal]
  all_goals first
    | exact h0 | exact congrArg Fin.val h0 | exact congrArg Fin.val h1 | exact congrArg Fin.val h2
    | omega

private abbrev prismSlotSpec (α : ℕ) : Grid3DSlot ![α, 1, 1] 4 where
  avail x := prismSlotAvail (prismAvail α x); parity := prismParity
  nextSlot x := prismNextSlot (prismAvail α x); prevSlot x := prismPrevSlot (prismAvail α x)
  oppSlot := prismOppSlot; slotAxis := prismSlotAxis
  flipVal := prismFlipVal; dartSlot := prismDartSlot; laws x := prismSlot_laws (prismAvail α x)
  reach x s₁ s₂ h₁ h₂ := by
    cases hp : prismParity x <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · rcases (prismReach _ _ _ h₁ h₂).2 with h | h | h | h <;>
        first | exact ⟨0, h.symm⟩ | exact ⟨1, h.symm⟩ | exact ⟨2, h.symm⟩ | exact ⟨3, h.symm⟩
    · rcases (prismReach _ _ _ h₁ h₂).1 with h | h | h | h <;>
        first | exact ⟨0, h.symm⟩ | exact ⟨1, h.symm⟩ | exact ⟨2, h.symm⟩ | exact ⟨3, h.symm⟩
  avail_dart := prismSlotAvail_dart; dartSlot_symm := prismDartSlot_symm
  flip_lt := prismFlipVal_lt; flip_adj := prismFlipVal_adj
  dartSlot_mk := prismDartSlot_mk α; mk_eta := prism_mk_eta

private abbrev mkPrismDart (α : ℕ) := (prismSlotSpec α).mkDart

private lemma prismAvail_1 (α : ℕ) (x : ∀ i : Fin 3, Fin (![α, 1, 1] i + 1)) :
    (prismSlotSpec α).avail x 1 = true := rfl

private lemma prismAvail_3 (α : ℕ) (x : ∀ i : Fin 3, Fin (![α, 1, 1] i + 1)) :
    (prismSlotSpec α).avail x 3 = true := rfl

private lemma prismAvail_side {α : ℕ} (x : ∀ i : Fin 3, Fin (![α, 1, 1] i + 1)) (p : Bool) :
    (prismSlotSpec α).avail x (prismSideSlot p) = true := by cases p <;> rfl

private lemma prismSideSlot_eq (p : Bool) : prismSideSlot p = 1 ∨ prismSideSlot p = 3 := by
  cases p <;> simp [prismSideSlot]

private lemma prismOppSlot_side (p : Bool) :
    prismOppSlot (prismSideSlot p) = prismSideSlot p := by cases p <;> rfl

private lemma prismParity_snd_of_slot02 {α : ℕ} (x : ∀ i : Fin 3, Fin (![α, 1, 1] i + 1))
    {s : Fin 4} (hs : prismSlotAvail (prismAvail α x) s = true) (h02 : s = 0 ∨ s = 2) :
    prismParity (mkPrismDart α x s hs).snd = prismParity x := by
  have h1 := (prismSlotSpec α).mkDart_snd_val x s hs 1
  have h2 := (prismSlotSpec α).mkDart_snd_val x s hs 2
  rcases h02 with rfl | rfl <;> dsimp [prismParity] <;>
    simp only [prismSlotAxis, Fin.reduceEq, ↓reduceIte] at h1 h2 <;> rw [h1, h2]

private lemma prismParity_snd_of_slot13 {α : ℕ} (x : ∀ i : Fin 3, Fin (![α, 1, 1] i + 1))
    {s : Fin 4} (hs : prismSlotAvail (prismAvail α x) s = true) (h13 : s = 1 ∨ s = 3) :
    prismParity (mkPrismDart α x s hs).snd = !prismParity x := by
  have h1 := (prismSlotSpec α).mkDart_snd_val x s hs 1
  have h2 := (prismSlotSpec α).mkDart_snd_val x s hs 2
  have : (x 1).val < 2 := (x 1).isLt; have : (x 2).val < 2 := (x 2).isLt
  rcases h13 with rfl | rfl <;>
    simp only [prismSlotAxis, prismFlipVal, Fin.reduceEq, ↓reduceIte] at h1 h2 <;>
    dsimp only [prismParity] <;> rw [h1, h2]
  · simpa [Nat.add_comm] using
      decide_mod2_eq_zero_flip (a := (x 2).val) (b := (x 1).val) (c := 1 - (x 1).val) (by omega)
  · exact
      decide_mod2_eq_zero_flip (a := (x 1).val) (b := (x 2).val) (c := 1 - (x 2).val) (by omega)

private lemma prism_unstep_of_eq {α : ℕ} (x : ∀ i : Fin 3, Fin (![α, 1, 1] i + 1)) (p : Bool)
    (hp : prismParity x = p) :
    (prismSlotSpec α).unstepSlot x 0 = prismSideSlot (!p) ∧
    (prismSlotSpec α).unstepSlot x 2 = prismSideSlot p ∧
    (prismSlotSpec α).unstepSlot x (prismSideSlot p) =
      (if (x 0).val < α then 0 else prismSideSlot (!p)) ∧
    (prismSlotSpec α).unstepSlot x (prismSideSlot (!p)) =
      (if 0 < (x 0).val then 2 else prismSideSlot p) := by
  cases p <;> simp [Grid3DSlot.unstepSlot, hp, prismSideSlot, prismNextSlot, prismPrevSlot,
    prismSlotAvail, prismAvail]

/-- The explicit $4$-slot planar quadrilateral graph rotation system on `gridGraph ![α, 1, 1]`
using cyclic order `(right, flip_y, left, flip_z)` at vertices with `(y + z) % 2 = 0` and
`(right, flip_z, left, flip_y)` at vertices with `(y + z) % 2 = 1`. -/
def prismGridPlanarRotation (α : ℕ) : Equiv.Perm (gridGraph ![α, 1, 1]).Dart :=
  (prismSlotSpec α).rot

/-- `Combinatorics.Grid.prismGridPlanarRotation` preserves dart tails. -/
@[simp]
theorem prismGridPlanarRotation_fst (α : ℕ) (d : (gridGraph ![α, 1, 1]).Dart) :
    (prismGridPlanarRotation α d).fst = d.fst := by
  rfl

/-- `Combinatorics.Grid.prismGridPlanarRotation α` is a valid graph rotation system on
`gridGraph ![α, 1, 1]`. -/
theorem isGraphRotation_prismGridPlanarRotation (α : ℕ) :
    SimpleGraph.IsGraphRotation (gridGraph ![α, 1, 1]) (prismGridPlanarRotation α) :=
  (prismSlotSpec α).isGraphRotation

private lemma prism_fourFace_right {α : ℕ} (d : (gridGraph ![α, 1, 1]).Dart)
    (hs : prismDartSlot d = 0) :
    let φ := rotationFacePerm (gridGraph ![α, 1, 1]) (prismGridPlanarRotation α)
    (φ ^ 4) d = d ∧ φ d ≠ d ∧ (φ ^ 2) d ≠ d := by
  have hx0 : (d.fst 0).val < α := by
    have h := prismSlotAvail_dart d; rw [hs] at h; simpa [prismSlotAvail, prismAvail] using h
  have hs0 : (prismSlotSpec α).avail d.fst 0 = true := by simpa [prismSlotAvail, prismAvail]
  have hd : d = mkPrismDart α d.fst 0 hs0 :=
    ((prismSlotSpec α).mkDart_eta d).symm.trans ((prismSlotSpec α).mkDart_congr rfl hs _ _)
  let d₀ := mkPrismDart α d.fst 0 hs0; let s' := prismSideSlot (prismParity d.fst)
  have hs' := prismAvail_side d₀.snd (prismParity d.fst); let d₁ := mkPrismDart α d₀.snd s' hs'
  have hax : (0 : Fin 3) ≠ prismSlotAxis s' := by
    dsimp [s', prismSideSlot]; cases prismParity d.fst <;> decide
  have hx₂₀ : 0 < (d₁.snd 0).val := by
    dsimp only [d₁, d₀]; rw [(prismSlotSpec α).mkDart_snd_ne _ _ _ hax,
      (prismSlotSpec α).mkDart_snd_eq _ 0 _ (j := 0) rfl]
    dsimp [prismFlipVal]; omega
  have hs2 : (prismSlotSpec α).avail d₁.snd 2 = true := by simpa [prismSlotAvail, prismAvail]
  let d₂ := mkPrismDart α d₁.snd 2 hs2; have hs3 := prismAvail_side d₂.snd (prismParity d.fst)
  let d₃ := mkPrismDart α d₂.snd s' hs3
  have hp1 := prismParity_snd_of_slot02 d.fst hs0 (Or.inl rfl)
  have hp2 : prismParity d₁.snd = !prismParity d.fst :=
    hp1 ▸ prismParity_snd_of_slot13 d₀.snd hs' (prismSideSlot_eq _)
  have hp3 : prismParity d₂.snd = !prismParity d.fst :=
    (prismParity_snd_of_slot02 d₁.snd hs2 (Or.inr rfl)).trans hp2
  have hx4 : d₃.snd = d.fst := by
    have : (d.fst 1).val < 2 := (d.fst 1).isLt; have : (d.fst 2).val < 2 := (d.fst 2).isLt
    refine fin3_eq ?_ ?_ ?_ <;> cases hp : prismParity d.fst <;>
      (dsimp only [d₃, d₂, d₁, d₀]
       simp only [Grid3DSlot.mkDart_snd_val, s', prismSideSlot, hp, ↓reduceIte,
         Bool.false_eq_true, prismSlotAxis, prismFlipVal, Fin.reduceEq]) <;> omega
  have hne1 : d₀.snd ≠ d.fst := fun h ↦ by
    have hv := congrArg (fun z : ∀ i, Fin (![α, 1, 1] i + 1) ↦ (z 0).val) h
    dsimp only [d₀] at hv; rw [(prismSlotSpec α).mkDart_snd_eq _ 0 _ (j := 0) rfl] at hv
    dsimp [prismFlipVal] at hv; omega
  have hne2 : d₁.snd ≠ d.fst := fun h ↦ by
    have hv := congrArg (fun z : ∀ i, Fin (![α, 1, 1] i + 1) ↦ (z 0).val) h
    dsimp only [d₁, d₀] at hv; rw [(prismSlotSpec α).mkDart_snd_ne _ _ _ hax,
      (prismSlotSpec α).mkDart_snd_eq _ 0 _ (j := 0) rfl] at hv
    dsimp [prismFlipVal] at hv; omega
  rw [hd]
  exact ((prismSlotSpec α).fourFace_of_cycle hs0 hs' hs2 hs3 rfl rfl rfl hx4
      (prism_unstep_of_eq d₀.snd _ hp1).2.1
      (by change (prismSlotSpec α).unstepSlot d₁.snd (prismOppSlot s') = _; rw [prismOppSlot_side]
          simpa [s', hx₂₀] using (prism_unstep_of_eq d₁.snd _ hp2).2.2.2)
      (by change (prismSlotSpec α).unstepSlot d₂.snd (prismOppSlot 2) = _
          dsimp only [prismOppSlot]; simpa [s'] using (prism_unstep_of_eq d₂.snd _ hp3).1)
      (by change (prismSlotSpec α).unstepSlot d.fst (prismOppSlot s') = _; rw [prismOppSlot_side]
          simpa [s', hx0] using (prism_unstep_of_eq d.fst _ rfl).2.2.1)
      hne1 hne2).2.2.2

private lemma prism_facePerm_two_left {α : ℕ} (d : (gridGraph ![α, 1, 1]).Dart)
    (hs : prismDartSlot d = 2) :
    prismDartSlot
      ((rotationFacePerm (gridGraph ![α, 1, 1]) (prismGridPlanarRotation α) ^ 2) d) = 0 := by
  let φ := rotationFacePerm (gridGraph ![α, 1, 1]) (prismGridPlanarRotation α)
  have hs2 : (prismSlotSpec α).avail d.fst 2 = true := by
    have h := prismSlotAvail_dart d; rwa [hs] at h
  have hd : d = mkPrismDart α d.fst 2 hs2 :=
    ((prismSlotSpec α).mkDart_eta d).symm.trans ((prismSlotSpec α).mkDart_congr rfl hs _ _)
  let d₀ := mkPrismDart α d.fst 2 hs2; let s' := prismSideSlot (!prismParity d.fst)
  have hs' := prismAvail_side d₀.snd (!prismParity d.fst); let d₁ := mkPrismDart α d₀.snd s' hs'
  have hx₂_lt : (d₁.snd 0).val < α := by
    have : (d.fst 0).val < α + 1 := (d.fst 0).isLt
    have : 0 < (d.fst 0).val := by simpa [prismSlotAvail, prismAvail] using hs2
    have hax : (0 : Fin 3) ≠ prismSlotAxis s' := by
      dsimp [s', prismSideSlot]; cases prismParity d.fst <;> decide
    dsimp only [d₁, d₀]; rw [(prismSlotSpec α).mkDart_snd_ne _ _ _ hax,
      (prismSlotSpec α).mkDart_snd_eq _ 2 _ (j := 0) rfl]
    dsimp [prismFlipVal]; omega
  have hs0 : (prismSlotSpec α).avail d₁.snd 0 = true := by simpa [prismSlotAvail, prismAvail]
  have hp1 := prismParity_snd_of_slot02 d.fst hs2 (Or.inr rfl)
  have hp2 : prismParity d₁.snd = !prismParity d.fst :=
    hp1 ▸ prismParity_snd_of_slot13 d₀.snd hs' (prismSideSlot_eq _)
  have h1 : φ d₀ = d₁ := (prismSlotSpec α).facePerm_mk _ _ rfl (prism_unstep_of_eq d₀.snd _ hp1).1
  have h2 : φ d₁ = mkPrismDart α d₁.snd 0 hs0 := (prismSlotSpec α).facePerm_mk _ _ rfl (by
    change (prismSlotSpec α).unstepSlot d₁.snd (prismOppSlot s') = _
    rw [prismOppSlot_side]; simpa [s', hx₂_lt] using (prism_unstep_of_eq d₁.snd _ hp2).2.2.1)
  rw [pow_two, Perm.mul_apply, hd, h1, h2]; exact (prismSlotSpec α).dartSlot_mkDart _ _ _

private lemma prism_fourFace_endCap {α : ℕ} (d : (gridGraph ![α, 1, 1]).Dart)
    (hs : prismDartSlot d = 1)
    (hcap : (prismParity d.fst = true ∧ (d.fst 0).val = 0) ∨
      (prismParity d.fst = false ∧ (d.fst 0).val = α)) :
    let φ := rotationFacePerm (gridGraph ![α, 1, 1]) (prismGridPlanarRotation α)
    (φ ^ 4) d = d ∧ φ d ≠ d ∧ (φ ^ 2) d ≠ d := by
  have hd : d = mkPrismDart α d.fst 1 (prismAvail_1 α d.fst) :=
    ((prismSlotSpec α).mkDart_eta d).symm.trans ((prismSlotSpec α).mkDart_congr rfl hs _ _)
  let d₀ := mkPrismDart α d.fst 1 (prismAvail_1 α d.fst)
  let d₁ := mkPrismDart α d₀.snd 3 (prismAvail_3 α d₀.snd)
  let d₂ := mkPrismDart α d₁.snd 1 (prismAvail_1 α d₁.snd)
  let d₃ := mkPrismDart α d₂.snd 3 (prismAvail_3 α d₂.snd)
  have hx10 : (d₀.snd 0).val = (d.fst 0).val :=
    (prismSlotSpec α).mkDart_snd_ne _ 1 _ (by decide : (0 : Fin 3) ≠ prismSlotAxis 1)
  have hx20 : (d₁.snd 0).val = (d.fst 0).val :=
    ((prismSlotSpec α).mkDart_snd_ne _ 3 _ (by decide : (0 : Fin 3) ≠ prismSlotAxis 3)).trans hx10
  have hx30 : (d₂.snd 0).val = (d.fst 0).val :=
    ((prismSlotSpec α).mkDart_snd_ne _ 1 _ (by decide : (0 : Fin 3) ≠ prismSlotAxis 1)).trans hx20
  have hp1 := prismParity_snd_of_slot13 d.fst (prismAvail_1 α d.fst) (Or.inl rfl)
  have hp2 : prismParity d₁.snd = prismParity d.fst := by
    rw [show d₁.snd = (mkPrismDart α d₀.snd 3 (prismAvail_3 α d₀.snd)).snd from rfl,
      prismParity_snd_of_slot13 d₀.snd (prismAvail_3 α d₀.snd) (Or.inr rfl), hp1, Bool.not_not]
  have hp3 : prismParity d₂.snd = !prismParity d.fst := by
    rw [show d₂.snd = (mkPrismDart α d₁.snd 1 (prismAvail_1 α d₁.snd)).snd from rfl,
      prismParity_snd_of_slot13 d₁.snd (prismAvail_1 α d₁.snd) (Or.inl rfl), hp2]
  have hstep : ∀ (t : Fin 4) (x : ∀ i : Fin 3, Fin (![α, 1, 1] i + 1)),
      (x 0).val = (d.fst 0).val → ((t = 1 ∧ prismParity x = !prismParity d.fst) ∨
       (t = 3 ∧ prismParity x = prismParity d.fst)) →
      (prismSlotSpec α).unstepSlot x t = if t = 1 then 3 else 1 := fun t x hx ht ↦ by
    rcases hcap with ⟨hp, h0⟩ | ⟨hp, h0⟩ <;> rcases ht with ⟨rfl, hpx⟩ | ⟨rfl, hpx⟩
    · simpa [prismSideSlot, hx, h0] using (prism_unstep_of_eq x false (by simp [hpx, hp])).2.2.2
    · simpa [prismSideSlot, hx, h0] using (prism_unstep_of_eq x true (by simp [hpx, hp])).2.2.2
    · simpa [prismSideSlot, hx, h0] using (prism_unstep_of_eq x true (by simp [hpx, hp])).2.2.1
    · simpa [prismSideSlot, hx, h0] using (prism_unstep_of_eq x false (by simp [hpx, hp])).2.2.1
  have : (d.fst 1).val < 2 := (d.fst 1).isLt; have : (d.fst 2).val < 2 := (d.fst 2).isLt
  have hx4 : d₃.snd = d.fst := by
    refine fin3_eq ?_ ?_ ?_ <;> (dsimp only [d₃, d₂, d₁, d₀]; simp only
      [Grid3DSlot.mkDart_snd_val, prismSlotAxis, prismFlipVal, Fin.reduceEq, ↓reduceIte]) <;>
      omega
  have hne1 : d₀.snd ≠ d.fst := fun h ↦ by
    have hv := congrArg (fun z : ∀ i, Fin (![α, 1, 1] i + 1) ↦ (z 1).val) h
    dsimp only [d₀] at hv; rw [(prismSlotSpec α).mkDart_snd_eq _ 1 _ (j := 1) rfl] at hv
    dsimp [prismFlipVal] at hv; omega
  have hne2 : d₁.snd ≠ d.fst := fun h ↦ by
    have hv := congrArg (fun z : ∀ i, Fin (![α, 1, 1] i + 1) ↦ (z 2).val) h
    dsimp only [d₁, d₀] at hv; rw [(prismSlotSpec α).mkDart_snd_eq _ 3 _ (j := 2) rfl,
      (prismSlotSpec α).mkDart_snd_ne _ 1 _ (by decide : (2 : Fin 3) ≠ prismSlotAxis 1)] at hv
    dsimp [prismFlipVal] at hv; omega
  rw [hd]
  exact ((prismSlotSpec α).fourFace_of_cycle _ _ _ _ rfl rfl rfl hx4
      (hstep 1 d₀.snd hx10 (Or.inl ⟨rfl, hp1⟩)) (hstep 3 d₁.snd hx20 (Or.inr ⟨rfl, hp2⟩))
      (hstep 1 d₂.snd hx30 (Or.inl ⟨rfl, hp3⟩)) (hstep 3 d.fst rfl (Or.inr ⟨rfl, rfl⟩))
      hne1 hne2).2.2.2

/-- Every face of `Combinatorics.Grid.prismGridPlanarRotation α` has degree `4`. -/
theorem rotationFaceDegree_prismGridPlanarRotation (α : ℕ)
    (f : SimpleGraph.RotationFace (gridGraph ![α, 1, 1]) (prismGridPlanarRotation α)) :
    SimpleGraph.rotationFaceDegree (gridGraph ![α, 1, 1]) (prismGridPlanarRotation α) f = 4 := by
  obtain ⟨d, rfl⟩ := rotationFaceOf_surjective _ _ f
  let φ := rotationFacePerm (gridGraph ![α, 1, 1]) (prismGridPlanarRotation α)
  have deg2 : ∀ d', prismDartSlot d' = 2 → rotationFaceDegree (gridGraph ![α, 1, 1])
      (prismGridPlanarRotation α)
      (rotationFaceOf (gridGraph ![α, 1, 1]) (prismGridPlanarRotation α) d') = 4 := fun d' h2 ↦ by
    have hrf : rotationFaceOf (gridGraph ![α, 1, 1]) (prismGridPlanarRotation α) d' =
        rotationFaceOf (gridGraph ![α, 1, 1]) (prismGridPlanarRotation α) ((φ ^ 2) d') := by
      rw [pow_two, Perm.mul_apply, rotationFaceOf_facePerm, rotationFaceOf_facePerm]
    rw [hrf]; exact (prismSlotSpec α).faceDegree_eq_four _
      (prism_fourFace_right _ (prism_facePerm_two_left d' h2))
  have snd_flip : prismDartSlot d = 1 ∨ prismDartSlot d = 3 →
      (d.snd 0).val = (d.fst 0).val ∧ prismParity d.snd = !prismParity d.fst := fun h13 ↦ by
    have hfst : d.snd = (mkPrismDart α d.fst (prismDartSlot d) (prismSlotAvail_dart d)).snd :=
      congrArg (fun z : (gridGraph ![α, 1, 1]).Dart ↦ z.snd) ((prismSlotSpec α).mkDart_eta d).symm
    have hax : (0 : Fin 3) ≠ prismSlotAxis (prismDartSlot d) := by
      rcases h13 with h | h <;> rw [h] <;> decide
    exact ⟨hfst ▸ (prismSlotSpec α).mkDart_snd_ne _ _ _ hax,
      hfst ▸ prismParity_snd_of_slot13 d.fst _ h13⟩
  have hfst_φ : (φ d).fst = d.snd :=
    rotationFacePerm_fst (isGraphRotation_prismGridPlanarRotation α) d
  have hslot : prismDartSlot (φ d) =
      (prismSlotSpec α).unstepSlot d.snd (prismOppSlot (prismDartSlot d)) :=
    (prismSlotSpec α).dartSlot_facePerm d
  generalize hs : prismDartSlot d = s; rcases fin4_cases s with rfl | rfl | rfl | rfl
  · exact (prismSlotSpec α).faceDegree_eq_four d (prism_fourFace_right d hs)
  · obtain ⟨hsnd0, hpar⟩ := snd_flip (Or.inl hs); cases hp : prismParity d.fst
    · by_cases hx0 : (d.fst 0).val = α
      · exact (prismSlotSpec α).faceDegree_eq_four d
          (prism_fourFace_endCap d hs (Or.inr ⟨hp, hx0⟩))
      · have hxlt : (d.fst 0).val < α := by have := (d.fst 0).isLt; dsimp at this; omega
        rw [← rotationFaceOf_facePerm _ _ d]
        refine (prismSlotSpec α).faceDegree_eq_four _ (prism_fourFace_right _ ?_)
        change prismDartSlot (φ d) = 0; rw [hslot, hs]; dsimp only [prismOppSlot]
        simpa [prismSideSlot, hsnd0, hxlt] using
          (prism_unstep_of_eq d.snd true (by simp [hpar, hp])).2.2.1
    · by_cases hx0 : (d.fst 0).val = 0
      · exact (prismSlotSpec α).faceDegree_eq_four d
          (prism_fourFace_endCap d hs (Or.inl ⟨hp, hx0⟩))
      · have hxpos : 0 < (d.fst 0).val := Nat.pos_of_ne_zero hx0
        rw [← rotationFaceOf_facePerm _ _ d]; refine deg2 _ ?_
        change prismDartSlot (φ d) = 2; rw [hslot, hs]; dsimp only [prismOppSlot]
        simpa [prismSideSlot, hsnd0, hxpos] using
          (prism_unstep_of_eq d.snd false (by simp [hpar, hp])).2.2.2
  · exact deg2 d hs
  · obtain ⟨hsnd0, hpar⟩ := snd_flip (Or.inr hs); rw [← rotationFaceOf_facePerm _ _ d]
    cases hp : prismParity d.fst
    · by_cases hx0 : (d.fst 0).val = 0
      · refine (prismSlotSpec α).faceDegree_eq_four _ (prism_fourFace_endCap _ ?_
          (Or.inl ⟨by rw [hfst_φ, hpar, hp]; rfl, by rw [hfst_φ, hsnd0, hx0]⟩))
        change prismDartSlot (φ d) = 1; rw [hslot, hs]; dsimp only [prismOppSlot]
        simpa [prismSideSlot, hsnd0, hx0] using
          (prism_unstep_of_eq d.snd true (by simp [hpar, hp])).2.2.2
      · have hxpos : 0 < (d.fst 0).val := Nat.pos_of_ne_zero hx0
        refine deg2 _ ?_; change prismDartSlot (φ d) = 2; rw [hslot, hs]
        dsimp only [prismOppSlot]; simpa [prismSideSlot, hsnd0, hxpos] using
          (prism_unstep_of_eq d.snd true (by simp [hpar, hp])).2.2.2
    · by_cases hx0 : (d.fst 0).val = α
      · refine (prismSlotSpec α).faceDegree_eq_four _ (prism_fourFace_endCap _ ?_
          (Or.inr ⟨by rw [hfst_φ, hpar, hp]; rfl, by rw [hfst_φ, hsnd0, hx0]⟩))
        change prismDartSlot (φ d) = 1; rw [hslot, hs]; dsimp only [prismOppSlot]
        simpa [prismSideSlot, hsnd0, hx0] using
          (prism_unstep_of_eq d.snd false (by simp [hpar, hp])).2.2.1
      · have hxlt : (d.fst 0).val < α := by have := (d.fst 0).isLt; dsimp at this; omega
        refine (prismSlotSpec α).faceDegree_eq_four _ (prism_fourFace_right _ ?_)
        change prismDartSlot (φ d) = 0; rw [hslot, hs]; dsimp only [prismOppSlot]
        simpa [prismSideSlot, hsnd0, hxlt] using
          (prism_unstep_of_eq d.snd false (by simp [hpar, hp])).2.2.1

/-- `Combinatorics.Grid.prismGridPlanarRotation α` has rotation genus `0` (with $4\alpha + 2$
quadrilateral faces). -/
theorem rotationGenus_prismGridPlanarRotation (α : ℕ) :
    SimpleGraph.rotationGenus (gridGraph ![α, 1, 1]) (prismGridPlanarRotation α) = 0 := by
  let G := gridGraph ![α, 1, 1]; let ρ := prismGridPlanarRotation α
  have h4F : 4 * Fintype.card (RotationFace G ρ) = 2 * G.edgeFinset.card := by
    calc 4 * Fintype.card (RotationFace G ρ)
        = ∑ _f : RotationFace G ρ, (4 : ℕ) := by
          rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]
      _ = ∑ f : RotationFace G ρ, rotationFaceDegree G ρ f :=
          Finset.sum_congr rfl fun f _ ↦ (rotationFaceDegree_prismGridPlanarRotation α f).symm
      _ = 2 * G.edgeFinset.card := sum_rotationFaceDegree_eq_two_mul_card_edges G ρ
  have hV : Fintype.card (∀ i : Fin 3, Fin (![α, 1, 1] i + 1)) = 4 * α + 4 := by
    rw [card_gridGraph_vertex, Fin.prod_univ_three]; dsimp; ring
  have hE : G.edgeFinset.card = 8 * α + 4 := by
    rw [card_edgeFinset_gridGraph, Fin.sum_univ_three]
    simp only [show Finset.univ.erase (0 : Fin 3) = {1, 2} by decide,
      show Finset.univ.erase (1 : Fin 3) = {0, 2} by decide,
      show Finset.univ.erase (2 : Fin 3) = {0, 1} by decide,
      Finset.prod_pair (by decide : (1 : Fin 3) ≠ 2),
      Finset.prod_pair (by decide : (0 : Fin 3) ≠ 2),
      Finset.prod_pair (by decide : (0 : Fin 3) ≠ 1)]
    dsimp; ring
  have heul := euler_formula_of_isGraphRotation (connected_gridGraph ![α, 1, 1])
    ⟨mkPrismDart α (fun _ ↦ 0) 1 (prismAvail_1 α _)⟩ (isGraphRotation_prismGridPlanarRotation α)
  dsimp only [G, ρ] at h4F hE heul; rw [hV, hE] at heul; omega

/-- Every prism grid `gridGraph ![α, 1, 1]` with `1 ≤ α` admits a strong orientable
quadrilateral surface embedding. -/
theorem admitsQuadrilateralEmbedding_gridGraph_one_one (α : ℕ) (hα : 1 ≤ α) :
    (gridGraph ![α, 1, 1]).AdmitsQuadrilateralEmbedding :=
  admitsQuadrilateralEmbedding_of_forall_faceDegree_eq_four (connected_gridGraph ![α, 1, 1])
    (two_le_degree_gridGraph ![α, 1, 1] ⟨0, 1, by decide, hα, by dsimp; omega⟩)
    (isGraphRotation_prismGridPlanarRotation α) (rotationFaceDegree_prismGridPlanarRotation α)

/-- Every prism grid `gridGraph ![α, 1, 1]` has orientable combinatorial genus `0`. -/
theorem graphGenus_gridGraph_one_one_eq_zero (α : ℕ) : (gridGraph ![α, 1, 1]).graphGenus = 0 := by
  have hle := graphGenus_le_rotationGenus (isGraphRotation_prismGridPlanarRotation α)
  rw [rotationGenus_prismGridPlanarRotation α] at hle; exact Nat.eq_zero_of_le_zero hle

end PlanarPrisms

end Combinatorics.Grid
