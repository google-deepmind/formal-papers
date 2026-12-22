module

public import PaperLib.Combinatorics.Grid.GridGraph
public import PaperLib.Combinatorics.RibbonGraph.RotationMap.Faces

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Three-Wall Boundary Shell Planar Rotation System on 3D Grids

This module defines the three-wall $3$-dimensional boundary shell graph
`Combinatorics.Grid.threeWallShellGraph` on vertices of `gridGraph ![α₀, α₁, α₂]` having at least
one maximal coordinate (`v 0 = α₀ ∨ v 1 = α₁ ∨ v 2 = α₂`), equips it with a uniform $6$-slot
planar rotation system `Combinatorics.Grid.threeWallShellRotation`, proves connectedness and
planarity ($g = 0$), and exposes the wall $4$-face and outer perimeter face degree API used for
handle-gluing three-dimensional grids with all even side lengths.

## Main declarations

- `Combinatorics.Grid.threeWallShellGraph`, `Combinatorics.Grid.threeWallShellGraph_adj`,
  `Combinatorics.Grid.threeWallShellGraph_connected`: three-wall induced subgraph of
  `gridGraph ![α₀, α₁, α₂]` and connectedness.
- `Combinatorics.Grid.threeWallShellRotation`, `Combinatorics.Grid.threeWallShellRotation_fst`,
  `Combinatorics.Grid.isGraphRotation_threeWallShellRotation`: explicit $6$-slot planar rotation
  system along `(+e₀, -e₂, +e₁, -e₀, +e₂, -e₁)`.
- `Combinatorics.Grid.threeWallShellWall0Dart`, `Combinatorics.Grid.threeWallShellWall1Dart`,
  `Combinatorics.Grid.threeWallShellWall2Dart`, `Combinatorics.Grid.threeWallShellOuterDart`:
  anchor darts on the three walls and the outer boundary face.
- `Combinatorics.Grid.card_rotationFace_threeWallShellRotation`,
  `Combinatorics.Grid.rotationGenus_threeWallShellRotation`,
  `Combinatorics.Grid.rotationFaceDegree_threeWallShellRotation_ne_outer`,
  `Combinatorics.Grid.rotationFaceDegree_threeWallShellOuterDart`: exact face count
  $\alpha_1\alpha_2 + \alpha_0\alpha_2 + \alpha_0\alpha_1 + 1$, planarity ($g = 0$), and outer
  boundary face degree $2\alpha_0 + 2\alpha_1 + 2\alpha_2$.

## References

* Christian Millichap, Fabian Salinas, *Embedding Grid Graphs on Surfaces*, arXiv:2104.12270
  (2021) (source licensed under CC BY 4.0).
-/

public section

namespace Combinatorics.Grid

open SimpleGraph Equiv Equiv.Perm

/-! ### 1. Slot Rotation Helpers -/

section Helpers

private lemma fin3_cases (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by revert i; decide

private lemma fin4_cases (s : Fin 4) : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 := by revert s; decide

private lemma fin6_cases (s : Fin 6) : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 ∨ s = 5 := by
  revert s; decide

private lemma fin3_eq {α : Fin 3 → ℕ} {x y : ∀ i : Fin 3, Fin (α i + 1)}
    (h0 : (x 0).val = (y 0).val) (h1 : (x 1).val = (y 1).val) (h2 : (x 2).val = (y 2).val) :
    x = y :=
  funext fun j ↦ Fin.ext <| by rcases fin3_cases j with rfl | rfl | rfl <;> assumption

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

private structure ShellSlotSpec {V : Type*} (G : SimpleGraph V) (N : ℕ) where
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

private lemma ShellSlotSpec.mkDart_congr {V : Type*} {G : SimpleGraph V} {N : ℕ}
    (S : ShellSlotSpec G N) {v₁ v₂ : V} (hv : v₁ = v₂) {s₁ s₂ : Fin N} (hs : s₁ = s₂)
    (h₁ : S.avail v₁ s₁ = true) (h₂ : S.avail v₂ s₂ = true) :
    S.mkDart v₁ s₁ h₁ = S.mkDart v₂ s₂ h₂ := by subst hv hs; rfl

private def ShellSlotSpec.rot {V : Type*} {G : SimpleGraph V} {N : ℕ}
    (S : ShellSlotSpec G N) : Perm G.Dart where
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

private lemma ShellSlotSpec.rot_fst {V : Type*} {G : SimpleGraph V} {N : ℕ}
    (S : ShellSlotSpec G N) (d : G.Dart) : (S.rot d).fst = d.fst :=
  S.mkDart_fst _ _ _

private lemma ShellSlotSpec.isGraphRotation {V : Type*} {G : SimpleGraph V} {N : ℕ}
    (S : ShellSlotSpec G N) : IsGraphRotation G S.rot := by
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

private lemma ShellSlotSpec.facePerm_mk {V : Type*} {G : SimpleGraph V} {N : ℕ}
    (S : ShellSlotSpec G N) {v v' : V} {s s' : Fin N}
    (hs : S.avail v s = true) (hs' : S.avail v' s' = true)
    (hx : (S.mkDart v s hs).snd = v') (hstep : S.prevSlot v' (S.oppSlot s) = s') :
    rotationFacePerm G S.rot (S.mkDart v s hs) = S.mkDart v' s' hs' := by
  rw [rotationFacePerm_apply]
  change S.mkDart (S.mkDart v s hs).symm.fst _
    (S.laws _ _ (S.avail_dart _)).2.1 = S.mkDart v' s' hs'
  have hfst : (S.mkDart v s hs).symm.fst = v' := hx
  exact S.mkDart_congr hfst (by rw [hfst, S.dartSlot_symm, S.dartSlot_mk, hstep]) _ hs'

private lemma ShellSlotSpec.fourFace_of_cycle {V : Type*} {G : SimpleGraph V} {N : ℕ}
    (S : ShellSlotSpec G N) {v₀ v₁ v₂ v₃ : V} {s₀ s₁ s₂ s₃ : Fin N}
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

private lemma ShellSlotSpec.faceDegree_eq_four {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {N : ℕ} (S : ShellSlotSpec G N) (d : G.Dart)
    (h : let φ := rotationFacePerm G S.rot; (φ ^ 4) d = d ∧ φ d ≠ d ∧ (φ ^ 2) d ≠ d) :
    rotationFaceDegree G S.rot (rotationFaceOf G S.rot d) = 4 := by
  rw [rotationFaceDegree_eq_minimalPeriod]
  exact minimalPeriod_eq_four_of_perm _ d h.1 h.2.1 h.2.2

end Helpers

/-! ### 2. The Three-Wall Shell Graph and Connectedness -/

section ShellGraph

/-- The three-wall boundary shell subgraph of `gridGraph ![α₀, α₁, α₂]`, induced on all
grid vertices having at least one maximal coordinate (`v 0 = α₀ ∨ v 1 = α₁ ∨ v 2 = α₂`). -/
def threeWallShellGraph (α₀ α₁ α₂ : ℕ) :
    SimpleGraph {v : ∀ i : Fin 3, Fin (![α₀, α₁, α₂] i + 1) //
      (v 0).val = α₀ ∨ (v 1).val = α₁ ∨ (v 2).val = α₂} :=
  (gridGraph ![α₀, α₁, α₂]).induce
    {v | (v 0).val = α₀ ∨ (v 1).val = α₁ ∨ (v 2).val = α₂}

/-- Adjacency characterization in `Combinatorics.Grid.threeWallShellGraph`. -/
@[simp]
theorem threeWallShellGraph_adj (α₀ α₁ α₂ : ℕ)
    (u v : {w : ∀ i : Fin 3, Fin (![α₀, α₁, α₂] i + 1) //
      (w 0).val = α₀ ∨ (w 1).val = α₁ ∨ (w 2).val = α₂}) :
    (threeWallShellGraph α₀ α₁ α₂).Adj u v ↔ (gridGraph ![α₀, α₁, α₂]).Adj u.val v.val := by
  rfl

/-- Decidable adjacency for `Combinatorics.Grid.threeWallShellGraph`. -/
instance instDecidableRelThreeWallShellGraphAdj (α₀ α₁ α₂ : ℕ) :
    DecidableRel (threeWallShellGraph α₀ α₁ α₂).Adj :=
  fun u v ↦ decidable_of_iff ((gridGraph ![α₀, α₁, α₂]).Adj u.val v.val)
    (threeWallShellGraph_adj α₀ α₁ α₂ u v).symm

private def shellCorner (α₀ α₁ α₂ : ℕ) (x₀ x₁ x₂ : ℕ)
    (h₀ : x₀ < α₀ + 1) (h₁ : x₁ < α₁ + 1) (h₂ : x₂ < α₂ + 1) :
    ∀ i : Fin 3, Fin (![α₀, α₁, α₂] i + 1)
  | 0 => ⟨x₀, h₀⟩ | 1 => ⟨x₁, h₁⟩ | 2 => ⟨x₂, h₂⟩

private def shellUpdate {α₀ α₁ α₂ : ℕ} (x : ∀ i : Fin 3, Fin (![α₀, α₁, α₂] i + 1))
    (i : Fin 3) (v : ℕ) (hv : v < ![α₀, α₁, α₂] i + 1) :
    ∀ j : Fin 3, Fin (![α₀, α₁, α₂] j + 1) :=
  fun j ↦ if h : j = i then ⟨v, h ▸ hv⟩ else x j

private lemma shellUpdate_val {α₀ α₁ α₂ : ℕ} (x : ∀ i : Fin 3, Fin (![α₀, α₁, α₂] i + 1))
    (i j : Fin 3) (v : ℕ) (hv : v < ![α₀, α₁, α₂] i + 1) :
    (shellUpdate x i v hv j).val = if j = i then v else (x j).val := by
  by_cases h : j = i
  · subst h; simp [shellUpdate]
  · simp [shellUpdate, h]

private def shellApex (α₀ α₁ α₂ : ℕ) :
    {v : ∀ i : Fin 3, Fin (![α₀, α₁, α₂] i + 1) //
      (v 0).val = α₀ ∨ (v 1).val = α₁ ∨ (v 2).val = α₂} :=
  ⟨shellCorner α₀ α₁ α₂ α₀ α₁ α₂ (Nat.lt_succ_self α₀) (Nat.lt_succ_self α₁)
    (Nat.lt_succ_self α₂), Or.inl rfl⟩

private lemma shellReach_axis (α₀ α₁ α₂ : ℕ) (i : Fin 3)
    (u : {v : ∀ j : Fin 3, Fin (![α₀, α₁, α₂] j + 1) //
      (v 0).val = α₀ ∨ (v 1).val = α₁ ∨ (v 2).val = α₂})
    (hpres : ∀ (t : ℕ) (ht : t < ![α₀, α₁, α₂] i + 1),
      let w := shellUpdate u.val i t ht
      (w 0).val = α₀ ∨ (w 1).val = α₁ ∨ (w 2).val = α₂)
    (d : ℕ) (hd : (u.val i).val + d ≤ ![α₀, α₁, α₂] i) :
    (threeWallShellGraph α₀ α₁ α₂).Reachable u
      ⟨shellUpdate u.val i ((u.val i).val + d) (Nat.lt_succ_of_le hd), hpres _ _⟩ := by
  induction d with
  | zero =>
    have heq : shellUpdate u.val i ((u.val i).val + 0) (Nat.lt_succ_of_le hd) = u.val := by
      refine funext fun j ↦ Fin.ext ?_
      rw [shellUpdate_val]
      by_cases h : j = i
      · subst h; simp
      · simp [h]
    have hsub : (⟨shellUpdate u.val i ((u.val i).val + 0) (Nat.lt_succ_of_le hd), hpres _ _⟩ :
        {v // (v 0).val = α₀ ∨ (v 1).val = α₁ ∨ (v 2).val = α₂}) = u := Subtype.ext heq
    rw [hsub]
  | succ k ih =>
    have hadj : (threeWallShellGraph α₀ α₁ α₂).Adj
        ⟨shellUpdate u.val i ((u.val i).val + k) (by omega), hpres _ _⟩
        ⟨shellUpdate u.val i ((u.val i).val + (k + 1)) (Nat.lt_succ_of_le hd), hpres _ _⟩ := by
      rw [threeWallShellGraph_adj, gridGraph_adj]
      refine ⟨i, ?_, fun j hj ↦ Fin.ext ?_⟩
      · rw [SimpleGraph.pathGraph_adj]; simp only [shellUpdate_val, ↓reduceIte]; left; rfl
      · simp only [shellUpdate_val, hj, ↓reduceIte]
    exact (ih (by omega)).trans hadj.reachable

private lemma shellReach_apex (α₀ α₁ α₂ : ℕ)
    (u : {v : ∀ j : Fin 3, Fin (![α₀, α₁, α₂] j + 1) //
      (v 0).val = α₀ ∨ (v 1).val = α₁ ∨ (v 2).val = α₂}) :
    (threeWallShellGraph α₀ α₁ α₂).Reachable u (shellApex α₀ α₁ α₂) := by
  rcases u.prop with h0 | h1 | h2
  · have hr1 := shellReach_axis α₀ α₁ α₂ 1 u
      (fun t ht ↦ Or.inl (by rw [shellUpdate_val]; simp [h0]))
      (α₁ - (u.val 1).val) (by dsimp; omega)
    set u₁ : {v // _} := ⟨_, _⟩
    have hu10 : (u₁.val 0).val = α₀ := by simp [u₁, shellUpdate_val, h0]
    have hu11 : (u₁.val 1).val = α₁ := by
      have := (u.val 1).isLt; dsimp at this; simp only [u₁, shellUpdate_val, ↓reduceIte]; omega
    have hr2 := shellReach_axis α₀ α₁ α₂ 2 u₁
      (fun t ht ↦ Or.inl (by rw [shellUpdate_val]; simp [hu10]))
      (α₂ - (u₁.val 2).val) (by dsimp; omega)
    set u₂ : {v // _} := ⟨_, _⟩
    have heq : u₂ = shellApex α₀ α₁ α₂ := Subtype.ext <| fin3_eq
      (by simp [u₂, shellUpdate_val, hu10, shellApex, shellCorner])
      (by simp [u₂, shellUpdate_val, hu11, shellApex, shellCorner])
      (by have := (u₁.val 2).isLt; dsimp at this
          simp [u₂, shellUpdate_val, shellApex, shellCorner]; omega)
    exact hr1.trans (heq ▸ hr2)
  · have hr0 := shellReach_axis α₀ α₁ α₂ 0 u
      (fun t ht ↦ Or.inr (Or.inl (by rw [shellUpdate_val]; simp [h1])))
      (α₀ - (u.val 0).val) (by dsimp; omega)
    set u₀ : {v // _} := ⟨_, _⟩
    have hu00 : (u₀.val 0).val = α₀ := by
      have := (u.val 0).isLt; dsimp at this; simp only [u₀, shellUpdate_val, ↓reduceIte]; omega
    have hu01 : (u₀.val 1).val = α₁ := by simp [u₀, shellUpdate_val, h1]
    have hr2 := shellReach_axis α₀ α₁ α₂ 2 u₀
      (fun t ht ↦ Or.inl (by rw [shellUpdate_val]; simp [hu00]))
      (α₂ - (u₀.val 2).val) (by dsimp; omega)
    set u₂ : {v // _} := ⟨_, _⟩
    have heq : u₂ = shellApex α₀ α₁ α₂ := Subtype.ext <| fin3_eq
      (by simp [u₂, shellUpdate_val, hu00, shellApex, shellCorner])
      (by simp [u₂, shellUpdate_val, hu01, shellApex, shellCorner])
      (by have := (u₀.val 2).isLt; dsimp at this
          simp [u₂, shellUpdate_val, shellApex, shellCorner]; omega)
    exact hr0.trans (heq ▸ hr2)
  · have hr0 := shellReach_axis α₀ α₁ α₂ 0 u
      (fun t ht ↦ Or.inr (Or.inr (by rw [shellUpdate_val]; simp [h2])))
      (α₀ - (u.val 0).val) (by dsimp; omega)
    set u₀ : {v // _} := ⟨_, _⟩
    have hu00 : (u₀.val 0).val = α₀ := by
      have := (u.val 0).isLt; dsimp at this; simp only [u₀, shellUpdate_val, ↓reduceIte]; omega
    have hu02 : (u₀.val 2).val = α₂ := by simp [u₀, shellUpdate_val, h2]
    have hr1 := shellReach_axis α₀ α₁ α₂ 1 u₀
      (fun t ht ↦ Or.inl (by rw [shellUpdate_val]; simp [hu00]))
      (α₁ - (u₀.val 1).val) (by dsimp; omega)
    set u₂ : {v // _} := ⟨_, _⟩
    have heq : u₂ = shellApex α₀ α₁ α₂ := Subtype.ext <| fin3_eq
      (by simp [u₂, shellUpdate_val, hu00, shellApex, shellCorner])
      (by have := (u₀.val 1).isLt; dsimp at this
          simp [u₂, shellUpdate_val, shellApex, shellCorner]; omega)
      (by simp [u₂, shellUpdate_val, hu02, shellApex, shellCorner])
    exact hr0.trans (heq ▸ hr1)

/-- `Combinatorics.Grid.threeWallShellGraph α₀ α₁ α₂` is connected. -/
theorem threeWallShellGraph_connected (α₀ α₁ α₂ : ℕ) :
    (threeWallShellGraph α₀ α₁ α₂).Connected :=
  { preconnected := fun u v ↦ (shellReach_apex α₀ α₁ α₂ u).trans (shellReach_apex α₀ α₁ α₂ v).symm
    nonempty := ⟨shellApex α₀ α₁ α₂⟩ }

end ShellGraph

/-! ### 3. Explicit 6-Slot Planar Rotation System on the Three-Wall Shell -/

section ShellRotation

private def shellMaskAvail (m : Bool × Bool × Bool × Bool × Bool × Bool) : Fin 6 → Bool
  | 0 => m.1 | 1 => m.2.1 | 2 => m.2.2.1 | 3 => m.2.2.2.1 | 4 => m.2.2.2.2.1 | 5 => m.2.2.2.2.2

private def shellNextSlot (m : Bool × Bool × Bool × Bool × Bool × Bool) (s : Fin 6) : Fin 6 :=
  if shellMaskAvail m (s + 1) then s + 1
  else if shellMaskAvail m (s + 2) then s + 2
  else if shellMaskAvail m (s + 3) then s + 3
  else if shellMaskAvail m (s + 4) then s + 4
  else if shellMaskAvail m (s + 5) then s + 5 else s

private def shellPrevSlot (m : Bool × Bool × Bool × Bool × Bool × Bool) (s : Fin 6) : Fin 6 :=
  if shellMaskAvail m (s + 5) then s + 5
  else if shellMaskAvail m (s + 4) then s + 4
  else if shellMaskAvail m (s + 3) then s + 3
  else if shellMaskAvail m (s + 2) then s + 2
  else if shellMaskAvail m (s + 1) then s + 1 else s

private lemma shellSlot_laws : ∀ (m : Bool × Bool × Bool × Bool × Bool × Bool) (s : Fin 6),
    shellMaskAvail m s = true →
    shellMaskAvail m (shellNextSlot m s) = true ∧ shellMaskAvail m (shellPrevSlot m s) = true ∧
    shellPrevSlot m (shellNextSlot m s) = s ∧ shellNextSlot m (shellPrevSlot m s) = s := by
  decide

private lemma shellSlot_reach : ∀ (m : Bool × Bool × Bool × Bool × Bool × Bool) (s₁ s₂ : Fin 6),
    shellMaskAvail m s₁ = true → shellMaskAvail m s₂ = true →
    s₂ = s₁ ∨ s₂ = shellNextSlot m s₁ ∨ s₂ = (shellNextSlot m)^[2] s₁ ∨
      s₂ = (shellNextSlot m)^[3] s₁ ∨ s₂ = (shellNextSlot m)^[4] s₁ ∨
      s₂ = (shellNextSlot m)^[5] s₁ := by
  decide

private lemma shellPrev_w0_1 (m0 m1 m2 m3 m5 : Bool) {p : Prop} [Decidable p] (hp : p) :
    shellPrevSlot (m0, m1, m2, m3, decide p, m5) 5 = 4 := by
  rw [decide_eq_true hp]; revert m0 m1 m2 m3 m5; decide

private lemma shellPrev_w0_2 (m1 m2 m3 m4 : Bool) {p q : Prop} [Decidable p] [Decidable q]
    (hq : ¬ q) (hp : p) :
    shellPrevSlot (decide q, m1, m2, m3, m4, decide p) 1 = 5 := by
  rw [decide_eq_true hp, decide_eq_false hq]; revert m1 m2 m3 m4; decide

private lemma shellPrev_w0_3 (m0 m2 m3 m4 m5 : Bool) {p : Prop} [Decidable p] (hp : p) :
    shellPrevSlot (m0, decide p, m2, m3, m4, m5) 2 = 1 := by
  rw [decide_eq_true hp]; revert m0 m2 m3 m4 m5; decide

private lemma shellPrev_w0_4 (m0 m1 m4 m5 : Bool) {p q : Prop} [Decidable p] [Decidable q]
    (hp : p) (hq : ¬ q) :
    shellPrevSlot (m0, m1, decide p, decide q, m4, m5) 4 = 2 := by
  rw [decide_eq_true hp, decide_eq_false hq]; revert m0 m1 m4 m5; decide

private lemma shellPrev_w1_1 (m1 m2 m3 m4 m5 : Bool) {p : Prop} [Decidable p] (hp : p) :
    shellPrevSlot (decide p, m1, m2, m3, m4, m5) 1 = 0 := by
  rw [decide_eq_true hp]; revert m1 m2 m3 m4 m5; decide

private lemma shellPrev_w1_2 (m0 m3 m4 m5 : Bool) {p q : Prop} [Decidable p] [Decidable q]
    (hp : p) (hq : ¬ q) :
    shellPrevSlot (m0, decide p, decide q, m3, m4, m5) 3 = 1 := by
  rw [decide_eq_true hp, decide_eq_false hq]; revert m0 m3 m4 m5; decide

private lemma shellPrev_w1_3 (m0 m1 m2 m4 m5 : Bool) {p : Prop} [Decidable p] (hp : p) :
    shellPrevSlot (m0, m1, m2, decide p, m4, m5) 4 = 3 := by
  rw [decide_eq_true hp]; revert m0 m1 m2 m4 m5; decide

private lemma shellPrev_w1_4 (m0 m1 m2 m3 : Bool) {p q : Prop} [Decidable p] [Decidable q]
    (hp : p) (hq : ¬ q) :
    shellPrevSlot (m0, m1, m2, m3, decide p, decide q) 0 = 4 := by
  rw [decide_eq_true hp, decide_eq_false hq]; revert m0 m1 m2 m3; decide

private lemma shellPrev_w2_1 (m0 m1 m3 m4 m5 : Bool) {p : Prop} [Decidable p] (hp : p) :
    shellPrevSlot (m0, m1, decide p, m3, m4, m5) 3 = 2 := by
  rw [decide_eq_true hp]; revert m0 m1 m3 m4 m5; decide

private lemma shellPrev_w2_2 (m0 m1 m2 m5 : Bool) {p q : Prop} [Decidable p] [Decidable q]
    (hp : p) (hq : ¬ q) :
    shellPrevSlot (m0, m1, m2, decide p, decide q, m5) 5 = 3 := by
  rw [decide_eq_true hp, decide_eq_false hq]; revert m0 m1 m2 m5; decide

private lemma shellPrev_w2_3 (m0 m1 m2 m3 m4 : Bool) {p : Prop} [Decidable p] (hp : p) :
    shellPrevSlot (m0, m1, m2, m3, m4, decide p) 0 = 5 := by
  rw [decide_eq_true hp]; revert m0 m1 m2 m3 m4; decide

private lemma shellPrev_w2_4 (m2 m3 m4 m5 : Bool) {p q : Prop} [Decidable p] [Decidable q]
    (hp : p) (hq : ¬ q) :
    shellPrevSlot (decide p, decide q, m2, m3, m4, m5) 2 = 0 := by
  rw [decide_eq_true hp, decide_eq_false hq]; revert m2 m3 m4 m5; decide

private def shellAvail (α₀ α₁ α₂ : ℕ)
    (x : {v : ∀ i : Fin 3, Fin (![α₀, α₁, α₂] i + 1) //
      (v 0).val = α₀ ∨ (v 1).val = α₁ ∨ (v 2).val = α₂}) :
    Bool × Bool × Bool × Bool × Bool × Bool :=
  (decide ((x.val 0).val < α₀ ∧ ((x.val 1).val = α₁ ∨ (x.val 2).val = α₂)),
   decide (0 < (x.val 2).val ∧ ((x.val 0).val = α₀ ∨ (x.val 1).val = α₁)),
   decide ((x.val 1).val < α₁ ∧ ((x.val 0).val = α₀ ∨ (x.val 2).val = α₂)),
   decide (0 < (x.val 0).val ∧ ((x.val 1).val = α₁ ∨ (x.val 2).val = α₂)),
   decide ((x.val 2).val < α₂ ∧ ((x.val 0).val = α₀ ∨ (x.val 1).val = α₁)),
   decide (0 < (x.val 1).val ∧ ((x.val 0).val = α₀ ∨ (x.val 2).val = α₂)))

private def shellSlotAxis : Fin 6 → Fin 3
  | 0 => 0 | 1 => 2 | 2 => 1 | 3 => 0 | 4 => 2 | 5 => 1

private def shellOppSlot : Fin 6 → Fin 6 := fun s ↦ s + 3

private def shellFlipVal : Fin 6 → ℕ → ℕ
  | 0, v => v + 1 | 1, v => v - 1 | 2, v => v + 1 | 3, v => v - 1 | 4, v => v + 1 | 5, v => v - 1

private def shellDartSlot {α₀ α₁ α₂ : ℕ} (d : (threeWallShellGraph α₀ α₁ α₂).Dart) : Fin 6 :=
  if (d.fst.val 0).val + 1 = (d.snd.val 0).val then 0
  else if (d.snd.val 2).val + 1 = (d.fst.val 2).val then 1
  else if (d.fst.val 1).val + 1 = (d.snd.val 1).val then 2
  else if (d.snd.val 0).val + 1 = (d.fst.val 0).val then 3
  else if (d.fst.val 2).val + 1 = (d.snd.val 2).val then 4 else 5

private lemma shellDartSlot_eq_cases {α₀ α₁ α₂ : ℕ}
    (d : (threeWallShellGraph α₀ α₁ α₂).Dart) :
    ((d.fst.val 0).val + 1 = (d.snd.val 0).val ∧ d.fst.val 1 = d.snd.val 1 ∧
      d.fst.val 2 = d.snd.val 2 ∧ shellDartSlot d = 0) ∨
    (d.fst.val 0 = d.snd.val 0 ∧ d.fst.val 1 = d.snd.val 1 ∧
      (d.snd.val 2).val + 1 = (d.fst.val 2).val ∧ shellDartSlot d = 1) ∨
    (d.fst.val 0 = d.snd.val 0 ∧ (d.fst.val 1).val + 1 = (d.snd.val 1).val ∧
      d.fst.val 2 = d.snd.val 2 ∧ shellDartSlot d = 2) ∨
    ((d.snd.val 0).val + 1 = (d.fst.val 0).val ∧ d.fst.val 1 = d.snd.val 1 ∧
      d.fst.val 2 = d.snd.val 2 ∧ shellDartSlot d = 3) ∨
    (d.fst.val 0 = d.snd.val 0 ∧ d.fst.val 1 = d.snd.val 1 ∧
      (d.fst.val 2).val + 1 = (d.snd.val 2).val ∧ shellDartSlot d = 4) ∨
    (d.fst.val 0 = d.snd.val 0 ∧ (d.snd.val 1).val + 1 = (d.fst.val 1).val ∧
      d.fst.val 2 = d.snd.val 2 ∧ shellDartSlot d = 5) := by
  have hadj : (gridGraph ![α₀, α₁, α₂]).Adj d.fst.val d.snd.val := d.adj
  obtain ⟨i, hi, heq⟩ := gridGraph_adj.mp hadj; rw [SimpleGraph.pathGraph_adj] at hi
  rcases fin3_cases i with rfl | rfl | rfl <;> dsimp at hi
  · have h1 := heq 1 (by decide); have h2 := heq 2 (by decide)
    rcases hi with h | h
    · exact Or.inl ⟨h, h1, h2, by simp [shellDartSlot, h]⟩
    · exact Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨h, h1, h2, by
        simp [shellDartSlot, h, congrArg Fin.val h1, congrArg Fin.val h2,
          show (d.fst.val 0).val + 1 ≠ (d.snd.val 0).val by omega]⟩
  · have h0 := heq 0 (by decide); have h2 := heq 2 (by decide)
    rcases hi with h | h
    · exact Or.inr <| Or.inr <| Or.inl ⟨h0, h, h2, by
        simp [shellDartSlot, congrArg Fin.val h0, congrArg Fin.val h2, h]⟩
    · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr ⟨h0, h, h2, by
        simp [shellDartSlot, congrArg Fin.val h0, congrArg Fin.val h2,
          show (d.fst.val 1).val + 1 ≠ (d.snd.val 1).val by omega]⟩
  · have h0 := heq 0 (by decide); have h1 := heq 1 (by decide)
    rcases hi with h | h
    · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨h0, h1, h, by
        simp [shellDartSlot, congrArg Fin.val h0, congrArg Fin.val h1, h,
          show (d.snd.val 2).val + 1 ≠ (d.fst.val 2).val by omega]⟩
    · exact Or.inr <| Or.inl ⟨h0, h1, h, by
        simp [shellDartSlot, congrArg Fin.val h0, h]⟩

private lemma shellAvail_dart {α₀ α₁ α₂ : ℕ} (d : (threeWallShellGraph α₀ α₁ α₂).Dart) :
    shellMaskAvail (shellAvail α₀ α₁ α₂ d.fst) (shellDartSlot d) = true := by
  have hp1 := d.fst.prop; have hp2 := d.snd.prop
  rcases shellDartSlot_eq_cases d with
    ⟨h, h1, h2, hs⟩ | ⟨h0, h1, h, hs⟩ | ⟨h0, h, h2, hs⟩ |
    ⟨h, h1, h2, hs⟩ | ⟨h0, h1, h, hs⟩ | ⟨h0, h, h2, hs⟩ <;>
    rw [hs] <;> simp only [shellMaskAvail, shellAvail, decide_eq_true_eq]
  · have hlt := (d.snd.val 0).isLt; dsimp at hlt
    have hv1 := congrArg Fin.val h1; have hv2 := congrArg Fin.val h2
    rcases hp1 with h' | h' | h' <;> [omega; exact ⟨by omega, Or.inl h'⟩;
      exact ⟨by omega, Or.inr h'⟩]
  · have hv0 := congrArg Fin.val h0; have hv1 := congrArg Fin.val h1
    rcases hp2 with h' | h' | h' <;> [exact ⟨by omega, Or.inl (by omega)⟩;
      exact ⟨by omega, Or.inr (by omega)⟩; omega]
  · have hlt := (d.snd.val 1).isLt; dsimp at hlt
    have hv0 := congrArg Fin.val h0; have hv2 := congrArg Fin.val h2
    rcases hp1 with h' | h' | h' <;> [exact ⟨by omega, Or.inl h'⟩; omega;
      exact ⟨by omega, Or.inr h'⟩]
  · have hv1 := congrArg Fin.val h1; have hv2 := congrArg Fin.val h2
    rcases hp2 with h' | h' | h' <;> [omega; exact ⟨by omega, Or.inl (by omega)⟩;
      exact ⟨by omega, Or.inr (by omega)⟩]
  · have hlt := (d.snd.val 2).isLt; dsimp at hlt
    have hv0 := congrArg Fin.val h0; have hv1 := congrArg Fin.val h1
    rcases hp1 with h' | h' | h' <;> [exact ⟨by omega, Or.inl h'⟩;
      exact ⟨by omega, Or.inr h'⟩; omega]
  · have hv0 := congrArg Fin.val h0; have hv2 := congrArg Fin.val h2
    rcases hp2 with h' | h' | h' <;> [exact ⟨by omega, Or.inl (by omega)⟩; omega;
      exact ⟨by omega, Or.inr (by omega)⟩]

private lemma shellDartSlot_symm {α₀ α₁ α₂ : ℕ} (d : (threeWallShellGraph α₀ α₁ α₂).Dart) :
    shellDartSlot d.symm = shellOppSlot (shellDartSlot d) := by
  rcases shellDartSlot_eq_cases d with
    ⟨h, h1, h2, hs⟩ | ⟨h0, h1, h, hs⟩ | ⟨h0, h, h2, hs⟩ |
    ⟨h, h1, h2, hs⟩ | ⟨h0, h1, h, hs⟩ | ⟨h0, h, h2, hs⟩ <;>
    rw [hs, shellDartSlot, show d.symm.fst = d.snd from rfl, show d.symm.snd = d.fst from rfl] <;>
    dsimp only [shellOppSlot]
  · simp [show (d.snd.val 0).val + 1 ≠ (d.fst.val 0).val by omega,
      congrArg Fin.val h1, congrArg Fin.val h2, h]
  · simp [congrArg Fin.val h0, congrArg Fin.val h1,
      show (d.fst.val 2).val + 1 ≠ (d.snd.val 2).val by omega, h]
  · simp [congrArg Fin.val h0, congrArg Fin.val h2,
      show (d.snd.val 1).val + 1 ≠ (d.fst.val 1).val by omega]
  · simp [h]
  · simp [congrArg Fin.val h0, h]
  · simp [congrArg Fin.val h0, congrArg Fin.val h2, h]

private lemma shellFlipVal_lt {α₀ α₁ α₂ : ℕ}
    (x : {v : ∀ i : Fin 3, Fin (![α₀, α₁, α₂] i + 1) //
      (v 0).val = α₀ ∨ (v 1).val = α₁ ∨ (v 2).val = α₂}) (s : Fin 6)
    (hs : shellMaskAvail (shellAvail α₀ α₁ α₂ x) s = true) :
    shellFlipVal s (x.val (shellSlotAxis s)).val < ![α₀, α₁, α₂] (shellSlotAxis s) + 1 := by
  rcases fin6_cases s with rfl | rfl | rfl | rfl | rfl | rfl <;>
    (dsimp only [shellMaskAvail, shellAvail] at hs; rw [decide_eq_true_eq] at hs;
      dsimp [shellSlotAxis, shellFlipVal])
  · exact Nat.succ_lt_succ hs.1
  · have := (x.val 2).isLt; dsimp at this; omega
  · exact Nat.succ_lt_succ hs.1
  · have := (x.val 0).isLt; dsimp at this; omega
  · exact Nat.succ_lt_succ hs.1
  · have := (x.val 1).isLt; dsimp at this; omega

private lemma shellFlipVal_prop {α₀ α₁ α₂ : ℕ}
    (x : {v : ∀ i : Fin 3, Fin (![α₀, α₁, α₂] i + 1) //
      (v 0).val = α₀ ∨ (v 1).val = α₁ ∨ (v 2).val = α₂}) (s : Fin 6)
    (hs : shellMaskAvail (shellAvail α₀ α₁ α₂ x) s = true) :
    let w := shellUpdate x.val (shellSlotAxis s) (shellFlipVal s (x.val (shellSlotAxis s)).val)
      (shellFlipVal_lt x s hs)
    (w 0).val = α₀ ∨ (w 1).val = α₁ ∨ (w 2).val = α₂ := by
  have hne : ∀ (a b : Fin 3) (hab : b ≠ a) (v : ℕ) (hv : v < ![α₀, α₁, α₂] a + 1),
      (shellUpdate x.val a v hv b).val = (x.val b).val := fun a b hab v hv ↦ by
    rw [shellUpdate_val, ite_eq_right_iff.mpr fun h ↦ absurd h hab]
  rcases fin6_cases s with rfl | rfl | rfl | rfl | rfl | rfl <;>
    (dsimp only [shellMaskAvail, shellAvail] at hs; rw [decide_eq_true_eq] at hs;
      dsimp only [shellSlotAxis, shellFlipVal])
  · exact Or.inr (hs.2.elim (fun h ↦ Or.inl ((hne 0 1 (by decide) _ _).trans h))
      (fun h ↦ Or.inr ((hne 0 2 (by decide) _ _).trans h)))
  · exact hs.2.elim (fun h ↦ Or.inl ((hne 2 0 (by decide) _ _).trans h))
      (fun h ↦ Or.inr (Or.inl ((hne 2 1 (by decide) _ _).trans h)))
  · exact hs.2.elim (fun h ↦ Or.inl ((hne 1 0 (by decide) _ _).trans h))
      (fun h ↦ Or.inr (Or.inr ((hne 1 2 (by decide) _ _).trans h)))
  · exact Or.inr (hs.2.elim (fun h ↦ Or.inl ((hne 0 1 (by decide) _ _).trans h))
      (fun h ↦ Or.inr ((hne 0 2 (by decide) _ _).trans h)))
  · exact hs.2.elim (fun h ↦ Or.inl ((hne 2 0 (by decide) _ _).trans h))
      (fun h ↦ Or.inr (Or.inl ((hne 2 1 (by decide) _ _).trans h)))
  · exact hs.2.elim (fun h ↦ Or.inl ((hne 1 0 (by decide) _ _).trans h))
      (fun h ↦ Or.inr (Or.inr ((hne 1 2 (by decide) _ _).trans h)))

private lemma shellFlipVal_adj {α₀ α₁ α₂ : ℕ}
    (x : {v : ∀ i : Fin 3, Fin (![α₀, α₁, α₂] i + 1) //
      (v 0).val = α₀ ∨ (v 1).val = α₁ ∨ (v 2).val = α₂}) (s : Fin 6)
    (hs : shellMaskAvail (shellAvail α₀ α₁ α₂ x) s = true) :
    (threeWallShellGraph α₀ α₁ α₂).Adj x
      ⟨shellUpdate x.val (shellSlotAxis s) (shellFlipVal s (x.val (shellSlotAxis s)).val)
        (shellFlipVal_lt x s hs), shellFlipVal_prop x s hs⟩ := by
  rw [threeWallShellGraph_adj, gridGraph_adj]
  refine ⟨shellSlotAxis s, ?_, fun j hj ↦ Fin.ext ?_⟩
  · rw [SimpleGraph.pathGraph_adj]; simp only [shellUpdate_val, ↓reduceIte]
    rcases fin6_cases s with rfl | rfl | rfl | rfl | rfl | rfl <;>
      (dsimp only [shellMaskAvail, shellAvail] at hs; rw [decide_eq_true_eq] at hs;
        dsimp [shellSlotAxis, shellFlipVal])
    · left; rfl
    · right; omega
    · left; rfl
    · right; omega
    · left; rfl
    · right; omega
  · rw [shellUpdate_val, ite_eq_right_iff.mpr fun h ↦ absurd h hj]

private def mkShellDart (α₀ α₁ α₂ : ℕ)
    (x : {v : ∀ i : Fin 3, Fin (![α₀, α₁, α₂] i + 1) //
      (v 0).val = α₀ ∨ (v 1).val = α₁ ∨ (v 2).val = α₂}) (s : Fin 6)
    (hs : shellMaskAvail (shellAvail α₀ α₁ α₂ x) s = true) :
    (threeWallShellGraph α₀ α₁ α₂).Dart :=
  ⟨(x, ⟨shellUpdate x.val (shellSlotAxis s) (shellFlipVal s (x.val (shellSlotAxis s)).val)
    (shellFlipVal_lt x s hs), shellFlipVal_prop x s hs⟩), shellFlipVal_adj x s hs⟩

private lemma mkShellDart_snd_val (α₀ α₁ α₂ : ℕ)
    (x : {v : ∀ i : Fin 3, Fin (![α₀, α₁, α₂] i + 1) //
      (v 0).val = α₀ ∨ (v 1).val = α₁ ∨ (v 2).val = α₂}) (s : Fin 6)
    (hs : shellMaskAvail (shellAvail α₀ α₁ α₂ x) s = true) (j : Fin 3) :
    ((mkShellDart α₀ α₁ α₂ x s hs).snd.val j).val =
      if j = shellSlotAxis s then shellFlipVal s (x.val (shellSlotAxis s)).val else (x.val j).val :=
  shellUpdate_val x.val (shellSlotAxis s) j _ (shellFlipVal_lt x s hs)

private lemma shellDartSlot_mk (α₀ α₁ α₂ : ℕ)
    (x : {v : ∀ i : Fin 3, Fin (![α₀, α₁, α₂] i + 1) //
      (v 0).val = α₀ ∨ (v 1).val = α₁ ∨ (v 2).val = α₂}) (s : Fin 6)
    (hs : shellMaskAvail (shellAvail α₀ α₁ α₂ x) s = true) :
    shellDartSlot (mkShellDart α₀ α₁ α₂ x s hs) = s := by
  have h0 : ((mkShellDart α₀ α₁ α₂ x s hs).fst.val 0).val = (x.val 0).val := rfl
  have h1 : ((mkShellDart α₀ α₁ α₂ x s hs).fst.val 1).val = (x.val 1).val := rfl
  have h2 : ((mkShellDart α₀ α₁ α₂ x s hs).fst.val 2).val = (x.val 2).val := rfl
  rw [shellDartSlot, h0, h1, h2, mkShellDart_snd_val, mkShellDart_snd_val, mkShellDart_snd_val]
  rcases fin6_cases s with rfl | rfl | rfl | rfl | rfl | rfl <;>
    (dsimp only [shellMaskAvail, shellAvail] at hs; rw [decide_eq_true_eq] at hs)
  · simp [shellSlotAxis, shellFlipVal]
  · simp only [Fin.isValue, shellSlotAxis, shellFlipVal,
      show (0 : Fin 3) ≠ 2 by decide, show (1 : Fin 3) ≠ 2 by decide, ↓reduceIte]
    split_ifs <;> omega
  · simp [shellSlotAxis, shellFlipVal]
  · simp only [Fin.isValue, shellSlotAxis, shellFlipVal,
      show (1 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 0 by decide, ↓reduceIte]
    split_ifs <;> omega
  · simp only [Fin.isValue, shellSlotAxis, shellFlipVal,
      show (0 : Fin 3) ≠ 2 by decide, show (1 : Fin 3) ≠ 2 by decide, ↓reduceIte]
    split_ifs <;> omega
  · simp only [Fin.isValue, shellSlotAxis, shellFlipVal,
      show (0 : Fin 3) ≠ 1 by decide, show (2 : Fin 3) ≠ 1 by decide, ↓reduceIte]
    split_ifs <;> omega

private lemma shell_mk_eta {α₀ α₁ α₂ : ℕ} (d : (threeWallShellGraph α₀ α₁ α₂).Dart) :
    mkShellDart α₀ α₁ α₂ d.fst (shellDartSlot d) (shellAvail_dart d) = d := by
  refine Dart.ext _ _ (Prod.ext rfl (Subtype.ext (fin3_eq ?_ ?_ ?_))) <;>
    dsimp only [mkShellDart] <;> rw [shellUpdate_val] <;>
    rcases shellDartSlot_eq_cases d with
      ⟨h0, h1, h2, hs⟩ | ⟨h0, h1, h2, hs⟩ | ⟨h0, h1, h2, hs⟩ |
      ⟨h0, h1, h2, hs⟩ | ⟨h0, h1, h2, hs⟩ | ⟨h0, h1, h2, hs⟩ <;>
    rw [hs] <;> dsimp [shellSlotAxis, shellFlipVal]
  all_goals first
    | exact h0 | exact h1 | exact h2
    | exact congrArg Fin.val h0 | exact congrArg Fin.val h1 | exact congrArg Fin.val h2 | omega

private def shellSlotSpec (α₀ α₁ α₂ : ℕ) :
    ShellSlotSpec (threeWallShellGraph α₀ α₁ α₂) 6 where
  avail x := shellMaskAvail (shellAvail α₀ α₁ α₂ x)
  nextSlot x := shellNextSlot (shellAvail α₀ α₁ α₂ x)
  prevSlot x := shellPrevSlot (shellAvail α₀ α₁ α₂ x)
  oppSlot := shellOppSlot
  mkDart := mkShellDart α₀ α₁ α₂
  mkDart_fst _ _ _ := rfl
  dartSlot := shellDartSlot
  laws x := shellSlot_laws (shellAvail α₀ α₁ α₂ x)
  reach x s₁ s₂ h₁ h₂ := by
    rcases shellSlot_reach (shellAvail α₀ α₁ α₂ x) s₁ s₂ h₁ h₂ with
      h | h | h | h | h | h
    · exact ⟨0, h.symm⟩
    · exact ⟨1, h.symm⟩
    · exact ⟨2, h.symm⟩
    · exact ⟨3, h.symm⟩
    · exact ⟨4, h.symm⟩
    · exact ⟨5, h.symm⟩
  avail_dart := shellAvail_dart
  dartSlot_symm := shellDartSlot_symm
  dartSlot_mk := shellDartSlot_mk α₀ α₁ α₂
  mk_eta := shell_mk_eta

/-- The uniform $6$-slot planar counterclockwise graph rotation system on
`Combinatorics.Grid.threeWallShellGraph α₀ α₁ α₂` using cyclic order
`(+e₀, -e₂, +e₁, -e₀, +e₂, -e₁)`. -/
def threeWallShellRotation (α₀ α₁ α₂ : ℕ) :
    Equiv.Perm (threeWallShellGraph α₀ α₁ α₂).Dart :=
  (shellSlotSpec α₀ α₁ α₂).rot

/-- `Combinatorics.Grid.threeWallShellRotation` preserves dart tails. -/
@[simp]
theorem threeWallShellRotation_fst (α₀ α₁ α₂ : ℕ)
    (d : (threeWallShellGraph α₀ α₁ α₂).Dart) :
    (threeWallShellRotation α₀ α₁ α₂ d).fst = d.fst := by
  rfl

/-- `Combinatorics.Grid.threeWallShellRotation α₀ α₁ α₂` is a valid graph rotation system on
`Combinatorics.Grid.threeWallShellGraph α₀ α₁ α₂`. -/
theorem isGraphRotation_threeWallShellRotation (α₀ α₁ α₂ : ℕ) :
    SimpleGraph.IsGraphRotation (threeWallShellGraph α₀ α₁ α₂)
      (threeWallShellRotation α₀ α₁ α₂) :=
  (shellSlotSpec α₀ α₁ α₂).isGraphRotation

end ShellRotation

/-! ### 4. Boundary Wall Faces, Outer Face, and Planarity -/

section ShellFaces

private def shellV0 (α₀ α₁ α₂ x₁ x₂ : ℕ) (h₁ : x₁ < α₁ + 1) (h₂ : x₂ < α₂ + 1) :
    {v : ∀ i : Fin 3, Fin (![α₀, α₁, α₂] i + 1) //
      (v 0).val = α₀ ∨ (v 1).val = α₁ ∨ (v 2).val = α₂} :=
  ⟨shellCorner α₀ α₁ α₂ α₀ x₁ x₂ (Nat.lt_succ_self α₀) h₁ h₂, Or.inl rfl⟩

private def shellV1 (α₀ α₁ α₂ x₀ x₂ : ℕ) (h₀ : x₀ < α₀ + 1) (h₂ : x₂ < α₂ + 1) :
    {v : ∀ i : Fin 3, Fin (![α₀, α₁, α₂] i + 1) //
      (v 0).val = α₀ ∨ (v 1).val = α₁ ∨ (v 2).val = α₂} :=
  ⟨shellCorner α₀ α₁ α₂ x₀ α₁ x₂ h₀ (Nat.lt_succ_self α₁) h₂, Or.inr (Or.inl rfl)⟩

private def shellV2 (α₀ α₁ α₂ x₀ x₁ : ℕ) (h₀ : x₀ < α₀ + 1) (h₁ : x₁ < α₁ + 1) :
    {v : ∀ i : Fin 3, Fin (![α₀, α₁, α₂] i + 1) //
      (v 0).val = α₀ ∨ (v 1).val = α₁ ∨ (v 2).val = α₂} :=
  ⟨shellCorner α₀ α₁ α₂ x₀ x₁ α₂ h₀ h₁ (Nat.lt_succ_self α₂), Or.inr (Or.inr rfl)⟩

/-- Anchor dart for the $x_0 = \alpha_0$ wall $4$-face `(q, r) ∈ Fin α₁ × Fin α₂`, directed from
`(α₀, q, r)` to `(α₀, q + 1, r)`. -/
def threeWallShellWall0Dart (α₀ α₁ α₂ : ℕ) (q : Fin α₁) (r : Fin α₂) :
    (threeWallShellGraph α₀ α₁ α₂).Dart :=
  mkShellDart α₀ α₁ α₂ (shellV0 α₀ α₁ α₂ q.val r.val (by omega) (by omega)) 2
    (by simp [shellMaskAvail, shellAvail, shellV0, shellCorner, q.isLt])

/-- Anchor dart for the $x_1 = \alpha_1$ wall $4$-face `(p, r) ∈ Fin α₀ × Fin α₂`, directed from
`(p, α₁, r)` to `(p, α₁, r + 1)`. -/
def threeWallShellWall1Dart (α₀ α₁ α₂ : ℕ) (p : Fin α₀) (r : Fin α₂) :
    (threeWallShellGraph α₀ α₁ α₂).Dart :=
  mkShellDart α₀ α₁ α₂ (shellV1 α₀ α₁ α₂ p.val r.val (by omega) (by omega)) 4
    (by simp [shellMaskAvail, shellAvail, shellV1, shellCorner, r.isLt])

/-- Anchor dart for the $x_2 = \alpha_2$ wall $4$-face `(p, q) ∈ Fin α₀ × Fin α₁`, directed from
`(p, q, α₂)` to `(p + 1, q, α₂)`. -/
def threeWallShellWall2Dart (α₀ α₁ α₂ : ℕ) (p : Fin α₀) (q : Fin α₁) :
    (threeWallShellGraph α₀ α₁ α₂).Dart :=
  mkShellDart α₀ α₁ α₂ (shellV2 α₀ α₁ α₂ p.val q.val (by omega) (by omega)) 0
    (by simp [shellMaskAvail, shellAvail, shellV2, shellCorner, p.isLt])

/-- Anchor dart for the unique outer boundary face of `threeWallShellRotation α₀ α₁ α₂`,
directed from `(0, 0, α₂)` to `(0, 1, α₂)`. -/
def threeWallShellOuterDart (α₀ α₁ α₂ : ℕ) (h₁ : 1 ≤ α₁) :
    (threeWallShellGraph α₀ α₁ α₂).Dart :=
  mkShellDart α₀ α₁ α₂ (shellV2 α₀ α₁ α₂ 0 0 (Nat.zero_lt_succ α₀) (Nat.zero_lt_succ α₁)) 2
    (by simpa [shellMaskAvail, shellAvail, shellV2, shellCorner] using Nat.succ_le_iff.mp h₁)

/-- Tail coordinate `0` of `Combinatorics.Grid.threeWallShellWall0Dart`. -/
@[simp] theorem threeWallShellWall0Dart_fst_val_zero (α₀ α₁ α₂ : ℕ) (q : Fin α₁) (r : Fin α₂) :
    ((threeWallShellWall0Dart α₀ α₁ α₂ q r).fst.val 0).val = α₀ := by rfl

/-- Tail coordinate `1` of `Combinatorics.Grid.threeWallShellWall0Dart`. -/
@[simp] theorem threeWallShellWall0Dart_fst_val_one (α₀ α₁ α₂ : ℕ) (q : Fin α₁) (r : Fin α₂) :
    ((threeWallShellWall0Dart α₀ α₁ α₂ q r).fst.val 1).val = q.val := by rfl

/-- Tail coordinate `2` of `Combinatorics.Grid.threeWallShellWall0Dart`. -/
@[simp] theorem threeWallShellWall0Dart_fst_val_two (α₀ α₁ α₂ : ℕ) (q : Fin α₁) (r : Fin α₂) :
    ((threeWallShellWall0Dart α₀ α₁ α₂ q r).fst.val 2).val = r.val := by rfl

/-- Tail coordinate `0` of `Combinatorics.Grid.threeWallShellWall1Dart`. -/
@[simp] theorem threeWallShellWall1Dart_fst_val_zero (α₀ α₁ α₂ : ℕ) (p : Fin α₀) (r : Fin α₂) :
    ((threeWallShellWall1Dart α₀ α₁ α₂ p r).fst.val 0).val = p.val := by rfl

/-- Tail coordinate `1` of `Combinatorics.Grid.threeWallShellWall1Dart`. -/
@[simp] theorem threeWallShellWall1Dart_fst_val_one (α₀ α₁ α₂ : ℕ) (p : Fin α₀) (r : Fin α₂) :
    ((threeWallShellWall1Dart α₀ α₁ α₂ p r).fst.val 1).val = α₁ := by rfl

/-- Tail coordinate `2` of `Combinatorics.Grid.threeWallShellWall1Dart`. -/
@[simp] theorem threeWallShellWall1Dart_fst_val_two (α₀ α₁ α₂ : ℕ) (p : Fin α₀) (r : Fin α₂) :
    ((threeWallShellWall1Dart α₀ α₁ α₂ p r).fst.val 2).val = r.val := by rfl

/-- Tail coordinate `0` of `Combinatorics.Grid.threeWallShellWall2Dart`. -/
@[simp] theorem threeWallShellWall2Dart_fst_val_zero (α₀ α₁ α₂ : ℕ) (p : Fin α₀) (q : Fin α₁) :
    ((threeWallShellWall2Dart α₀ α₁ α₂ p q).fst.val 0).val = p.val := by rfl

/-- Tail coordinate `1` of `Combinatorics.Grid.threeWallShellWall2Dart`. -/
@[simp] theorem threeWallShellWall2Dart_fst_val_one (α₀ α₁ α₂ : ℕ) (p : Fin α₀) (q : Fin α₁) :
    ((threeWallShellWall2Dart α₀ α₁ α₂ p q).fst.val 1).val = q.val := by rfl

/-- Tail coordinate `2` of `Combinatorics.Grid.threeWallShellWall2Dart`. -/
@[simp] theorem threeWallShellWall2Dart_fst_val_two (α₀ α₁ α₂ : ℕ) (p : Fin α₀) (q : Fin α₁) :
    ((threeWallShellWall2Dart α₀ α₁ α₂ p q).fst.val 2).val = α₂ := by rfl

/-- Tail coordinate `0` of `Combinatorics.Grid.threeWallShellOuterDart`. -/
@[simp] theorem threeWallShellOuterDart_fst_val_zero (α₀ α₁ α₂ : ℕ) (h₁ : 1 ≤ α₁) :
    ((threeWallShellOuterDart α₀ α₁ α₂ h₁).fst.val 0).val = 0 := by rfl

/-- Tail coordinate `1` of `Combinatorics.Grid.threeWallShellOuterDart`. -/
@[simp] theorem threeWallShellOuterDart_fst_val_one (α₀ α₁ α₂ : ℕ) (h₁ : 1 ≤ α₁) :
    ((threeWallShellOuterDart α₀ α₁ α₂ h₁).fst.val 1).val = 0 := by rfl

/-- Tail coordinate `2` of `Combinatorics.Grid.threeWallShellOuterDart`. -/
@[simp] theorem threeWallShellOuterDart_fst_val_two (α₀ α₁ α₂ : ℕ) (h₁ : 1 ≤ α₁) :
    ((threeWallShellOuterDart α₀ α₁ α₂ h₁).fst.val 2).val = α₂ := by rfl

private lemma shellAvail_v0 (α₀ α₁ α₂ x₁ x₂ : ℕ) (h₁ : x₁ < α₁ + 1) (h₂ : x₂ < α₂ + 1) :
    shellAvail α₀ α₁ α₂ (shellV0 α₀ α₁ α₂ x₁ x₂ h₁ h₂) =
      (decide (α₀ < α₀ ∧ (x₁ = α₁ ∨ x₂ = α₂)), decide (0 < x₂ ∧ (α₀ = α₀ ∨ x₁ = α₁)),
       decide (x₁ < α₁ ∧ (α₀ = α₀ ∨ x₂ = α₂)), decide (0 < α₀ ∧ (x₁ = α₁ ∨ x₂ = α₂)),
       decide (x₂ < α₂ ∧ (α₀ = α₀ ∨ x₁ = α₁)), decide (0 < x₁ ∧ (α₀ = α₀ ∨ x₂ = α₂))) := rfl

private lemma shellAvail_v1 (α₀ α₁ α₂ x₀ x₂ : ℕ) (h₀ : x₀ < α₀ + 1) (h₂ : x₂ < α₂ + 1) :
    shellAvail α₀ α₁ α₂ (shellV1 α₀ α₁ α₂ x₀ x₂ h₀ h₂) =
      (decide (x₀ < α₀ ∧ (α₁ = α₁ ∨ x₂ = α₂)), decide (0 < x₂ ∧ (x₀ = α₀ ∨ α₁ = α₁)),
       decide (α₁ < α₁ ∧ (x₀ = α₀ ∨ x₂ = α₂)), decide (0 < x₀ ∧ (α₁ = α₁ ∨ x₂ = α₂)),
       decide (x₂ < α₂ ∧ (x₀ = α₀ ∨ α₁ = α₁)), decide (0 < α₁ ∧ (x₀ = α₀ ∨ x₂ = α₂))) := rfl

private lemma shellAvail_v2 (α₀ α₁ α₂ x₀ x₁ : ℕ) (h₀ : x₀ < α₀ + 1) (h₁ : x₁ < α₁ + 1) :
    shellAvail α₀ α₁ α₂ (shellV2 α₀ α₁ α₂ x₀ x₁ h₀ h₁) =
      (decide (x₀ < α₀ ∧ (x₁ = α₁ ∨ α₂ = α₂)), decide (0 < α₂ ∧ (x₀ = α₀ ∨ x₁ = α₁)),
       decide (x₁ < α₁ ∧ (x₀ = α₀ ∨ α₂ = α₂)), decide (0 < x₀ ∧ (x₁ = α₁ ∨ α₂ = α₂)),
       decide (α₂ < α₂ ∧ (x₀ = α₀ ∨ x₁ = α₁)), decide (0 < x₁ ∧ (x₀ = α₀ ∨ α₂ = α₂))) := rfl

private lemma shellWall0_cycle (α₀ α₁ α₂ : ℕ) (q : Fin α₁) (r : Fin α₂) :
    let d₀ := threeWallShellWall0Dart α₀ α₁ α₂ q r
    let d₁ := mkShellDart α₀ α₁ α₂ (shellV0 α₀ α₁ α₂ (q.val + 1) r.val (by omega) (by omega)) 4
      (by simp [shellMaskAvail, shellAvail, shellV0, shellCorner, r.isLt])
    let d₂ := mkShellDart α₀ α₁ α₂
      (shellV0 α₀ α₁ α₂ (q.val + 1) (r.val + 1) (by omega) (by omega)) 5
      (by simp [shellMaskAvail, shellAvail, shellV0, shellCorner])
    let d₃ := mkShellDart α₀ α₁ α₂ (shellV0 α₀ α₁ α₂ q.val (r.val + 1) (by omega) (by omega)) 1
      (by simp [shellMaskAvail, shellAvail, shellV0, shellCorner])
    let φ := rotationFacePerm (threeWallShellGraph α₀ α₁ α₂)
      (threeWallShellRotation α₀ α₁ α₂)
    φ d₀ = d₁ ∧ (φ ^ 2) d₀ = d₂ ∧ (φ ^ 3) d₀ = d₃ ∧ (φ ^ 4) d₀ = d₀ ∧ φ d₀ ≠ d₀ ∧
      (φ ^ 2) d₀ ≠ d₀ := by
  intro d₀ d₁ d₂ d₃ φ; have hq := q.isLt; have hr := r.isLt
  refine (shellSlotSpec α₀ α₁ α₂).fourFace_of_cycle
    (by simp [shellSlotSpec, shellMaskAvail, shellAvail, shellV0, shellCorner, q.isLt])
    (by simp [shellSlotSpec, shellMaskAvail, shellAvail, shellV0, shellCorner, r.isLt])
    (by simp [shellSlotSpec, shellMaskAvail, shellAvail, shellV0, shellCorner])
    (by simp [shellSlotSpec, shellMaskAvail, shellAvail, shellV0, shellCorner])
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  iterate 4 (refine Subtype.ext (fin3_eq ?_ ?_ ?_) <;>
    simp [shellSlotSpec, mkShellDart_snd_val, shellSlotAxis, shellFlipVal, shellV0, shellCorner])
  · dsimp only [shellSlotSpec, shellOppSlot]; rw [shellAvail_v0]
    exact shellPrev_w0_1 _ _ _ _ _ ⟨r.isLt, Or.inl rfl⟩
  · dsimp only [shellSlotSpec, shellOppSlot]; rw [shellAvail_v0]
    exact shellPrev_w0_2 _ _ _ _ (by omega) ⟨by omega, Or.inl rfl⟩
  · dsimp only [shellSlotSpec, shellOppSlot]; rw [shellAvail_v0]
    exact shellPrev_w0_3 _ _ _ _ _ ⟨by omega, Or.inl rfl⟩
  · dsimp only [shellSlotSpec, shellOppSlot]; rw [shellAvail_v0]
    exact shellPrev_w0_4 _ _ _ _ ⟨q.isLt, Or.inl rfl⟩ (by omega)
  · intro h; have := congrArg (fun z ↦ (z.val 1).val) h; simp [shellV0, shellCorner] at this
  · intro h; have := congrArg (fun z ↦ (z.val 1).val) h; simp [shellV0, shellCorner] at this

private lemma shellWall1_cycle (α₀ α₁ α₂ : ℕ) (p : Fin α₀) (r : Fin α₂) :
    let d₀ := threeWallShellWall1Dart α₀ α₁ α₂ p r
    let d₁ := mkShellDart α₀ α₁ α₂ (shellV1 α₀ α₁ α₂ p.val (r.val + 1) (by omega) (by omega)) 0
      (by simp [shellMaskAvail, shellAvail, shellV1, shellCorner, p.isLt])
    let d₂ := mkShellDart α₀ α₁ α₂
      (shellV1 α₀ α₁ α₂ (p.val + 1) (r.val + 1) (by omega) (by omega)) 1
      (by simp [shellMaskAvail, shellAvail, shellV1, shellCorner])
    let d₃ := mkShellDart α₀ α₁ α₂ (shellV1 α₀ α₁ α₂ (p.val + 1) r.val (by omega) (by omega)) 3
      (by simp [shellMaskAvail, shellAvail, shellV1, shellCorner])
    let φ := rotationFacePerm (threeWallShellGraph α₀ α₁ α₂)
      (threeWallShellRotation α₀ α₁ α₂)
    φ d₀ = d₁ ∧ (φ ^ 2) d₀ = d₂ ∧ (φ ^ 3) d₀ = d₃ ∧ (φ ^ 4) d₀ = d₀ ∧ φ d₀ ≠ d₀ ∧
      (φ ^ 2) d₀ ≠ d₀ := by
  intro d₀ d₁ d₂ d₃ φ; have hp := p.isLt; have hr := r.isLt
  refine (shellSlotSpec α₀ α₁ α₂).fourFace_of_cycle
    (by simp [shellSlotSpec, shellMaskAvail, shellAvail, shellV1, shellCorner, r.isLt])
    (by simp [shellSlotSpec, shellMaskAvail, shellAvail, shellV1, shellCorner, p.isLt])
    (by simp [shellSlotSpec, shellMaskAvail, shellAvail, shellV1, shellCorner])
    (by simp [shellSlotSpec, shellMaskAvail, shellAvail, shellV1, shellCorner])
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  iterate 4 (refine Subtype.ext (fin3_eq ?_ ?_ ?_) <;>
    simp [shellSlotSpec, mkShellDart_snd_val, shellSlotAxis, shellFlipVal, shellV1, shellCorner])
  · dsimp only [shellSlotSpec, shellOppSlot]; rw [shellAvail_v1]
    exact shellPrev_w1_1 _ _ _ _ _ ⟨p.isLt, Or.inl rfl⟩
  · dsimp only [shellSlotSpec, shellOppSlot]; rw [shellAvail_v1]
    exact shellPrev_w1_2 _ _ _ _ ⟨by omega, Or.inr rfl⟩ (by omega)
  · dsimp only [shellSlotSpec, shellOppSlot]; rw [shellAvail_v1]
    exact shellPrev_w1_3 _ _ _ _ _ ⟨by omega, Or.inl rfl⟩
  · dsimp only [shellSlotSpec, shellOppSlot]; rw [shellAvail_v1]
    exact shellPrev_w1_4 _ _ _ _ ⟨r.isLt, Or.inr rfl⟩ (by omega)
  · intro h; have := congrArg (fun z ↦ (z.val 2).val) h; simp [shellV1, shellCorner] at this
  · intro h; have := congrArg (fun z ↦ (z.val 2).val) h; simp [shellV1, shellCorner] at this

private lemma shellWall2_cycle (α₀ α₁ α₂ : ℕ) (p : Fin α₀) (q : Fin α₁) :
    let d₀ := threeWallShellWall2Dart α₀ α₁ α₂ p q
    let d₁ := mkShellDart α₀ α₁ α₂ (shellV2 α₀ α₁ α₂ (p.val + 1) q.val (by omega) (by omega)) 2
      (by simp [shellMaskAvail, shellAvail, shellV2, shellCorner, q.isLt])
    let d₂ := mkShellDart α₀ α₁ α₂
      (shellV2 α₀ α₁ α₂ (p.val + 1) (q.val + 1) (by omega) (by omega)) 3
      (by simp [shellMaskAvail, shellAvail, shellV2, shellCorner])
    let d₃ := mkShellDart α₀ α₁ α₂ (shellV2 α₀ α₁ α₂ p.val (q.val + 1) (by omega) (by omega)) 5
      (by simp [shellMaskAvail, shellAvail, shellV2, shellCorner])
    let φ := rotationFacePerm (threeWallShellGraph α₀ α₁ α₂)
      (threeWallShellRotation α₀ α₁ α₂)
    φ d₀ = d₁ ∧ (φ ^ 2) d₀ = d₂ ∧ (φ ^ 3) d₀ = d₃ ∧ (φ ^ 4) d₀ = d₀ ∧ φ d₀ ≠ d₀ ∧
      (φ ^ 2) d₀ ≠ d₀ := by
  intro d₀ d₁ d₂ d₃ φ; have hp := p.isLt; have hq := q.isLt
  refine (shellSlotSpec α₀ α₁ α₂).fourFace_of_cycle
    (by simp [shellSlotSpec, shellMaskAvail, shellAvail, shellV2, shellCorner, p.isLt])
    (by simp [shellSlotSpec, shellMaskAvail, shellAvail, shellV2, shellCorner, q.isLt])
    (by simp [shellSlotSpec, shellMaskAvail, shellAvail, shellV2, shellCorner])
    (by simp [shellSlotSpec, shellMaskAvail, shellAvail, shellV2, shellCorner])
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  iterate 4 (refine Subtype.ext (fin3_eq ?_ ?_ ?_) <;>
    simp [shellSlotSpec, mkShellDart_snd_val, shellSlotAxis, shellFlipVal, shellV2, shellCorner])
  · dsimp only [shellSlotSpec, shellOppSlot]; rw [shellAvail_v2]
    exact shellPrev_w2_1 _ _ _ _ _ ⟨q.isLt, Or.inr rfl⟩
  · dsimp only [shellSlotSpec, shellOppSlot]; rw [shellAvail_v2]
    exact shellPrev_w2_2 _ _ _ _ ⟨by omega, Or.inr rfl⟩ (by omega)
  · dsimp only [shellSlotSpec, shellOppSlot]; rw [shellAvail_v2]
    exact shellPrev_w2_3 _ _ _ _ _ ⟨by omega, Or.inr rfl⟩
  · dsimp only [shellSlotSpec, shellOppSlot]; rw [shellAvail_v2]
    exact shellPrev_w2_4 _ _ _ _ ⟨p.isLt, Or.inr rfl⟩ (by omega)
  · intro h; have := congrArg (fun z ↦ (z.val 0).val) h; simp [shellV2, shellCorner] at this
  · intro h; have := congrArg (fun z ↦ (z.val 0).val) h; simp [shellV2, shellCorner] at this

/-- The facial walk around `Combinatorics.Grid.threeWallShellWall0Dart` closes in four steps. -/
theorem rotationFacePerm_four_threeWallShellWall0Dart (α₀ α₁ α₂ : ℕ) (q : Fin α₁) (r : Fin α₂) :
    (SimpleGraph.rotationFacePerm (threeWallShellGraph α₀ α₁ α₂)
      (threeWallShellRotation α₀ α₁ α₂) ^ 4) (threeWallShellWall0Dart α₀ α₁ α₂ q r) =
      threeWallShellWall0Dart α₀ α₁ α₂ q r :=
  (shellWall0_cycle α₀ α₁ α₂ q r).2.2.2.1

/-- The facial walk around `Combinatorics.Grid.threeWallShellWall1Dart` closes in four steps. -/
theorem rotationFacePerm_four_threeWallShellWall1Dart (α₀ α₁ α₂ : ℕ) (p : Fin α₀) (r : Fin α₂) :
    (SimpleGraph.rotationFacePerm (threeWallShellGraph α₀ α₁ α₂)
      (threeWallShellRotation α₀ α₁ α₂) ^ 4) (threeWallShellWall1Dart α₀ α₁ α₂ p r) =
      threeWallShellWall1Dart α₀ α₁ α₂ p r :=
  (shellWall1_cycle α₀ α₁ α₂ p r).2.2.2.1

/-- The facial walk around `Combinatorics.Grid.threeWallShellWall2Dart` closes in four steps. -/
theorem rotationFacePerm_four_threeWallShellWall2Dart (α₀ α₁ α₂ : ℕ) (p : Fin α₀) (q : Fin α₁) :
    (SimpleGraph.rotationFacePerm (threeWallShellGraph α₀ α₁ α₂)
      (threeWallShellRotation α₀ α₁ α₂) ^ 4) (threeWallShellWall2Dart α₀ α₁ α₂ p q) =
      threeWallShellWall2Dart α₀ α₁ α₂ p q :=
  (shellWall2_cycle α₀ α₁ α₂ p q).2.2.2.1

/-- Exact vertex trajectory around the $x_0 = \alpha_0$ wall $4$-face `(q, r)`. -/
theorem rotationFacePerm_pow_threeWallShellWall0Dart_fst (α₀ α₁ α₂ : ℕ) (q : Fin α₁) (r : Fin α₂)
    (k : Fin 4) :
    let v := ((SimpleGraph.rotationFacePerm (threeWallShellGraph α₀ α₁ α₂)
      (threeWallShellRotation α₀ α₁ α₂) ^ k.val) (threeWallShellWall0Dart α₀ α₁ α₂ q r)).fst.val
    (v 0).val = α₀ ∧ (v 1).val = (if k = 0 ∨ k = 3 then q.val else q.val + 1) ∧
      (v 2).val = (if k = 0 ∨ k = 1 then r.val else r.val + 1) := by
  obtain ⟨h1, h2, h3, -, -, -⟩ := shellWall0_cycle α₀ α₁ α₂ q r
  fin_cases k <;> dsimp only
  · simp
  · rw [pow_one, h1]; simp [mkShellDart, shellV0, shellCorner]
  · rw [h2]; simp [mkShellDart, shellV0, shellCorner]
  · rw [h3]; simp [mkShellDart, shellV0, shellCorner]

/-- Exact vertex trajectory around the $x_1 = \alpha_1$ wall $4$-face `(p, r)`. -/
theorem rotationFacePerm_pow_threeWallShellWall1Dart_fst (α₀ α₁ α₂ : ℕ) (p : Fin α₀) (r : Fin α₂)
    (k : Fin 4) :
    let v := ((SimpleGraph.rotationFacePerm (threeWallShellGraph α₀ α₁ α₂)
      (threeWallShellRotation α₀ α₁ α₂) ^ k.val) (threeWallShellWall1Dart α₀ α₁ α₂ p r)).fst.val
    (v 0).val = (if k = 0 ∨ k = 1 then p.val else p.val + 1) ∧ (v 1).val = α₁ ∧
      (v 2).val = (if k = 0 ∨ k = 3 then r.val else r.val + 1) := by
  obtain ⟨h1, h2, h3, -, -, -⟩ := shellWall1_cycle α₀ α₁ α₂ p r
  fin_cases k <;> dsimp only
  · simp
  · rw [pow_one, h1]; simp [mkShellDart, shellV1, shellCorner]
  · rw [h2]; simp [mkShellDart, shellV1, shellCorner]
  · rw [h3]; simp [mkShellDart, shellV1, shellCorner]

/-- Exact vertex trajectory around the $x_2 = \alpha_2$ wall $4$-face `(p, q)`. -/
theorem rotationFacePerm_pow_threeWallShellWall2Dart_fst (α₀ α₁ α₂ : ℕ) (p : Fin α₀) (q : Fin α₁)
    (k : Fin 4) :
    let v := ((SimpleGraph.rotationFacePerm (threeWallShellGraph α₀ α₁ α₂)
      (threeWallShellRotation α₀ α₁ α₂) ^ k.val) (threeWallShellWall2Dart α₀ α₁ α₂ p q)).fst.val
    (v 0).val = (if k = 0 ∨ k = 3 then p.val else p.val + 1) ∧
      (v 1).val = (if k = 0 ∨ k = 1 then q.val else q.val + 1) ∧ (v 2).val = α₂ := by
  obtain ⟨h1, h2, h3, -, -, -⟩ := shellWall2_cycle α₀ α₁ α₂ p q
  fin_cases k <;> dsimp only
  · simp
  · rw [pow_one, h1]; simp [mkShellDart, shellV2, shellCorner]
  · rw [h2]; simp [mkShellDart, shellV2, shellCorner]
  · rw [h3]; simp [mkShellDart, shellV2, shellCorner]

/-- Every $x_0 = \alpha_0$ wall face has degree `4`. -/
theorem rotationFaceDegree_threeWallShellWall0Dart (α₀ α₁ α₂ : ℕ) (q : Fin α₁) (r : Fin α₂) :
    SimpleGraph.rotationFaceDegree (threeWallShellGraph α₀ α₁ α₂)
      (threeWallShellRotation α₀ α₁ α₂)
      (SimpleGraph.rotationFaceOf (threeWallShellGraph α₀ α₁ α₂)
        (threeWallShellRotation α₀ α₁ α₂) (threeWallShellWall0Dart α₀ α₁ α₂ q r)) = 4 :=
  (shellSlotSpec α₀ α₁ α₂).faceDegree_eq_four _ (shellWall0_cycle α₀ α₁ α₂ q r).2.2.2

/-- Every $x_1 = \alpha_1$ wall face has degree `4`. -/
theorem rotationFaceDegree_threeWallShellWall1Dart (α₀ α₁ α₂ : ℕ) (p : Fin α₀) (r : Fin α₂) :
    SimpleGraph.rotationFaceDegree (threeWallShellGraph α₀ α₁ α₂)
      (threeWallShellRotation α₀ α₁ α₂)
      (SimpleGraph.rotationFaceOf (threeWallShellGraph α₀ α₁ α₂)
        (threeWallShellRotation α₀ α₁ α₂) (threeWallShellWall1Dart α₀ α₁ α₂ p r)) = 4 :=
  (shellSlotSpec α₀ α₁ α₂).faceDegree_eq_four _ (shellWall1_cycle α₀ α₁ α₂ p r).2.2.2

/-- Every $x_2 = \alpha_2$ wall face has degree `4`. -/
theorem rotationFaceDegree_threeWallShellWall2Dart (α₀ α₁ α₂ : ℕ) (p : Fin α₀) (q : Fin α₁) :
    SimpleGraph.rotationFaceDegree (threeWallShellGraph α₀ α₁ α₂)
      (threeWallShellRotation α₀ α₁ α₂)
      (SimpleGraph.rotationFaceOf (threeWallShellGraph α₀ α₁ α₂)
        (threeWallShellRotation α₀ α₁ α₂) (threeWallShellWall2Dart α₀ α₁ α₂ p q)) = 4 :=
  (shellSlotSpec α₀ α₁ α₂).faceDegree_eq_four _ (shellWall2_cycle α₀ α₁ α₂ p q).2.2.2

/-- Distinct `(q, r)` select distinct $x_0$-wall faces. -/
theorem rotationFaceOf_threeWallShellWall0Dart_inj (α₀ α₁ α₂ : ℕ) :
    Function.Injective (fun t : Fin α₁ × Fin α₂ ↦
      SimpleGraph.rotationFaceOf (threeWallShellGraph α₀ α₁ α₂)
        (threeWallShellRotation α₀ α₁ α₂) (threeWallShellWall0Dart α₀ α₁ α₂ t.1 t.2)) := by
  rintro ⟨q₁, r₁⟩ ⟨q₂, r₂⟩ h
  obtain ⟨h1, h2, h3, h4, -, -⟩ := shellWall0_cycle α₀ α₁ α₂ q₁ r₁
  obtain ⟨k, hk⟩ := perm_sameCycle_fin4 _ h4 ((rotationFaceOf_eq_iff _ _).mp h)
  have hslot := congrArg shellDartSlot hk
  have hs0 : shellDartSlot (threeWallShellWall0Dart α₀ α₁ α₂ q₂ r₂) = 2 :=
    shellDartSlot_mk _ _ _ _ _ _
  fin_cases k
  · rw [pow_zero, Perm.one_apply] at hk
    have hq := congrArg (fun d : (threeWallShellGraph α₀ α₁ α₂).Dart ↦ (d.fst.val 1).val) hk
    have hr := congrArg (fun d : (threeWallShellGraph α₀ α₁ α₂).Dart ↦ (d.fst.val 2).val) hk
    simp only [threeWallShellWall0Dart_fst_val_one, threeWallShellWall0Dart_fst_val_two] at hq hr
    exact Prod.ext (Fin.ext hq) (Fin.ext hr)
  · rw [pow_one, h1, shellDartSlot_mk, hs0] at hslot; cases hslot
  · rw [h2, shellDartSlot_mk, hs0] at hslot; cases hslot
  · rw [h3, shellDartSlot_mk, hs0] at hslot; cases hslot

/-- Distinct `(p, r)` select distinct $x_1$-wall faces. -/
theorem rotationFaceOf_threeWallShellWall1Dart_inj (α₀ α₁ α₂ : ℕ) :
    Function.Injective (fun t : Fin α₀ × Fin α₂ ↦
      SimpleGraph.rotationFaceOf (threeWallShellGraph α₀ α₁ α₂)
        (threeWallShellRotation α₀ α₁ α₂) (threeWallShellWall1Dart α₀ α₁ α₂ t.1 t.2)) := by
  rintro ⟨p₁, r₁⟩ ⟨p₂, r₂⟩ h
  obtain ⟨h1, h2, h3, h4, -, -⟩ := shellWall1_cycle α₀ α₁ α₂ p₁ r₁
  obtain ⟨k, hk⟩ := perm_sameCycle_fin4 _ h4 ((rotationFaceOf_eq_iff _ _).mp h)
  have hslot := congrArg shellDartSlot hk
  have hs0 : shellDartSlot (threeWallShellWall1Dart α₀ α₁ α₂ p₂ r₂) = 4 :=
    shellDartSlot_mk _ _ _ _ _ _
  fin_cases k
  · rw [pow_zero, Perm.one_apply] at hk
    have hp := congrArg (fun d : (threeWallShellGraph α₀ α₁ α₂).Dart ↦ (d.fst.val 0).val) hk
    have hr := congrArg (fun d : (threeWallShellGraph α₀ α₁ α₂).Dart ↦ (d.fst.val 2).val) hk
    simp only [threeWallShellWall1Dart_fst_val_zero, threeWallShellWall1Dart_fst_val_two] at hp hr
    exact Prod.ext (Fin.ext hp) (Fin.ext hr)
  · rw [pow_one, h1, shellDartSlot_mk, hs0] at hslot; cases hslot
  · rw [h2, shellDartSlot_mk, hs0] at hslot; cases hslot
  · rw [h3, shellDartSlot_mk, hs0] at hslot; cases hslot

/-- Distinct `(p, q)` select distinct $x_2$-wall faces. -/
theorem rotationFaceOf_threeWallShellWall2Dart_inj (α₀ α₁ α₂ : ℕ) :
    Function.Injective (fun t : Fin α₀ × Fin α₁ ↦
      SimpleGraph.rotationFaceOf (threeWallShellGraph α₀ α₁ α₂)
        (threeWallShellRotation α₀ α₁ α₂) (threeWallShellWall2Dart α₀ α₁ α₂ t.1 t.2)) := by
  rintro ⟨p₁, q₁⟩ ⟨p₂, q₂⟩ h
  obtain ⟨h1, h2, h3, h4, -, -⟩ := shellWall2_cycle α₀ α₁ α₂ p₁ q₁
  obtain ⟨k, hk⟩ := perm_sameCycle_fin4 _ h4 ((rotationFaceOf_eq_iff _ _).mp h)
  have hslot := congrArg shellDartSlot hk
  have hs0 : shellDartSlot (threeWallShellWall2Dart α₀ α₁ α₂ p₂ q₂) = 0 :=
    shellDartSlot_mk _ _ _ _ _ _
  fin_cases k
  · rw [pow_zero, Perm.one_apply] at hk
    have hp := congrArg (fun d : (threeWallShellGraph α₀ α₁ α₂).Dart ↦ (d.fst.val 0).val) hk
    have hq := congrArg (fun d : (threeWallShellGraph α₀ α₁ α₂).Dart ↦ (d.fst.val 1).val) hk
    simp only [threeWallShellWall2Dart_fst_val_zero, threeWallShellWall2Dart_fst_val_one] at hp hq
    exact Prod.ext (Fin.ext hp) (Fin.ext hq)
  · rw [pow_one, h1, shellDartSlot_mk, hs0] at hslot; cases hslot
  · rw [h2, shellDartSlot_mk, hs0] at hslot; cases hslot
  · rw [h3, shellDartSlot_mk, hs0] at hslot; cases hslot

/-- The $x_0$-wall faces are disjoint from the $x_1$-wall faces. -/
theorem rotationFaceOf_threeWallShellWall0Dart_ne_wall1 (α₀ α₁ α₂ : ℕ)
    (q : Fin α₁) (r : Fin α₂) (p : Fin α₀) (r' : Fin α₂) :
    SimpleGraph.rotationFaceOf (threeWallShellGraph α₀ α₁ α₂) (threeWallShellRotation α₀ α₁ α₂)
        (threeWallShellWall0Dart α₀ α₁ α₂ q r) ≠
      SimpleGraph.rotationFaceOf (threeWallShellGraph α₀ α₁ α₂) (threeWallShellRotation α₀ α₁ α₂)
        (threeWallShellWall1Dart α₀ α₁ α₂ p r') := by
  intro h
  obtain ⟨h1, h2, h3, h4, -, -⟩ := shellWall0_cycle α₀ α₁ α₂ q r
  obtain ⟨k, hk⟩ := perm_sameCycle_fin4 _ h4 ((rotationFaceOf_eq_iff _ _).mp h)
  have hslot := congrArg shellDartSlot hk
  have hs1 : shellDartSlot (threeWallShellWall1Dart α₀ α₁ α₂ p r') = 4 :=
    shellDartSlot_mk _ _ _ _ _ _
  fin_cases k
  · dsimp only [threeWallShellWall0Dart] at hslot
    rw [pow_zero, Perm.one_apply, shellDartSlot_mk, hs1] at hslot; cases hslot
  · have hx0 := congrArg (fun d : (threeWallShellGraph α₀ α₁ α₂).Dart ↦ (d.fst.val 0).val) hk
    rw [pow_one, h1] at hx0
    simp [mkShellDart, shellV0, shellCorner, threeWallShellWall1Dart_fst_val_zero] at hx0; omega
  · rw [h2, shellDartSlot_mk, hs1] at hslot; cases hslot
  · rw [h3, shellDartSlot_mk, hs1] at hslot; cases hslot

/-- The $x_0$-wall faces are disjoint from the $x_2$-wall faces. -/
theorem rotationFaceOf_threeWallShellWall0Dart_ne_wall2 (α₀ α₁ α₂ : ℕ)
    (q : Fin α₁) (r : Fin α₂) (p : Fin α₀) (q' : Fin α₁) :
    SimpleGraph.rotationFaceOf (threeWallShellGraph α₀ α₁ α₂) (threeWallShellRotation α₀ α₁ α₂)
        (threeWallShellWall0Dart α₀ α₁ α₂ q r) ≠
      SimpleGraph.rotationFaceOf (threeWallShellGraph α₀ α₁ α₂) (threeWallShellRotation α₀ α₁ α₂)
        (threeWallShellWall2Dart α₀ α₁ α₂ p q') := by
  intro h; obtain ⟨h1, h2, h3, h4, -, -⟩ := shellWall0_cycle α₀ α₁ α₂ q r
  obtain ⟨k, hk⟩ := perm_sameCycle_fin4 _ h4 ((rotationFaceOf_eq_iff _ _).mp h)
  have hslot := congrArg shellDartSlot hk
  have hs2 : shellDartSlot (threeWallShellWall2Dart α₀ α₁ α₂ p q') = 0 :=
    shellDartSlot_mk _ _ _ _ _ _
  fin_cases k
  · dsimp only [threeWallShellWall0Dart] at hslot
    rw [pow_zero, Perm.one_apply, shellDartSlot_mk, hs2] at hslot; cases hslot
  · rw [pow_one, h1, shellDartSlot_mk, hs2] at hslot; cases hslot
  · rw [h2, shellDartSlot_mk, hs2] at hslot; cases hslot
  · rw [h3, shellDartSlot_mk, hs2] at hslot; cases hslot

/-- The $x_1$-wall faces are disjoint from the $x_2$-wall faces. -/
theorem rotationFaceOf_threeWallShellWall1Dart_ne_wall2 (α₀ α₁ α₂ : ℕ)
    (p : Fin α₀) (r : Fin α₂) (p' : Fin α₀) (q : Fin α₁) :
    SimpleGraph.rotationFaceOf (threeWallShellGraph α₀ α₁ α₂) (threeWallShellRotation α₀ α₁ α₂)
        (threeWallShellWall1Dart α₀ α₁ α₂ p r) ≠
      SimpleGraph.rotationFaceOf (threeWallShellGraph α₀ α₁ α₂) (threeWallShellRotation α₀ α₁ α₂)
        (threeWallShellWall2Dart α₀ α₁ α₂ p' q) := by
  intro h; obtain ⟨h1, h2, h3, h4, -, -⟩ := shellWall1_cycle α₀ α₁ α₂ p r
  obtain ⟨k, hk⟩ := perm_sameCycle_fin4 _ h4 ((rotationFaceOf_eq_iff _ _).mp h)
  have hslot := congrArg shellDartSlot hk
  have hs2 : shellDartSlot (threeWallShellWall2Dart α₀ α₁ α₂ p' q) = 0 :=
    shellDartSlot_mk _ _ _ _ _ _
  fin_cases k
  · dsimp only [threeWallShellWall1Dart] at hslot
    rw [pow_zero, Perm.one_apply, shellDartSlot_mk, hs2] at hslot; cases hslot
  · have hx1 := congrArg (fun d : (threeWallShellGraph α₀ α₁ α₂).Dart ↦ (d.fst.val 1).val) hk
    rw [pow_one, h1] at hx1
    simp [mkShellDart, shellV1, shellCorner, threeWallShellWall2Dart_fst_val_one] at hx1; omega
  · rw [h2, shellDartSlot_mk, hs2] at hslot; cases hslot
  · rw [h3, shellDartSlot_mk, hs2] at hslot; cases hslot

/-- The outer boundary face is disjoint from every $x_0$-wall face when `1 ≤ α₀` and `1 ≤ α₁`. -/
theorem rotationFaceOf_threeWallShellOuterDart_ne_wall0 (α₀ α₁ α₂ : ℕ)
    (h₀ : 1 ≤ α₀) (h₁ : 1 ≤ α₁) (q : Fin α₁) (r : Fin α₂) :
    SimpleGraph.rotationFaceOf (threeWallShellGraph α₀ α₁ α₂) (threeWallShellRotation α₀ α₁ α₂)
        (threeWallShellOuterDart α₀ α₁ α₂ h₁) ≠
      SimpleGraph.rotationFaceOf (threeWallShellGraph α₀ α₁ α₂) (threeWallShellRotation α₀ α₁ α₂)
        (threeWallShellWall0Dart α₀ α₁ α₂ q r) := by
  intro h; obtain ⟨h1, h2, h3, h4, -, -⟩ := shellWall0_cycle α₀ α₁ α₂ q r
  obtain ⟨k, hk⟩ := perm_sameCycle_fin4 _ h4 ((rotationFaceOf_eq_iff _ _).mp h.symm)
  have hslot := congrArg shellDartSlot hk
  have ho : shellDartSlot (threeWallShellOuterDart α₀ α₁ α₂ h₁) = 2 :=
    shellDartSlot_mk _ _ _ _ _ _
  fin_cases k
  · have hx0 := congrArg (fun d : (threeWallShellGraph α₀ α₁ α₂).Dart ↦ (d.fst.val 0).val) hk
    rw [pow_zero, Perm.one_apply] at hx0
    simp only [threeWallShellWall0Dart_fst_val_zero, threeWallShellOuterDart_fst_val_zero] at hx0
    omega
  · rw [pow_one, h1, shellDartSlot_mk, ho] at hslot; cases hslot
  · rw [h2, shellDartSlot_mk, ho] at hslot; cases hslot
  · rw [h3, shellDartSlot_mk, ho] at hslot; cases hslot

/-- The outer boundary face is disjoint from every $x_1$-wall face when `1 ≤ α₁`. -/
theorem rotationFaceOf_threeWallShellOuterDart_ne_wall1 (α₀ α₁ α₂ : ℕ)
    (h₁ : 1 ≤ α₁) (p : Fin α₀) (r : Fin α₂) :
    SimpleGraph.rotationFaceOf (threeWallShellGraph α₀ α₁ α₂) (threeWallShellRotation α₀ α₁ α₂)
        (threeWallShellOuterDart α₀ α₁ α₂ h₁) ≠
      SimpleGraph.rotationFaceOf (threeWallShellGraph α₀ α₁ α₂) (threeWallShellRotation α₀ α₁ α₂)
        (threeWallShellWall1Dart α₀ α₁ α₂ p r) := by
  intro h; obtain ⟨h1, h2, h3, h4, -, -⟩ := shellWall1_cycle α₀ α₁ α₂ p r
  obtain ⟨k, hk⟩ := perm_sameCycle_fin4 _ h4 ((rotationFaceOf_eq_iff _ _).mp h.symm)
  have hslot := congrArg shellDartSlot hk
  have ho : shellDartSlot (threeWallShellOuterDart α₀ α₁ α₂ h₁) = 2 :=
    shellDartSlot_mk _ _ _ _ _ _
  fin_cases k
  · dsimp only [threeWallShellWall1Dart] at hslot
    rw [pow_zero, Perm.one_apply, shellDartSlot_mk, ho] at hslot; cases hslot
  · rw [pow_one, h1, shellDartSlot_mk, ho] at hslot; cases hslot
  · rw [h2, shellDartSlot_mk, ho] at hslot; cases hslot
  · rw [h3, shellDartSlot_mk, ho] at hslot; cases hslot

/-- The outer boundary face is disjoint from every $x_2$-wall face when `1 ≤ α₁`. -/
theorem rotationFaceOf_threeWallShellOuterDart_ne_wall2 (α₀ α₁ α₂ : ℕ)
    (h₁ : 1 ≤ α₁) (p : Fin α₀) (q : Fin α₁) :
    SimpleGraph.rotationFaceOf (threeWallShellGraph α₀ α₁ α₂) (threeWallShellRotation α₀ α₁ α₂)
        (threeWallShellOuterDart α₀ α₁ α₂ h₁) ≠
      SimpleGraph.rotationFaceOf (threeWallShellGraph α₀ α₁ α₂) (threeWallShellRotation α₀ α₁ α₂)
        (threeWallShellWall2Dart α₀ α₁ α₂ p q) := by
  intro h; obtain ⟨h1, h2, h3, h4, -, -⟩ := shellWall2_cycle α₀ α₁ α₂ p q
  obtain ⟨k, hk⟩ := perm_sameCycle_fin4 _ h4 ((rotationFaceOf_eq_iff _ _).mp h.symm)
  have hslot := congrArg shellDartSlot hk
  have ho : shellDartSlot (threeWallShellOuterDart α₀ α₁ α₂ h₁) = 2 :=
    shellDartSlot_mk _ _ _ _ _ _
  fin_cases k
  · dsimp only [threeWallShellWall2Dart] at hslot
    rw [pow_zero, Perm.one_apply, shellDartSlot_mk, ho] at hslot; cases hslot
  · have hx0 := congrArg (fun d : (threeWallShellGraph α₀ α₁ α₂).Dart ↦ (d.fst.val 0).val) hk
    rw [pow_one, h1] at hx0
    simp [mkShellDart, shellV2, shellCorner, threeWallShellOuterDart_fst_val_zero] at hx0
  · rw [h2, shellDartSlot_mk, ho] at hslot; cases hslot
  · rw [h3, shellDartSlot_mk, ho] at hslot; cases hslot

private lemma card_shell_two_or (a b : ℕ) :
    Fintype.card {p : Fin (a + 1) × Fin (b + 1) // p.1.val = a ∨ p.2.val = b} = a + b + 1 := by
  let P := fun p : Fin (a + 1) × Fin (b + 1) ↦ p.1.val = a ∨ p.2.val = b
  have heq : Fintype.card {p // P p} + Fintype.card {p // ¬ P p} = (a + 1) * (b + 1) := by
    have h1 := Fintype.card_subtype_compl P; have h2 := Fintype.card_subtype_le P
    simp only [Fintype.card_prod, Fintype.card_fin] at h1 h2; omega
  let e : {p // ¬ P p} ≃ Fin a × Fin b :=
    { toFun := fun p ↦
        (⟨p.val.1.val, by have := p.val.1.isLt; have := p.prop; dsimp [P] at *; omega⟩,
         ⟨p.val.2.val, by have := p.val.2.isLt; have := p.prop; dsimp [P] at *; omega⟩)
      invFun := fun q ↦ ⟨(⟨q.1.val, by omega⟩, ⟨q.2.val, by omega⟩), by
        have h1 := q.1.isLt; have h2 := q.2.isLt
        dsimp [P]; rw [not_or]; exact ⟨by omega, by omega⟩⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hcomp : Fintype.card {p // ¬ P p} = a * b := by
    simpa [Fintype.card_prod, Fintype.card_fin] using Fintype.card_congr e
  rw [hcomp] at heq; dsimp [P] at heq
  have : (a + 1) * (b + 1) = a * b + a + b + 1 := by ring
  omega

private lemma card_shellVertex (α₀ α₁ α₂ : ℕ) :
    Fintype.card {v : ∀ i : Fin 3, Fin (![α₀, α₁, α₂] i + 1) //
      (v 0).val = α₀ ∨ (v 1).val = α₁ ∨ (v 2).val = α₂} =
      α₀ * α₁ + α₀ * α₂ + α₁ * α₂ + α₀ + α₁ + α₂ + 1 := by
  let P := fun v : ∀ i : Fin 3, Fin (![α₀, α₁, α₂] i + 1) ↦
    (v 0).val = α₀ ∨ (v 1).val = α₁ ∨ (v 2).val = α₂
  have heq : Fintype.card {v // P v} + Fintype.card {v // ¬ P v} =
      (α₀ + 1) * (α₁ + 1) * (α₂ + 1) := by
    have h1 := Fintype.card_subtype_compl P; have h2 := Fintype.card_subtype_le P
    have ht : Fintype.card (∀ i : Fin 3, Fin (![α₀, α₁, α₂] i + 1)) =
        (α₀ + 1) * (α₁ + 1) * (α₂ + 1) := by
      rw [card_gridGraph_vertex, Fin.prod_univ_three]; rfl
    omega
  let e : {v // ¬ P v} ≃ Fin α₀ × Fin α₁ × Fin α₂ :=
    { toFun := fun v ↦
        (⟨(v.val 0).val, by have := (v.val 0).isLt; have := v.prop; dsimp [P] at *; omega⟩,
         ⟨(v.val 1).val, by have := (v.val 1).isLt; have := v.prop; dsimp [P] at *; omega⟩,
         ⟨(v.val 2).val, by have := (v.val 2).isLt; have := v.prop; dsimp [P] at *; omega⟩)
      invFun := fun t ↦ ⟨shellCorner α₀ α₁ α₂ t.1.val t.2.1.val t.2.2.val
        (by omega) (by omega) (by omega), by
        dsimp [P, shellCorner]; have := t.1.isLt; have := t.2.1.isLt; have := t.2.2.isLt; omega⟩
      left_inv := fun v ↦ Subtype.ext <| fin3_eq rfl rfl rfl
      right_inv := fun ⟨_, _, _⟩ ↦ rfl }
  have hcomp : Fintype.card {v // ¬ P v} = α₀ * α₁ * α₂ := by
    simpa [Fintype.card_prod, Fintype.card_fin, mul_assoc] using Fintype.card_congr e
  rw [hcomp] at heq; dsimp [P] at heq
  have halg : (α₀ + 1) * (α₁ + 1) * (α₂ + 1) =
      α₀ * α₁ * α₂ + (α₀ * α₁ + α₀ * α₂ + α₁ * α₂ + α₀ + α₁ + α₂ + 1) := by ring
  linarith

private lemma card_shellDart_eq (α₀ α₁ α₂ : ℕ) :
    Fintype.card (threeWallShellGraph α₀ α₁ α₂).Dart =
      2 * (2 * (α₀ * α₁ + α₀ * α₂ + α₁ * α₂) + α₀ + α₁ + α₂) := by
  let V := {v : ∀ i : Fin 3, Fin (![α₀, α₁, α₂] i + 1) //
    (v 0).val = α₀ ∨ (v 1).val = α₁ ∨ (v 2).val = α₂}
  let A (s : Fin 6) := {x : V // shellMaskAvail (shellAvail α₀ α₁ α₂ x) s = true}
  let eDart : (threeWallShellGraph α₀ α₁ α₂).Dart ≃ Σ s : Fin 6, A s :=
    { toFun := fun d ↦ ⟨shellDartSlot d, ⟨d.fst, shellAvail_dart d⟩⟩
      invFun := fun ⟨s, x⟩ ↦ mkShellDart α₀ α₁ α₂ x.val s x.prop
      left_inv := fun d ↦ shell_mk_eta d
      right_inv := fun ⟨s, x⟩ ↦ Sigma.subtype_ext (shellDartSlot_mk α₀ α₁ α₂ x.val s x.prop)
        (Subtype.ext rfl) }
  have hsum : Fintype.card (threeWallShellGraph α₀ α₁ α₂).Dart =
      ∑ s : Fin 6, Fintype.card (A s) := by
    simpa [Fintype.card_sigma] using Fintype.card_congr eDart
  have hxA : ∀ x : V, ∀ s : Fin 6, shellMaskAvail (shellAvail α₀ α₁ α₂ x) s = true →
      match s with
      | 0 => (x.val 0).val < α₀ ∧ ((x.val 1).val = α₁ ∨ (x.val 2).val = α₂)
      | 1 => 0 < (x.val 2).val ∧ ((x.val 0).val = α₀ ∨ (x.val 1).val = α₁)
      | 2 => (x.val 1).val < α₁ ∧ ((x.val 0).val = α₀ ∨ (x.val 2).val = α₂)
      | 3 => 0 < (x.val 0).val ∧ ((x.val 1).val = α₁ ∨ (x.val 2).val = α₂)
      | 4 => (x.val 2).val < α₂ ∧ ((x.val 0).val = α₀ ∨ (x.val 1).val = α₁)
      | 5 => 0 < (x.val 1).val ∧ ((x.val 0).val = α₀ ∨ (x.val 2).val = α₂) := by
    intro x s h; fin_cases s <;>
      · simp only [shellMaskAvail, shellAvail, decide_eq_true_eq] at h; exact h
  have hc0 : Fintype.card (A 0) = α₀ * (α₁ + α₂ + 1) := by
    let e0 : A 0 ≃ Fin α₀ × {p : Fin (α₁ + 1) × Fin (α₂ + 1) // p.1.val = α₁ ∨ p.2.val = α₂} :=
      { toFun := fun x ↦ have h := hxA x.val 0 x.prop
          (⟨(x.val.val 0).val, h.1⟩, ⟨(x.val.val 1, x.val.val 2), h.2⟩)
        invFun := fun ⟨i, p⟩ ↦ ⟨⟨shellCorner α₀ α₁ α₂ i.val p.val.1.val p.val.2.val
          (by omega) p.val.1.isLt p.val.2.isLt, Or.inr p.prop⟩, by
          simp [shellMaskAvail, shellAvail, shellCorner, i.isLt, p.prop]⟩
        left_inv := fun _ ↦ Subtype.ext (Subtype.ext (fin3_eq rfl rfl rfl))
        right_inv := fun ⟨_, _⟩ ↦ rfl }
    simpa [Fintype.card_prod, Fintype.card_fin, card_shell_two_or] using Fintype.card_congr e0
  have hc3 : Fintype.card (A 3) = α₀ * (α₁ + α₂ + 1) := by
    let e3 : A 3 ≃ Fin α₀ × {p : Fin (α₁ + 1) × Fin (α₂ + 1) // p.1.val = α₁ ∨ p.2.val = α₂} :=
      { toFun := fun x ↦ have h := hxA x.val 3 x.prop
          (⟨(x.val.val 0).val - 1,
            by have hlt := (x.val.val 0).isLt; dsimp at hlt; omega⟩,
           ⟨(x.val.val 1, x.val.val 2), h.2⟩)
        invFun := fun ⟨i, p⟩ ↦ ⟨⟨shellCorner α₀ α₁ α₂ (i.val + 1) p.val.1.val p.val.2.val
          (by omega) p.val.1.isLt p.val.2.isLt, Or.inr p.prop⟩, by
          simp [shellMaskAvail, shellAvail, shellCorner, p.prop]⟩
        left_inv := fun x ↦ Subtype.ext (Subtype.ext (fin3_eq
          (by have h := hxA x.val 3 x.prop; dsimp [shellCorner]; omega) rfl rfl))
        right_inv := fun ⟨_, _⟩ ↦ Prod.ext (Fin.ext (by simp [shellCorner])) rfl }
    simpa [Fintype.card_prod, Fintype.card_fin, card_shell_two_or] using Fintype.card_congr e3
  have hc2 : Fintype.card (A 2) = α₁ * (α₀ + α₂ + 1) := by
    let e2 : A 2 ≃ Fin α₁ × {p : Fin (α₀ + 1) × Fin (α₂ + 1) // p.1.val = α₀ ∨ p.2.val = α₂} :=
      { toFun := fun x ↦ have h := hxA x.val 2 x.prop
          (⟨(x.val.val 1).val, h.1⟩, ⟨(x.val.val 0, x.val.val 2), h.2⟩)
        invFun := fun ⟨j, p⟩ ↦ ⟨⟨shellCorner α₀ α₁ α₂ p.val.1.val j.val p.val.2.val
          p.val.1.isLt (by omega) p.val.2.isLt,
          p.prop.elim (fun h ↦ Or.inl h) (fun h ↦ Or.inr (Or.inr h))⟩, by
          simp [shellMaskAvail, shellAvail, shellCorner, j.isLt, p.prop]⟩
        left_inv := fun _ ↦ Subtype.ext (Subtype.ext (fin3_eq rfl rfl rfl))
        right_inv := fun ⟨_, _⟩ ↦ rfl }
    simpa [Fintype.card_prod, Fintype.card_fin, card_shell_two_or] using Fintype.card_congr e2
  have hc5 : Fintype.card (A 5) = α₁ * (α₀ + α₂ + 1) := by
    let e5 : A 5 ≃ Fin α₁ × {p : Fin (α₀ + 1) × Fin (α₂ + 1) // p.1.val = α₀ ∨ p.2.val = α₂} :=
      { toFun := fun x ↦ have h := hxA x.val 5 x.prop
          (⟨(x.val.val 1).val - 1,
            by have hlt := (x.val.val 1).isLt; dsimp at hlt; omega⟩,
           ⟨(x.val.val 0, x.val.val 2), h.2⟩)
        invFun := fun ⟨j, p⟩ ↦ ⟨⟨shellCorner α₀ α₁ α₂ p.val.1.val (j.val + 1) p.val.2.val
          p.val.1.isLt (by omega) p.val.2.isLt,
          p.prop.elim (fun h ↦ Or.inl h) (fun h ↦ Or.inr (Or.inr h))⟩, by
          simp [shellMaskAvail, shellAvail, shellCorner, p.prop]⟩
        left_inv := fun x ↦ Subtype.ext (Subtype.ext (fin3_eq rfl
          (by have h := hxA x.val 5 x.prop; dsimp [shellCorner]; omega) rfl))
        right_inv := fun ⟨_, _⟩ ↦ Prod.ext (Fin.ext (by simp [shellCorner])) rfl }
    simpa [Fintype.card_prod, Fintype.card_fin, card_shell_two_or] using Fintype.card_congr e5
  have hc4 : Fintype.card (A 4) = α₂ * (α₀ + α₁ + 1) := by
    let e4 : A 4 ≃ Fin α₂ × {p : Fin (α₀ + 1) × Fin (α₁ + 1) // p.1.val = α₀ ∨ p.2.val = α₁} :=
      { toFun := fun x ↦ have h := hxA x.val 4 x.prop
          (⟨(x.val.val 2).val, h.1⟩, ⟨(x.val.val 0, x.val.val 1), h.2⟩)
        invFun := fun ⟨k, p⟩ ↦ ⟨⟨shellCorner α₀ α₁ α₂ p.val.1.val p.val.2.val k.val
          p.val.1.isLt p.val.2.isLt (by omega),
          p.prop.elim (fun h ↦ Or.inl h) (fun h ↦ Or.inr (Or.inl h))⟩, by
          simp [shellMaskAvail, shellAvail, shellCorner, k.isLt, p.prop]⟩
        left_inv := fun _ ↦ Subtype.ext (Subtype.ext (fin3_eq rfl rfl rfl))
        right_inv := fun ⟨_, _⟩ ↦ rfl }
    simpa [Fintype.card_prod, Fintype.card_fin, card_shell_two_or] using Fintype.card_congr e4
  have hc1 : Fintype.card (A 1) = α₂ * (α₀ + α₁ + 1) := by
    let e1 : A 1 ≃ Fin α₂ × {p : Fin (α₀ + 1) × Fin (α₁ + 1) // p.1.val = α₀ ∨ p.2.val = α₁} :=
      { toFun := fun x ↦ have h := hxA x.val 1 x.prop
          (⟨(x.val.val 2).val - 1,
            by have hlt := (x.val.val 2).isLt; dsimp at hlt; omega⟩,
           ⟨(x.val.val 0, x.val.val 1), h.2⟩)
        invFun := fun ⟨k, p⟩ ↦ ⟨⟨shellCorner α₀ α₁ α₂ p.val.1.val p.val.2.val (k.val + 1)
          p.val.1.isLt p.val.2.isLt (by omega),
          p.prop.elim (fun h ↦ Or.inl h) (fun h ↦ Or.inr (Or.inl h))⟩, by
          simp [shellMaskAvail, shellAvail, shellCorner, p.prop]⟩
        left_inv := fun x ↦ Subtype.ext (Subtype.ext (fin3_eq rfl rfl
          (by have h := hxA x.val 1 x.prop; dsimp [shellCorner]; omega)))
        right_inv := fun ⟨_, _⟩ ↦ Prod.ext (Fin.ext (by simp [shellCorner])) rfl }
    simpa [Fintype.card_prod, Fintype.card_fin, card_shell_two_or] using Fintype.card_congr e1
  rw [hsum, Fin.sum_univ_six, hc0, hc1, hc2, hc3, hc4, hc5]; ring

private lemma card_edgeFinset_threeWallShellGraph (α₀ α₁ α₂ : ℕ) :
    (threeWallShellGraph α₀ α₁ α₂).edgeFinset.card =
      2 * (α₀ * α₁ + α₀ * α₂ + α₁ * α₂) + α₀ + α₁ + α₂ := by
  have hd := (threeWallShellGraph α₀ α₁ α₂).dart_card_eq_twice_card_edges
  rw [card_shellDart_eq] at hd; omega

private def shellFaceEmbed (α₀ α₁ α₂ : ℕ) (h₁ : 1 ≤ α₁) :
    Option ((Fin α₁ × Fin α₂) ⊕ (Fin α₀ × Fin α₂) ⊕ (Fin α₀ × Fin α₁)) →
      RotationFace (threeWallShellGraph α₀ α₁ α₂) (threeWallShellRotation α₀ α₁ α₂)
  | none => rotationFaceOf _ _ (threeWallShellOuterDart α₀ α₁ α₂ h₁)
  | some (.inl (q, r)) => rotationFaceOf _ _ (threeWallShellWall0Dart α₀ α₁ α₂ q r)
  | some (.inr (.inl (p, r))) => rotationFaceOf _ _ (threeWallShellWall1Dart α₀ α₁ α₂ p r)
  | some (.inr (.inr (p, q))) => rotationFaceOf _ _ (threeWallShellWall2Dart α₀ α₁ α₂ p q)

private lemma shellFaceEmbed_inj (α₀ α₁ α₂ : ℕ) (h₀ : 1 ≤ α₀) (h₁ : 1 ≤ α₁) :
    Function.Injective (shellFaceEmbed α₀ α₁ α₂ h₁) := by
  rintro (⟨⟩ | ⟨q₁, r₁⟩ | ⟨p₁, r₁⟩ | ⟨p₁, q₁⟩) (⟨⟩ | ⟨q₂, r₂⟩ | ⟨p₂, r₂⟩ | ⟨p₂, q₂⟩) heq
  · rfl
  · exact absurd heq (rotationFaceOf_threeWallShellOuterDart_ne_wall0 α₀ α₁ α₂ h₀ h₁ q₂ r₂)
  · exact absurd heq (rotationFaceOf_threeWallShellOuterDart_ne_wall1 α₀ α₁ α₂ h₁ p₂ r₂)
  · exact absurd heq (rotationFaceOf_threeWallShellOuterDart_ne_wall2 α₀ α₁ α₂ h₁ p₂ q₂)
  · exact absurd heq.symm (rotationFaceOf_threeWallShellOuterDart_ne_wall0 α₀ α₁ α₂ h₀ h₁ q₁ r₁)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (rotationFaceOf_threeWallShellWall0Dart_inj α₀ α₁ α₂ heq); rfl
  · exact absurd heq (rotationFaceOf_threeWallShellWall0Dart_ne_wall1 α₀ α₁ α₂ q₁ r₁ p₂ r₂)
  · exact absurd heq (rotationFaceOf_threeWallShellWall0Dart_ne_wall2 α₀ α₁ α₂ q₁ r₁ p₂ q₂)
  · exact absurd heq.symm (rotationFaceOf_threeWallShellOuterDart_ne_wall1 α₀ α₁ α₂ h₁ p₁ r₁)
  · exact absurd heq.symm (rotationFaceOf_threeWallShellWall0Dart_ne_wall1 α₀ α₁ α₂ q₂ r₂ p₁ r₁)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (rotationFaceOf_threeWallShellWall1Dart_inj α₀ α₁ α₂ heq); rfl
  · exact absurd heq (rotationFaceOf_threeWallShellWall1Dart_ne_wall2 α₀ α₁ α₂ p₁ r₁ p₂ q₂)
  · exact absurd heq.symm (rotationFaceOf_threeWallShellOuterDart_ne_wall2 α₀ α₁ α₂ h₁ p₁ q₁)
  · exact absurd heq.symm (rotationFaceOf_threeWallShellWall0Dart_ne_wall2 α₀ α₁ α₂ q₂ r₂ p₁ q₁)
  · exact absurd heq.symm (rotationFaceOf_threeWallShellWall1Dart_ne_wall2 α₀ α₁ α₂ p₂ r₂ p₁ q₁)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (rotationFaceOf_threeWallShellWall2Dart_inj α₀ α₁ α₂ heq); rfl

private lemma threeWallShell_face_euler (α₀ α₁ α₂ : ℕ) (h₀ : 1 ≤ α₀) (h₁ : 1 ≤ α₁) :
    let G := threeWallShellGraph α₀ α₁ α₂; let ρ := threeWallShellRotation α₀ α₁ α₂
    Fintype.card (RotationFace G ρ) = α₁ * α₂ + α₀ * α₂ + α₀ * α₁ + 1 ∧
      rotationGenus G ρ = 0 := by
  intro G ρ
  have hFle : α₁ * α₂ + α₀ * α₂ + α₀ * α₁ + 1 ≤ Fintype.card (RotationFace G ρ) := by
    have hle := Fintype.card_le_of_injective _ (shellFaceEmbed_inj α₀ α₁ α₂ h₀ h₁)
    have hc : Fintype.card
        (Option ((Fin α₁ × Fin α₂) ⊕ (Fin α₀ × Fin α₂) ⊕ (Fin α₀ × Fin α₁))) =
        α₁ * α₂ + α₀ * α₂ + α₀ * α₁ + 1 := by
      simp [Fintype.card_option, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
      ring
    exact hc ▸ hle
  have hV := card_shellVertex α₀ α₁ α₂
  have hE := card_edgeFinset_threeWallShellGraph α₀ α₁ α₂
  have heul := euler_formula_of_isGraphRotation (threeWallShellGraph_connected α₀ α₁ α₂)
    ⟨threeWallShellOuterDart α₀ α₁ α₂ h₁⟩ (isGraphRotation_threeWallShellRotation α₀ α₁ α₂)
  change (Fintype.card {v : ∀ i : Fin 3, Fin (![α₀, α₁, α₂] i + 1) //
      (v 0).val = α₀ ∨ (v 1).val = α₁ ∨ (v 2).val = α₂} : ℤ) -
      (threeWallShellGraph α₀ α₁ α₂).edgeFinset.card +
      Fintype.card (RotationFace G ρ) = 2 - 2 * (rotationGenus G ρ : ℤ) at heul
  rw [hV, hE] at heul
  have halg : ((α₀ * α₁ + α₀ * α₂ + α₁ * α₂ + α₀ + α₁ + α₂ + 1 : ℕ) : ℤ) -
      ((2 * (α₀ * α₁ + α₀ * α₂ + α₁ * α₂) + α₀ + α₁ + α₂ : ℕ) : ℤ) +
      ((α₁ * α₂ + α₀ * α₂ + α₀ * α₁ + 1 : ℕ) : ℤ) = 2 := by push_cast; ring
  omega

/-- Exact face count `α₁ * α₂ + α₀ * α₂ + α₀ * α₁ + 1` for
`Combinatorics.Grid.threeWallShellRotation α₀ α₁ α₂` when `1 ≤ α₀` and `1 ≤ α₁`. -/
theorem card_rotationFace_threeWallShellRotation (α₀ α₁ α₂ : ℕ) (h₀ : 1 ≤ α₀) (h₁ : 1 ≤ α₁) :
    Fintype.card (SimpleGraph.RotationFace (threeWallShellGraph α₀ α₁ α₂)
      (threeWallShellRotation α₀ α₁ α₂)) = α₁ * α₂ + α₀ * α₂ + α₀ * α₁ + 1 :=
  (threeWallShell_face_euler α₀ α₁ α₂ h₀ h₁).1

/-- `Combinatorics.Grid.threeWallShellRotation α₀ α₁ α₂` has rotation genus `0` whenever
`1 ≤ α₀` and `1 ≤ α₁`. -/
theorem rotationGenus_threeWallShellRotation (α₀ α₁ α₂ : ℕ) (h₀ : 1 ≤ α₀) (h₁ : 1 ≤ α₁) :
    SimpleGraph.rotationGenus (threeWallShellGraph α₀ α₁ α₂)
      (threeWallShellRotation α₀ α₁ α₂) = 0 :=
  (threeWallShell_face_euler α₀ α₁ α₂ h₀ h₁).2

/-- Every face of `Combinatorics.Grid.threeWallShellRotation α₀ α₁ α₂` other than the outer
boundary face has degree `4`. -/
theorem rotationFaceDegree_threeWallShellRotation_ne_outer (α₀ α₁ α₂ : ℕ)
    (h₀ : 1 ≤ α₀) (h₁ : 1 ≤ α₁)
    {f : SimpleGraph.RotationFace (threeWallShellGraph α₀ α₁ α₂)
      (threeWallShellRotation α₀ α₁ α₂)}
    (hf : f ≠ SimpleGraph.rotationFaceOf (threeWallShellGraph α₀ α₁ α₂)
      (threeWallShellRotation α₀ α₁ α₂) (threeWallShellOuterDart α₀ α₁ α₂ h₁)) :
    SimpleGraph.rotationFaceDegree (threeWallShellGraph α₀ α₁ α₂)
      (threeWallShellRotation α₀ α₁ α₂) f = 4 := by
  have hbij : Function.Bijective (shellFaceEmbed α₀ α₁ α₂ h₁) := by
    refine (Fintype.bijective_iff_injective_and_card _).mpr
      ⟨shellFaceEmbed_inj α₀ α₁ α₂ h₀ h₁, ?_⟩
    rw [card_rotationFace_threeWallShellRotation α₀ α₁ α₂ h₀ h₁]
    simp [Fintype.card_option, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]; ring
  obtain ⟨x, rfl⟩ := hbij.2 f
  rcases x with _ | (⟨q, r⟩ | ⟨p, r⟩ | ⟨p, q⟩)
  · exact absurd rfl hf
  · exact rotationFaceDegree_threeWallShellWall0Dart α₀ α₁ α₂ q r
  · exact rotationFaceDegree_threeWallShellWall1Dart α₀ α₁ α₂ p r
  · exact rotationFaceDegree_threeWallShellWall2Dart α₀ α₁ α₂ p q

/-- The outer boundary face of `Combinatorics.Grid.threeWallShellRotation α₀ α₁ α₂` has degree
`2 * α₀ + 2 * α₁ + 2 * α₂`. -/
theorem rotationFaceDegree_threeWallShellOuterDart (α₀ α₁ α₂ : ℕ) (h₀ : 1 ≤ α₀) (h₁ : 1 ≤ α₁) :
    SimpleGraph.rotationFaceDegree (threeWallShellGraph α₀ α₁ α₂)
      (threeWallShellRotation α₀ α₁ α₂)
      (SimpleGraph.rotationFaceOf (threeWallShellGraph α₀ α₁ α₂)
        (threeWallShellRotation α₀ α₁ α₂) (threeWallShellOuterDart α₀ α₁ α₂ h₁)) =
      2 * α₀ + 2 * α₁ + 2 * α₂ := by
  let G := threeWallShellGraph α₀ α₁ α₂; let ρ := threeWallShellRotation α₀ α₁ α₂
  let f₀ := rotationFaceOf G ρ (threeWallShellOuterDart α₀ α₁ α₂ h₁)
  have hsum := sum_rotationFaceDegree_eq_two_mul_card_edges G ρ
  rw [← Finset.add_sum_erase Finset.univ (rotationFaceDegree G ρ) (Finset.mem_univ f₀)] at hsum
  have hother : ∑ f ∈ Finset.univ.erase f₀, rotationFaceDegree G ρ f =
      (Fintype.card (RotationFace G ρ) - 1) * 4 := by
    calc ∑ f ∈ Finset.univ.erase f₀, rotationFaceDegree G ρ f
        = ∑ _f ∈ Finset.univ.erase f₀, (4 : ℕ) :=
          Finset.sum_congr rfl fun f hf ↦
            rotationFaceDegree_threeWallShellRotation_ne_outer α₀ α₁ α₂ h₀ h₁
              (Finset.ne_of_mem_erase hf)
      _ = (Finset.univ.erase f₀).card * 4 := by
          rw [Finset.sum_const, smul_eq_mul]
      _ = (Fintype.card (RotationFace G ρ) - 1) * 4 := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ f₀), Finset.card_univ]
  rw [hother] at hsum
  dsimp only [G, ρ] at hsum
  rw [card_rotationFace_threeWallShellRotation α₀ α₁ α₂ h₀ h₁,
    card_edgeFinset_threeWallShellGraph α₀ α₁ α₂] at hsum
  have hF : (α₁ * α₂ + α₀ * α₂ + α₀ * α₁ + 1 - 1) * 4 =
      4 * (α₁ * α₂ + α₀ * α₂ + α₀ * α₁) := by simp [Nat.mul_comm]
  rw [hF] at hsum; linarith

end ShellFaces

end Combinatorics.Grid
