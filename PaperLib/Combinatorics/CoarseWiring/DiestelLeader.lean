module

public import PaperLib.Combinatorics.CoarseWiring.Basic
public import PaperLib.GroupTheory.Geometric.WreathProduct.Basic
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Cayley
public import Mathlib.Data.Finsupp.Basic
public import Mathlib.Data.ZMod.Defs

import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Lamplighter Group, Cayley Graphs, and the Diestel--Leader Graph $\mathrm{DL}(2, 2)$

This module develops the geometric-combinatorial theory of the lamplighter group
$\mathbb{Z}_2 \wr \mathbb{Z}$, its canonical 3-regular standard and 4-regular switch-move Cayley
graphs, the infinite 3-regular horocyclic binary tree, the Diestel--Leader graph
$\mathrm{DL}(2, 2)$, and Woess's graph isomorphism between the switch-move Cayley graph and
$\mathrm{DL}(2, 2)$ (together with the resulting $(2, 0)$-bi-Lipschitz quasi-isometry with the
standard Cayley graph).

## Main declarations

- `SimpleGraph.LamplighterGroup`: canonical restricted wreath product
  `StandardRestrictedWreathProduct (Multiplicative (ZMod 2)) (Multiplicative ℤ)`.
- `SimpleGraph.lamplighterStandardGenSet`, `SimpleGraph.lamplighterStandardCayleyGraph`,
  `SimpleGraph.lamplighterSwitchMoveGenSet`, `SimpleGraph.lamplighterSwitchMoveCayleyGraph`:
  the 3-regular standard and 4-regular switch-move Cayley graphs of $\mathbb{Z}_2 \wr \mathbb{Z}$,
  with connectedness, exact degree bounds (`HasMaxDegreeLE 3` and `HasMaxDegreeLE 4`), and
  explicit bi-Lipschitz quasi-isometry between them.
- `SimpleGraph.HorocyclicBinaryTree`, `SimpleGraph.horocyclicBinaryTreeGraph`: the 3-regular
  horocyclic binary tree with integer height, proved to be a 3-regular infinite tree (`IsTree`).
- `SimpleGraph.DiestelLeaderTwoVert`, `SimpleGraph.diestelLeaderTwo`: the Diestel--Leader graph
  $\mathrm{DL}(2, 2)$, proved to be 4-regular and connected.
- `SimpleGraph.lamplighterSwitchMoveIsoDiestelLeaderTwo`,
  `SimpleGraph.isQuasiIsometric_lamplighterStandard_switchMove`,
  `SimpleGraph.isQuasiIsometric_lamplighterStandard_diestelLeaderTwo`: Woess's graph isomorphism
  and the bi-Lipschitz quasi-isometry between the standard lamplighter Cayley graph and
  $\mathrm{DL}(2, 2)$.
-/

@[expose] public section

open Set
open scoped Pointwise

namespace SimpleGraph

/-! ### 1. Canonical Lamplighter Group and Cayley Graphs -/

/-- The canonical lamplighter group $\mathbb{Z}_2 \wr \mathbb{Z} =
(\bigoplus_{\mathbb{Z}} \mathbb{Z}_2) \rtimes \mathbb{Z}$, realized as a standard restricted
wreath product. -/
abbrev LamplighterGroup :=
  StandardRestrictedWreathProduct (Multiplicative (ZMod 2)) (Multiplicative ℤ)

private abbrev lampOne : Multiplicative (ZMod 2) := Multiplicative.ofAdd (1 : ZMod 2)

private lemma zmod2_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x; · exact Or.inl rfl
  · exact Or.inr rfl

private lemma mult_zmod2_eq_one_or_lampOne (a : Multiplicative (ZMod 2)) :
    a = 1 ∨ a = lampOne := by
  rcases zmod2_eq_zero_or_one (Multiplicative.toAdd a) with h | h
  · left; simpa using congrArg Multiplicative.ofAdd h
  · right; simpa using congrArg Multiplicative.ofAdd h

private lemma lampOne_ne_one : lampOne ≠ (1 : Multiplicative (ZMod 2)) := by decide

private lemma lampOne_mul_self : lampOne * lampOne = 1 := by
  change Multiplicative.ofAdd ((1 : ZMod 2) + 1) = Multiplicative.ofAdd 0; decide

private lemma lampOne_inv : lampOne⁻¹ = lampOne := inv_eq_iff_mul_eq_one.mpr lampOne_mul_self

/-- Generator flipping the lamp at the current cursor position: $(\delta_0, 0)$. -/
noncomputable def lamplighterSwitch : LamplighterGroup :=
  RestrictedWreathProduct.single (1 : Multiplicative ℤ) (Multiplicative.ofAdd (1 : ZMod 2))

/-- Generator advancing the cursor by $+1$: $(0, 1)$. -/
def lamplighterStepPos : LamplighterGroup := SemidirectProduct.inr (Multiplicative.ofAdd (1 : ℤ))

/-- Generator retreating the cursor by $-1$: $(0, -1)$. -/
def lamplighterStepNeg : LamplighterGroup := SemidirectProduct.inr (Multiplicative.ofAdd (-1 : ℤ))

/-- Generator flipping the lamp at $0$ and then advancing the cursor by $+1$: $(\delta_0, 1)$. -/
noncomputable def lamplighterSwitchStepPos : LamplighterGroup :=
  lamplighterSwitch * lamplighterStepPos

/-- Generator retreating the cursor by $-1$ and then flipping the lamp: $(\delta_{-1}, -1)$. -/
noncomputable def lamplighterStepNegSwitch : LamplighterGroup :=
  lamplighterStepNeg * lamplighterSwitch

/-- `lamplighterSwitch` is an involution. -/
lemma lamplighterSwitch_inv : lamplighterSwitch⁻¹ = lamplighterSwitch := by
  rw [lamplighterSwitch, ← map_inv, lampOne_inv]

/-- Inverse of `lamplighterStepPos` is `lamplighterStepNeg`. -/
lemma lamplighterStepPos_inv : lamplighterStepPos⁻¹ = lamplighterStepNeg := by
  rw [lamplighterStepPos, lamplighterStepNeg, ← map_inv]; rfl

/-- Inverse of `lamplighterSwitchStepPos` is `lamplighterStepNegSwitch`. -/
lemma lamplighterSwitchStepPos_inv :
    lamplighterSwitchStepPos⁻¹ = lamplighterStepNegSwitch := by
  rw [lamplighterSwitchStepPos, lamplighterStepNegSwitch, mul_inv_rev,
    lamplighterStepPos_inv, lamplighterSwitch_inv]

/-- Definitional unfolding of `SimpleGraph.lamplighterSwitchStepPos`. -/
lemma lamplighterSwitchStepPos_def :
    lamplighterSwitchStepPos = lamplighterSwitch * lamplighterStepPos := rfl

/-- Definitional unfolding of `SimpleGraph.lamplighterStepNegSwitch`. -/
lemma lamplighterStepNegSwitch_def :
    lamplighterStepNegSwitch = lamplighterStepNeg * lamplighterSwitch := rfl

/-- Lamp component of `SimpleGraph.lamplighterSwitch`. -/
@[simp] lemma lamplighterSwitch_left :
    lamplighterSwitch.left =
      RestrictedBase.single (1 : Multiplicative ℤ) (Multiplicative.ofAdd (1 : ZMod 2)) := by
  simp [lamplighterSwitch]

/-- Cursor component of `SimpleGraph.lamplighterSwitch`. -/
@[simp] lemma lamplighterSwitch_right : lamplighterSwitch.right = 1 := by
  simp [lamplighterSwitch]

/-- Lamp component of `SimpleGraph.lamplighterStepPos`. -/
@[simp] lemma lamplighterStepPos_left : lamplighterStepPos.left = 1 := rfl

/-- Cursor component of `SimpleGraph.lamplighterStepPos`. -/
@[simp] lemma lamplighterStepPos_right :
    lamplighterStepPos.right = Multiplicative.ofAdd (1 : ℤ) := rfl

/-- Lamp component of `SimpleGraph.lamplighterStepNeg`. -/
@[simp] lemma lamplighterStepNeg_left : lamplighterStepNeg.left = 1 := rfl

/-- Cursor component of `SimpleGraph.lamplighterStepNeg`. -/
@[simp] lemma lamplighterStepNeg_right :
    lamplighterStepNeg.right = Multiplicative.ofAdd (-1 : ℤ) := rfl

/-- The standard 3-element symmetric generating set
$\{(\delta_0, 0), (0, 1), (0, -1)\}$ of `LamplighterGroup`. -/
noncomputable def lamplighterStandardGenSet : Set LamplighterGroup :=
  {lamplighterSwitch, lamplighterStepPos, lamplighterStepNeg}

/-- Definitional unfolding of `SimpleGraph.lamplighterStandardGenSet`. -/
lemma lamplighterStandardGenSet_def :
    lamplighterStandardGenSet = {lamplighterSwitch, lamplighterStepPos, lamplighterStepNeg} := rfl

/-- Membership characterization for `SimpleGraph.lamplighterStandardGenSet`. -/
@[simp, grind =] lemma mem_lamplighterStandardGenSet {g : LamplighterGroup} :
    g ∈ lamplighterStandardGenSet ↔
      g = lamplighterSwitch ∨ g = lamplighterStepPos ∨ g = lamplighterStepNeg := Iff.rfl

/-- Symmetry of `SimpleGraph.lamplighterStandardGenSet`. -/
lemma inv_lamplighterStandardGenSet :
    lamplighterStandardGenSet⁻¹ = lamplighterStandardGenSet := by
  have hneg : lamplighterStepNeg⁻¹ = lamplighterStepPos := by rw [← lamplighterStepPos_inv, inv_inv]
  ext g; simp only [Set.mem_inv, mem_lamplighterStandardGenSet]
  constructor <;> rintro (h | h | h)
  · left; rw [← inv_inv g, h, lamplighterSwitch_inv]
  · right; right; rw [← inv_inv g, h, lamplighterStepPos_inv]
  · right; left; rw [← inv_inv g, h, hneg]
  · left; rw [h, lamplighterSwitch_inv]
  · right; right; rw [h, lamplighterStepPos_inv]
  · right; left; rw [h, hneg]

/-- The standard 3-regular Cayley graph $Y_{\mathrm{LL}}$ of $\mathbb{Z}_2 \wr \mathbb{Z}$
with respect to $\{(\delta_0, 0), (0, 1), (0, -1)\}$. -/
noncomputable def lamplighterStandardCayleyGraph : SimpleGraph LamplighterGroup :=
  mulCayley lamplighterStandardGenSet

/-- Definitional unfolding of `SimpleGraph.lamplighterStandardCayleyGraph`. -/
lemma lamplighterStandardCayleyGraph_def :
    lamplighterStandardCayleyGraph = mulCayley lamplighterStandardGenSet := rfl

/-- Adjacency characterization in `SimpleGraph.lamplighterStandardCayleyGraph`. -/
@[simp, grind =] lemma lamplighterStandardCayleyGraph_adj (u v : LamplighterGroup) :
    lamplighterStandardCayleyGraph.Adj u v ↔ u⁻¹ * v ∈ lamplighterStandardGenSet := by
  rw [lamplighterStandardCayleyGraph_def, mulCayley_adj]
  constructor
  · rintro ⟨_, h | h⟩; · exact h
    · have hinv : (v⁻¹ * u)⁻¹ ∈ lamplighterStandardGenSet⁻¹ := Set.inv_mem_inv.mpr h
      rwa [mul_inv_rev, inv_inv, inv_lamplighterStandardGenSet] at hinv
  · refine fun h ↦ ⟨fun heq ↦ ?_, Or.inl h⟩
    subst heq; rw [inv_mul_cancel] at h
    rcases mem_lamplighterStandardGenSet.mp h with h1 | h2 | h3
    · exact lampOne_ne_one (RestrictedWreathProduct.single_eq_one_iff.mp h1.symm)
    · simpa [lamplighterStepPos] using
        congrArg (Multiplicative.toAdd ∘ SemidirectProduct.right) h2.symm
    · simpa [lamplighterStepNeg] using
        congrArg (Multiplicative.toAdd ∘ SemidirectProduct.right) h3.symm

/-- The 4-element symmetric switch-and-move generating set
$\{(0, 1), (\delta_0, 1), (0, -1), (\delta_{-1}, -1)\}$ of `LamplighterGroup`. -/
noncomputable def lamplighterSwitchMoveGenSet : Set LamplighterGroup :=
  {lamplighterStepPos, lamplighterSwitchStepPos, lamplighterStepNeg, lamplighterStepNegSwitch}

/-- Definitional unfolding of `SimpleGraph.lamplighterSwitchMoveGenSet`. -/
lemma lamplighterSwitchMoveGenSet_def :
    lamplighterSwitchMoveGenSet =
      {lamplighterStepPos, lamplighterSwitchStepPos,
        lamplighterStepNeg, lamplighterStepNegSwitch} := rfl

/-- Membership characterization for `SimpleGraph.lamplighterSwitchMoveGenSet`. -/
@[simp, grind =] lemma mem_lamplighterSwitchMoveGenSet {g : LamplighterGroup} :
    g ∈ lamplighterSwitchMoveGenSet ↔
      g = lamplighterStepPos ∨ g = lamplighterSwitchStepPos ∨
        g = lamplighterStepNeg ∨ g = lamplighterStepNegSwitch := Iff.rfl

/-- Symmetry of `SimpleGraph.lamplighterSwitchMoveGenSet`. -/
lemma inv_lamplighterSwitchMoveGenSet :
    lamplighterSwitchMoveGenSet⁻¹ = lamplighterSwitchMoveGenSet := by
  have hneg : lamplighterStepNeg⁻¹ = lamplighterStepPos := by rw [← lamplighterStepPos_inv, inv_inv]
  have hns : lamplighterStepNegSwitch⁻¹ = lamplighterSwitchStepPos := by
    rw [← lamplighterSwitchStepPos_inv, inv_inv]
  ext g; simp only [Set.mem_inv, mem_lamplighterSwitchMoveGenSet]
  constructor <;> rintro (h | h | h | h)
  · right; right; left; rw [← inv_inv g, h, lamplighterStepPos_inv]
  · right; right; right; rw [← inv_inv g, h, lamplighterSwitchStepPos_inv]
  · left; rw [← inv_inv g, h, hneg]
  · right; left; rw [← inv_inv g, h, hns]
  · right; right; left; rw [h, lamplighterStepPos_inv]
  · right; right; right; rw [h, lamplighterSwitchStepPos_inv]
  · left; rw [h, hneg]
  · right; left; rw [h, hns]

/-- The 4-regular switch-and-move Cayley graph of $\mathbb{Z}_2 \wr \mathbb{Z}$, isomorphic to
the Diestel--Leader graph $\mathrm{DL}(2, 2)$. -/
noncomputable def lamplighterSwitchMoveCayleyGraph : SimpleGraph LamplighterGroup :=
  mulCayley lamplighterSwitchMoveGenSet

/-- Definitional unfolding of `SimpleGraph.lamplighterSwitchMoveCayleyGraph`. -/
lemma lamplighterSwitchMoveCayleyGraph_def :
    lamplighterSwitchMoveCayleyGraph = mulCayley lamplighterSwitchMoveGenSet := rfl

/-- Adjacency characterization in `SimpleGraph.lamplighterSwitchMoveCayleyGraph`. -/
@[simp, grind =] lemma lamplighterSwitchMoveCayleyGraph_adj (u v : LamplighterGroup) :
    lamplighterSwitchMoveCayleyGraph.Adj u v ↔ u⁻¹ * v ∈ lamplighterSwitchMoveGenSet := by
  rw [lamplighterSwitchMoveCayleyGraph_def, mulCayley_adj]
  constructor
  · rintro ⟨_, h | h⟩; · exact h
    · have hinv : (v⁻¹ * u)⁻¹ ∈ lamplighterSwitchMoveGenSet⁻¹ := Set.inv_mem_inv.mpr h
      rwa [mul_inv_rev, inv_inv, inv_lamplighterSwitchMoveGenSet] at hinv
  · refine fun h ↦ ⟨fun heq ↦ ?_, Or.inl h⟩
    subst heq; rw [inv_mul_cancel] at h
    rcases mem_lamplighterSwitchMoveGenSet.mp h with h1 | h2 | h3 | h4 <;>
    · have := congrArg (Multiplicative.toAdd ∘ SemidirectProduct.right) (Eq.symm ‹_›)
      simp [lamplighterStepPos, lamplighterSwitchStepPos, lamplighterStepNeg,
        lamplighterStepNegSwitch, lamplighterSwitch] at this

private lemma mul_adj_std {g s : LamplighterGroup} (hs : s ∈ lamplighterStandardGenSet) :
    lamplighterStandardCayleyGraph.Adj g (g * s) := by
  rw [lamplighterStandardCayleyGraph_adj, inv_mul_cancel_left]; exact hs

private lemma mul_adj_swm {g s : LamplighterGroup} (hs : s ∈ lamplighterSwitchMoveGenSet) :
    lamplighterSwitchMoveCayleyGraph.Adj g (g * s) := by
  rw [lamplighterSwitchMoveCayleyGraph_adj, inv_mul_cancel_left]; exact hs

/-- The standard lamplighter Cayley graph is connected. -/
theorem connected_lamplighterStandardCayleyGraph : lamplighterStandardCayleyGraph.Connected := by
  classical
  have hinr : ∀ (g : LamplighterGroup) (z : Multiplicative ℤ),
      lamplighterStandardCayleyGraph.Reachable g (g * SemidirectProduct.inr z) := by
    intro g z
    have hnat : ∀ (sgn : ℤ), (sgn = 1 ∨ sgn = -1) → ∀ n : ℕ,
        lamplighterStandardCayleyGraph.Reachable g
          (g * SemidirectProduct.inr (Multiplicative.ofAdd (sgn * n))) := by
      intro sgn hsgn n; induction n with
      | zero => simp
      | succ n ih =>
        have heq : g * SemidirectProduct.inr (Multiplicative.ofAdd (sgn * (n + 1 : ℕ))) =
            g * SemidirectProduct.inr (Multiplicative.ofAdd (sgn * n)) *
              SemidirectProduct.inr (Multiplicative.ofAdd sgn) := by
          rw [mul_assoc, ← map_mul, ← ofAdd_add]; congr 3; push_cast; ring
        have hmem : SemidirectProduct.inr (Multiplicative.ofAdd sgn) ∈
            lamplighterStandardGenSet := by
          rcases hsgn with rfl | rfl; · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr rfl)
        exact ih.trans (heq ▸ (mul_adj_std hmem).reachable)
    rcases Int.eq_nat_or_neg (Multiplicative.toAdd z) with ⟨n, hn | hn⟩
    · exact (Multiplicative.toAdd.injective (by simpa using hn) :
        z = Multiplicative.ofAdd (1 * (n : ℤ))) ▸ hnat 1 (Or.inl rfl) n
    · exact (Multiplicative.toAdd.injective (by simpa using hn) :
        z = Multiplicative.ofAdd ((-1) * (n : ℤ))) ▸ hnat (-1) (Or.inr rfl) n
  have hsingle : ∀ (g : LamplighterGroup) (z : Multiplicative ℤ) (a : Multiplicative (ZMod 2)),
      lamplighterStandardCayleyGraph.Reachable g (g * RestrictedWreathProduct.single z a) := by
    intro g z a; rcases mult_zmod2_eq_one_or_lampOne a with rfl | rfl; · simp
    · have hconj : RestrictedWreathProduct.single (Γ := Multiplicative ℤ) z lampOne =
          SemidirectProduct.inr z * lamplighterSwitch * (SemidirectProduct.inr z)⁻¹ := by
        rw [lamplighterSwitch, RestrictedWreathProduct.inr_conj_single]; simp
      have heq : g * SemidirectProduct.inr z * lamplighterSwitch * SemidirectProduct.inr z⁻¹ =
          g * RestrictedWreathProduct.single z lampOne := by rw [hconj, map_inv]; group
      exact ((hinr g z).trans (mul_adj_std (Or.inl rfl)).reachable).trans (heq ▸ hinr _ z⁻¹)
  refine ⟨fun u v ↦ ?_⟩
  suffices h : ∀ w : LamplighterGroup, lamplighterStandardCayleyGraph.Reachable 1 w from
    (h u).symm.trans (h v)
  intro w
  rw [← SemidirectProduct.inl_left_mul_inr_right w,
    ← RestrictedBase.noncommProd_support_single w.left]
  have hbase : ∀ (S : Finset (Multiplicative ℤ)) (f : Multiplicative ℤ → Multiplicative (ZMod 2)),
      lamplighterStandardCayleyGraph.Reachable 1
        (SemidirectProduct.inl (S.noncommProd (fun i ↦ RestrictedBase.single i (f i))
          (RestrictedBase.pairwise_commute_single S f))) := by
    intro S f; induction S using Finset.induction with
    | empty => simp
    | insert a s has ih =>
      have hcomm : Commute (RestrictedBase.single a (f a))
          (s.noncommProd (fun i ↦ RestrictedBase.single i (f i))
            (RestrictedBase.pairwise_commute_single s f)) :=
        Finset.noncommProd_commute s _ _ _ fun x hx ↦
          RestrictedBase.commute_single_of_ne (fun h : a = x ↦ has (h ▸ hx)) _ _
      have heq : (SemidirectProduct.inl ((insert a s).noncommProd
            (fun i ↦ RestrictedBase.single i (f i))
            (RestrictedBase.pairwise_commute_single (insert a s) f)) : LamplighterGroup) =
          SemidirectProduct.inl (s.noncommProd (fun i ↦ RestrictedBase.single i (f i))
            (RestrictedBase.pairwise_commute_single s f)) *
            RestrictedWreathProduct.single a (f a) := by
        rw [Finset.noncommProd_insert_of_notMem _ _ _ _ has, hcomm.eq, map_mul,
          RestrictedWreathProduct.single_def, MonoidHom.comp_apply]
      exact heq ▸ ih.trans (hsingle _ a (f a))
  exact (hbase w.left.support _).trans (hinr _ w.right)

/-- `Fact` instance providing connectedness of `lamplighterStandardCayleyGraph`. -/
instance instFactConnectedLamplighterStandard :
    Fact lamplighterStandardCayleyGraph.Connected := ⟨connected_lamplighterStandardCayleyGraph⟩

private lemma switchMove_dist_le_two_of_standard_adj {u v : LamplighterGroup}
    (h : lamplighterStandardCayleyGraph.Adj u v) :
    lamplighterSwitchMoveCayleyGraph.Reachable u v ∧
      lamplighterSwitchMoveCayleyGraph.dist u v ≤ 2 := by
  have hv : v = u * (u⁻¹ * v) := by group
  rw [hv]
  rcases mem_lamplighterStandardGenSet.mp ((lamplighterStandardCayleyGraph_adj u v).mp h) with
    hs | hs | hs <;> rw [hs]
  · have h1 := mul_adj_swm (g := u) (Or.inr (Or.inl rfl))
    have heq : u * lamplighterSwitch = (u * lamplighterSwitchStepPos) * lamplighterStepNeg := by
      rw [lamplighterSwitchStepPos, mul_assoc, mul_assoc, ← lamplighterStepPos_inv,
        mul_inv_cancel, mul_one]
    let w : lamplighterSwitchMoveCayleyGraph.Walk u (u * lamplighterSwitch) :=
      Walk.cons h1 (Walk.cons (heq ▸ mul_adj_swm (Or.inr (Or.inr (Or.inl rfl)))) .nil)
    exact ⟨⟨w⟩, (dist_le w).trans_eq rfl⟩
  · have h1 := mul_adj_swm (g := u) (Or.inl rfl)
    exact ⟨h1.reachable, (dist_eq_one_iff_adj.mpr h1).le.trans (by decide)⟩
  · have h1 := mul_adj_swm (g := u) (Or.inr (Or.inr (Or.inl rfl)))
    exact ⟨h1.reachable, (dist_eq_one_iff_adj.mpr h1).le.trans (by decide)⟩

private lemma standard_dist_le_two_of_switchMove_adj {u v : LamplighterGroup}
    (h : lamplighterSwitchMoveCayleyGraph.Adj u v) :
    lamplighterStandardCayleyGraph.dist u v ≤ 2 := by
  have hv : v = u * (u⁻¹ * v) := by group
  rw [hv]
  rcases mem_lamplighterSwitchMoveGenSet.mp ((lamplighterSwitchMoveCayleyGraph_adj u v).mp h) with
    hs | hs | hs | hs <;> rw [hs]
  · exact (dist_eq_one_iff_adj.mpr (mul_adj_std (g := u) (Or.inr (Or.inl rfl)))).le.trans
      (by decide)
  · rw [lamplighterSwitchStepPos, ← mul_assoc]
    exact (dist_le (Walk.cons (mul_adj_std (Or.inl rfl))
      (Walk.cons (mul_adj_std (Or.inr (Or.inl rfl))) .nil))).trans_eq rfl
  · exact (dist_eq_one_iff_adj.mpr (mul_adj_std (g := u) (Or.inr (Or.inr rfl)))).le.trans
      (by decide)
  · rw [lamplighterStepNegSwitch, ← mul_assoc]
    exact (dist_le (Walk.cons (mul_adj_std (Or.inr (Or.inr rfl)))
      (Walk.cons (mul_adj_std (Or.inl rfl)) .nil))).trans_eq rfl

/-- The switch-and-move lamplighter Cayley graph is connected. -/
theorem connected_lamplighterSwitchMoveCayleyGraph :
    lamplighterSwitchMoveCayleyGraph.Connected := by
  refine ⟨fun u v ↦ ?_⟩
  obtain ⟨p⟩ := connected_lamplighterStandardCayleyGraph u v
  induction p with
  | nil => exact Reachable.refl _
  | cons hadj _ ih => exact (switchMove_dist_le_two_of_standard_adj hadj).1.trans ih

/-- `Fact` instance providing connectedness of `lamplighterSwitchMoveCayleyGraph`. -/
instance instFactConnectedLamplighterSwitchMove :
    Fact lamplighterSwitchMoveCayleyGraph.Connected := ⟨connected_lamplighterSwitchMoveCayleyGraph⟩

/-- The standard lamplighter Cayley graph has maximum degree at most $3$. -/
theorem hasMaxDegreeLE_lamplighterStandardCayleyGraph :
    lamplighterStandardCayleyGraph.HasMaxDegreeLE 3 := fun u ↦ by
  have hsub : lamplighterStandardCayleyGraph.neighborSet u ⊆
      ({u * lamplighterSwitch, u * lamplighterStepPos, u * lamplighterStepNeg} :
        Set LamplighterGroup) := fun v hv ↦ by
    have hv' : v = u * (u⁻¹ * v) := by group
    rcases mem_lamplighterStandardGenSet.mp ((lamplighterStandardCayleyGraph_adj u v).mp hv) with
      h | h | h
    · left; rw [hv', h]
    · right; left; rw [hv', h]
    · right; right; rw [hv', h]; rfl
  refine (Set.encard_le_encard hsub).trans ?_
  calc _ ≤ ({u * lamplighterStepPos, u * lamplighterStepNeg} : Set LamplighterGroup).encard + 1 :=
        Set.encard_insert_le _ _
    _ ≤ ({u * lamplighterStepNeg} : Set LamplighterGroup).encard + 1 + 1 :=
        add_le_add_left (Set.encard_insert_le _ _) 1
    _ = 3 := by simp; norm_num

/-- The switch-and-move lamplighter Cayley graph has maximum degree at most $4$. -/
theorem hasMaxDegreeLE_lamplighterSwitchMoveCayleyGraph :
    lamplighterSwitchMoveCayleyGraph.HasMaxDegreeLE 4 := fun u ↦ by
  have hsub : lamplighterSwitchMoveCayleyGraph.neighborSet u ⊆
      ({u * lamplighterStepPos, u * lamplighterSwitchStepPos,
        u * lamplighterStepNeg, u * lamplighterStepNegSwitch} : Set LamplighterGroup) :=
    fun v hv ↦ by
      have hv' : v = u * (u⁻¹ * v) := by group
      rcases mem_lamplighterSwitchMoveGenSet.mp
          ((lamplighterSwitchMoveCayleyGraph_adj u v).mp hv) with h | h | h | h
      · left; rw [hv', h]
      · right; left; rw [hv', h]
      · right; right; left; rw [hv', h]
      · right; right; right; rw [hv', h]; rfl
  refine (Set.encard_le_encard hsub).trans ?_
  calc _ ≤ ({u * lamplighterSwitchStepPos, u * lamplighterStepNeg,
          u * lamplighterStepNegSwitch} : Set LamplighterGroup).encard + 1 :=
        Set.encard_insert_le _ _
    _ ≤ ({u * lamplighterStepNeg, u * lamplighterStepNegSwitch} :
          Set LamplighterGroup).encard + 1 + 1 := add_le_add_left (Set.encard_insert_le _ _) 1
    _ ≤ ({u * lamplighterStepNegSwitch} : Set LamplighterGroup).encard + 1 + 1 + 1 :=
        add_le_add_left (add_le_add_left (Set.encard_insert_le _ _) 1) 1
    _ = 4 := by simp; norm_num

private lemma dist_le_two_mul_of_adj {G₁ G₂ : SimpleGraph LamplighterGroup}
    (hG₁ : G₁.Connected) (hG₂ : G₂.Connected)
    (hadj : ∀ {a b}, G₁.Adj a b → G₂.dist a b ≤ 2) (u v : LamplighterGroup) :
    G₂.dist u v ≤ 2 * G₁.dist u v := by
  obtain ⟨p, hp⟩ := hG₁.exists_walk_length_eq_dist u v
  rw [← hp]; clear hp; induction p with
  | nil => simp
  | @cons a b c h _ ih =>
    have h1 := hadj h; have htri := hG₂.dist_triangle (u := a) (v := b) (w := c)
    rw [Walk.length_cons]; omega

/-- The identity bijection on $\mathbb{Z}_2 \wr \mathbb{Z}$ is a $(2, 0)$-quasi-isometry
between the standard and switch-move Cayley graphs. -/
theorem isQuasiIsometry_lamplighterStandard_switchMove :
    Metric.IsQuasiIsometry 2 0
      (fun x : lamplighterStandardCayleyGraph.WithGraphDist ↦
        WithGraphDist.ofVert (Γ := lamplighterSwitchMoveCayleyGraph) x.toVert) := by
  refine Metric.isQuasiIsometry_iff.mpr ⟨Metric.isQuasiIsometricEmbedding_iff.mpr
    ⟨by norm_num, le_rfl, fun x y ↦ ?_⟩, fun y ↦ ⟨.ofVert y.toVert, by simp⟩⟩
  simp only [dist_withGraphDist, realDist_def, sub_zero, add_zero]
  have h1 : (lamplighterStandardCayleyGraph.dist x.toVert y.toVert : ℝ) ≤
      2 * (lamplighterSwitchMoveCayleyGraph.dist x.toVert y.toVert : ℝ) := by
    exact_mod_cast dist_le_two_mul_of_adj connected_lamplighterSwitchMoveCayleyGraph
      connected_lamplighterStandardCayleyGraph standard_dist_le_two_of_switchMove_adj
      x.toVert y.toVert
  have h2 : (lamplighterSwitchMoveCayleyGraph.dist x.toVert y.toVert : ℝ) ≤
      2 * (lamplighterStandardCayleyGraph.dist x.toVert y.toVert : ℝ) := by
    exact_mod_cast dist_le_two_mul_of_adj connected_lamplighterStandardCayleyGraph
      connected_lamplighterSwitchMoveCayleyGraph
      (fun h ↦ (switchMove_dist_le_two_of_standard_adj h).2) x.toVert y.toVert
  constructor <;> linarith

/-- The standard and switch-move Cayley graphs of $\mathbb{Z}_2 \wr \mathbb{Z}$ are
quasi-isometric. -/
theorem isQuasiIsometric_lamplighterStandard_switchMove :
    Metric.IsQuasiIsometric lamplighterStandardCayleyGraph.WithGraphDist
      lamplighterSwitchMoveCayleyGraph.WithGraphDist :=
  isQuasiIsometry_lamplighterStandard_switchMove.isQuasiIsometric

/-! ### 2. Horocyclic Binary Tree, Diestel--Leader Graph $\mathrm{DL}(2, 2)$, and Woess's Theorem -/

/-- Shift down a finitely supported binary sequence $\mathbb{N} \to_0 \mathbb{Z}_2$ by dropping
coordinate $0$: `(shiftDown f) n = f (n + 1)`. -/
noncomputable def shiftDown (f : ℕ →₀ ZMod 2) : ℕ →₀ ZMod 2 :=
  Finsupp.comapDomain Nat.succ f Nat.succ_injective.injOn

/-- Coordinate evaluation of `SimpleGraph.shiftDown`. -/
@[simp, grind =] lemma shiftDown_apply (f : ℕ →₀ ZMod 2) (n : ℕ) : shiftDown f n = f (n + 1) :=
  Finsupp.comapDomain_apply Nat.succ f Nat.succ_injective.injOn n

/-- Prepend a bit $b \in \mathbb{Z}_2$ at coordinate $0$ of $f : \mathbb{N} \to_0 \mathbb{Z}_2$. -/
noncomputable def consBit (b : ZMod 2) (f : ℕ →₀ ZMod 2) : ℕ →₀ ZMod 2 :=
  Finsupp.single 0 b + Finsupp.mapDomain Nat.succ f

/-- Evaluation of `SimpleGraph.consBit` at coordinate $0$. -/
@[simp, grind =] lemma consBit_zero (b : ZMod 2) (f : ℕ →₀ ZMod 2) : consBit b f 0 = b := by
  simp [consBit, Finsupp.mapDomain_of_notMem_range]

/-- Evaluation of `SimpleGraph.consBit` at coordinate $n + 1$. -/
@[simp, grind =] lemma consBit_succ (b : ZMod 2) (f : ℕ →₀ ZMod 2) (n : ℕ) :
    consBit b f (n + 1) = f n := by
  simp [consBit, Finsupp.mapDomain_apply_of_injective Nat.succ_injective]

/-- `shiftDown` is left-inverse to `consBit b`. -/
@[simp, grind =] lemma shiftDown_consBit (b : ZMod 2) (f : ℕ →₀ ZMod 2) :
    shiftDown (consBit b f) = f := by ext n; simp

/-- Reconstructing `f` from `f 0` and `shiftDown f`. -/
@[simp, grind =] lemma consBit_zero_shiftDown (f : ℕ →₀ ZMod 2) :
    consBit (f 0) (shiftDown f) = f := by ext n; cases n <;> simp

/-- Vertex type of the infinite $3$-regular horocyclic binary tree: a pair $(k, f)$ of an integer
horocyclic height $k \in \mathbb{Z}$ and a finitely supported binary tail
$f : \mathbb{N} \to_0 \mathbb{Z}_2$. -/
abbrev HorocyclicBinaryTree := ℤ × (ℕ →₀ ZMod 2)

/-- The horocyclic height $h(k, f) = k$ of a vertex in `HorocyclicBinaryTree`. -/
def HorocyclicBinaryTree.height (u : HorocyclicBinaryTree) : ℤ := u.1

/-- The unique parent of $(k, f)$ at height $k + 1$: `(k + 1, shiftDown f)`. -/
noncomputable def HorocyclicBinaryTree.parent (u : HorocyclicBinaryTree) : HorocyclicBinaryTree :=
  (u.1 + 1, shiftDown u.2)

/-- The two children of $(k, f)$ at height $k - 1$, indexed by $b \in \mathbb{Z}_2$. -/
noncomputable def HorocyclicBinaryTree.child (u : HorocyclicBinaryTree) (b : ZMod 2) :
    HorocyclicBinaryTree := (u.1 - 1, consBit b u.2)

/-- Height of the parent vertex increases by $1$. -/
@[simp, grind =] lemma HorocyclicBinaryTree.height_parent (u : HorocyclicBinaryTree) :
    u.parent.height = u.height + 1 := rfl

/-- Height of a child vertex decreases by $1$. -/
@[simp, grind =] lemma HorocyclicBinaryTree.height_child (u : HorocyclicBinaryTree) (b : ZMod 2) :
    (u.child b).height = u.height - 1 := rfl

/-- Taking the parent of a child recovers the original vertex. -/
@[simp, grind =] lemma HorocyclicBinaryTree.parent_child (u : HorocyclicBinaryTree) (b : ZMod 2) :
    (u.child b).parent = u := by
  ext <;> simp [HorocyclicBinaryTree.parent, HorocyclicBinaryTree.child]

/-- Characterization of the parent relation in terms of `HorocyclicBinaryTree.child`. -/
lemma HorocyclicBinaryTree.parent_eq_iff (u v : HorocyclicBinaryTree) :
    u.parent = v ↔ u = v.child (u.2 0) := by
  constructor
  · intro h; cases u; cases v; simp only [HorocyclicBinaryTree.parent, Prod.mk.injEq] at h
    ext; · simp [HorocyclicBinaryTree.child]; omega
    · simp [HorocyclicBinaryTree.child, ← h.2]
  · intro h; rw [h, HorocyclicBinaryTree.parent_child]

/-- The $3$-regular horocyclic binary tree graph on `HorocyclicBinaryTree`, where two vertices are
adjacent iff one is the parent of the other. -/
noncomputable def horocyclicBinaryTreeGraph : SimpleGraph HorocyclicBinaryTree where
  Adj u v := u.parent = v ∨ v.parent = u
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ by
    rcases h with h | h <;>
    · have hk := congrArg Prod.fst h; dsimp [HorocyclicBinaryTree.parent] at hk; omega⟩

/-- Adjacency characterization in `SimpleGraph.horocyclicBinaryTreeGraph`. -/
@[simp, grind =] lemma horocyclicBinaryTreeGraph_adj (u v : HorocyclicBinaryTree) :
    horocyclicBinaryTreeGraph.Adj u v ↔ u.parent = v ∨ v.parent = u := Iff.rfl

/-- Every vertex in `horocyclicBinaryTreeGraph` has at most $3$ neighbors (in fact, exactly $3$). -/
theorem hasMaxDegreeLE_horocyclicBinaryTreeGraph :
    horocyclicBinaryTreeGraph.HasMaxDegreeLE 3 := fun u ↦ by
  have hsub : horocyclicBinaryTreeGraph.neighborSet u ⊆
      ({u.parent, u.child 0, u.child 1} : Set HorocyclicBinaryTree) := fun v hv ↦ by
    rcases (horocyclicBinaryTreeGraph_adj u v).mp hv with h | h
    · left; exact h.symm
    · have h' := (HorocyclicBinaryTree.parent_eq_iff v u).mp h
      rcases zmod2_eq_zero_or_one (v.2 0) with hb | hb
      · right; left; rw [h', hb]
      · right; right; rw [h', hb]; rfl
  refine (Set.encard_le_encard hsub).trans ?_
  calc _ ≤ ({u.child 0, u.child 1} : Set HorocyclicBinaryTree).encard + 1 :=
        Set.encard_insert_le _ _
    _ ≤ ({u.child 1} : Set HorocyclicBinaryTree).encard + 1 + 1 :=
        add_le_add_left (Set.encard_insert_le _ _) 1
    _ = 3 := by simp; norm_num

/-- `horocyclicBinaryTreeGraph` is connected. -/
theorem connected_horocyclicBinaryTreeGraph : horocyclicBinaryTreeGraph.Connected := by
  classical
  have hreach : ∀ (u : HorocyclicBinaryTree) (n : ℕ),
      horocyclicBinaryTreeGraph.Reachable u (HorocyclicBinaryTree.parent^[n] u) := by
    intro u n; induction n with
    | zero => exact Reachable.refl u
    | succ n ih => rw [Function.iterate_succ_apply']; exact ih.trans (Adj.reachable (Or.inl rfl))
  have hfst : ∀ (u : HorocyclicBinaryTree) (n : ℕ),
      (HorocyclicBinaryTree.parent^[n] u).1 = u.1 + n := by
    intro u n; induction n with
    | zero => simp
    | succ n ih => rw [Function.iterate_succ_apply']; dsimp [HorocyclicBinaryTree.parent]; omega
  have hsnd : ∀ (u : HorocyclicBinaryTree) (n m : ℕ),
      (HorocyclicBinaryTree.parent^[n] u).2 m = u.2 (m + n) := by
    intro u n; induction n with
    | zero => simp
    | succ n ih =>
      intro m; rw [Function.iterate_succ_apply']; dsimp [HorocyclicBinaryTree.parent]
      rw [shiftDown_apply, ih (m + 1)]; congr 1; omega
  have htail : ∀ f : ℕ →₀ ZMod 2, ∃ N : ℕ, ∀ m, N ≤ m → f m = 0 := fun f ↦
    ⟨f.support.sup id + 1, fun m hm ↦ by
      by_contra hne
      have hle : m ≤ f.support.sup id := Finset.le_sup (f := id) (Finsupp.mem_support_iff.mpr hne)
      omega⟩
  refine ⟨fun u v ↦ ?_⟩
  obtain ⟨Nu, hNu⟩ := htail u.2; obtain ⟨Nv, hNv⟩ := htail v.2
  let M : ℤ := max (u.1 + Nu) (v.1 + Nv)
  let au : ℕ := (M - u.1).toNat; let av : ℕ := (M - v.1).toNat
  have heq : HorocyclicBinaryTree.parent^[au] u = HorocyclicBinaryTree.parent^[av] v := by
    ext; · rw [hfst, hfst]; omega
    · rename_i m; rw [hsnd, hsnd, hNu (m + au) (by omega), hNv (m + av) (by omega)]
  exact (hreach u au).trans (heq ▸ (hreach v av).symm)

/-- `horocyclicBinaryTreeGraph` is acyclic (no simple cycles). -/
theorem isAcyclic_horocyclicBinaryTreeGraph : horocyclicBinaryTreeGraph.IsAcyclic := by
  classical
  intro v c hc
  let S : Finset ℕ := Finset.Icc 1 c.length
  have hc3 : 3 ≤ c.length := hc.three_le_length
  obtain ⟨i, hiS, hmin⟩ := S.exists_min_image (fun j ↦ (c.getVert j).1)
    ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
  have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hiS).1
  have hiL : i ≤ c.length := (Finset.mem_Icc.mp hiS).2
  let u := c.getVert i
  let prevIdx := if i = 1 then c.length else i - 1
  let nextIdx := if i = c.length then 1 else i + 1
  have hprev_mem : prevIdx ∈ S := by dsimp [prevIdx, S]; split_ifs <;> simp <;> omega
  have hnext_mem : nextIdx ∈ S := by dsimp [nextIdx, S]; split_ifs <;> simp <;> omega
  have h0L : c.getVert 0 = c.getVert c.length := c.getVert_zero.trans c.getVert_length.symm
  have hadj_prev : horocyclicBinaryTreeGraph.Adj u (c.getVert prevIdx) := by
    dsimp [u, prevIdx]; split_ifs with h1
    · subst h1; exact (h0L ▸ c.adj_getVert_succ (i := 0) (by omega)).symm
    · have ha := c.adj_getVert_succ (i := i - 1) (by omega)
      rw [show i - 1 + 1 = i by omega] at ha; exact ha.symm
  have hadj_next : horocyclicBinaryTreeGraph.Adj u (c.getVert nextIdx) := by
    dsimp [u, nextIdx]; split_ifs with hL
    · subst hL; exact h0L ▸ c.adj_getVert_succ (i := 0) (by omega)
    · exact c.adj_getVert_succ (by omega)
  have hparent : ∀ w, horocyclicBinaryTreeGraph.Adj u w → u.1 ≤ w.1 → u.parent = w := by
    intro w hadj hge
    rcases (horocyclicBinaryTreeGraph_adj u w).mp hadj with h | h; · exact h
    · have hk := congrArg Prod.fst h; dsimp [HorocyclicBinaryTree.parent] at hk; omega
  have hidx_eq : prevIdx = nextIdx :=
    hc.getVert_injOn (Finset.mem_Icc.mp hprev_mem) (Finset.mem_Icc.mp hnext_mem)
      ((hparent _ hadj_prev (hmin prevIdx hprev_mem)).symm.trans
        (hparent _ hadj_next (hmin nextIdx hnext_mem)))
  dsimp [prevIdx, nextIdx] at hidx_eq; split_ifs at hidx_eq <;> omega

/-- `horocyclicBinaryTreeGraph` is a tree. -/
theorem isTree_horocyclicBinaryTreeGraph : horocyclicBinaryTreeGraph.IsTree :=
  ⟨connected_horocyclicBinaryTreeGraph, isAcyclic_horocyclicBinaryTreeGraph⟩

/-- Vertex type of the Diestel--Leader graph $\mathrm{DL}(2, 2)$: pairs $(u, v)$ in the product
of two horocyclic $3$-regular binary trees whose horocyclic heights sum to $0$. -/
abbrev DiestelLeaderTwoVert :=
  { p : HorocyclicBinaryTree × HorocyclicBinaryTree // p.1.1 + p.2.1 = 0 }

/-- The Diestel--Leader graph $\mathrm{DL}(2, 2)$: vertices $(u, v)$ and $(u', v')$ with
$h(u) + h(v) = 0$ and $h(u') + h(v') = 0$ are adjacent iff $u \sim u'$ and $v \sim v'$ in
`horocyclicBinaryTreeGraph`. -/
noncomputable def diestelLeaderTwo : SimpleGraph DiestelLeaderTwoVert where
  Adj p q :=
    horocyclicBinaryTreeGraph.Adj p.val.1 q.val.1 ∧
      horocyclicBinaryTreeGraph.Adj p.val.2 q.val.2
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun p h ↦ horocyclicBinaryTreeGraph.loopless.irrefl p.val.1 h.1⟩

/-- Adjacency characterization in `SimpleGraph.diestelLeaderTwo`. -/
@[simp, grind =] lemma diestelLeaderTwo_adj (p q : DiestelLeaderTwoVert) :
    diestelLeaderTwo.Adj p q ↔
      horocyclicBinaryTreeGraph.Adj p.val.1 q.val.1 ∧
        horocyclicBinaryTreeGraph.Adj p.val.2 q.val.2 := Iff.rfl

/-- Finiteness of a ray restriction of a finitely supported lamp configuration. -/
lemma finite_ray_tail (f : RestrictedBase (Multiplicative (ZMod 2)) (Multiplicative ℤ))
    (k s : ℤ) (hs : s ≠ 0) :
    (Function.support (fun n : ℕ ↦
      Multiplicative.toAdd ((f : Multiplicative ℤ → Multiplicative (ZMod 2))
        (Multiplicative.ofAdd (k + s * n))))).Finite := by
  have hsub : Function.support (fun n : ℕ ↦
        Multiplicative.toAdd ((f : Multiplicative ℤ → Multiplicative (ZMod 2))
          (Multiplicative.ofAdd (k + s * n)))) ⊆
      (fun n : ℕ ↦ Multiplicative.ofAdd (k + s * (n : ℤ))) ⁻¹'
        Function.mulSupport (f : Multiplicative ℤ → Multiplicative (ZMod 2)) := fun n hn ↦ by
    change (f : Multiplicative ℤ → Multiplicative (ZMod 2)) (Multiplicative.ofAdd (k + s * n)) ≠ 1
    intro h1; apply hn
    change Multiplicative.toAdd
      ((f : Multiplicative ℤ → Multiplicative (ZMod 2)) (Multiplicative.ofAdd (k + s * n))) = 0
    rw [h1]; rfl
  have hinj : Function.Injective (fun n : ℕ ↦ Multiplicative.ofAdd (k + s * (n : ℤ))) := by
    intro a b hab; have h := Multiplicative.ofAdd.injective hab
    exact Int.ofNat.inj (mul_left_cancel₀ hs (by omega : s * (a : ℤ) = s * (b : ℤ)))
  exact ((RestrictedBase.mulSupport_finite f).preimage hinj.injOn).subset hsub

/-- Forward map of Woess's bijection $\Theta : \mathbb{Z}_2 \wr \mathbb{Z} \to V(\mathrm{DL}(2,2))$.
-/
noncomputable def woessToDL (w : LamplighterGroup) : DiestelLeaderTwoVert :=
  let k : ℤ := Multiplicative.toAdd w.right
  ⟨((k, Finsupp.ofSupportFinite
        (fun n : ℕ ↦ Multiplicative.toAdd ((w.left : Multiplicative ℤ → Multiplicative (ZMod 2))
          (Multiplicative.ofAdd (k + 1 * n))))
        (finite_ray_tail w.left k 1 one_ne_zero)),
    (-k, Finsupp.ofSupportFinite
        (fun n : ℕ ↦ Multiplicative.toAdd ((w.left : Multiplicative ℤ → Multiplicative (ZMod 2))
          (Multiplicative.ofAdd (k - 1 + (-1) * n))))
        (finite_ray_tail w.left (k - 1) (-1) (by decide)))),
    by simp⟩

@[simp] private lemma woessToDL_fst_snd_apply (w : LamplighterGroup) (n : ℕ) :
    (woessToDL w).val.1.2 n =
      Multiplicative.toAdd ((w.left : Multiplicative ℤ → Multiplicative (ZMod 2))
        (Multiplicative.ofAdd (Multiplicative.toAdd w.right + n))) := by
  change Multiplicative.toAdd ((w.left : Multiplicative ℤ → Multiplicative (ZMod 2))
    (Multiplicative.ofAdd (Multiplicative.toAdd w.right + 1 * n))) = _; rw [one_mul]

@[simp] private lemma woessToDL_snd_snd_apply (w : LamplighterGroup) (n : ℕ) :
    (woessToDL w).val.2.2 n =
      Multiplicative.toAdd ((w.left : Multiplicative ℤ → Multiplicative (ZMod 2))
        (Multiplicative.ofAdd (Multiplicative.toAdd w.right - 1 - n))) := by
  change Multiplicative.toAdd ((w.left : Multiplicative ℤ → Multiplicative (ZMod 2))
    (Multiplicative.ofAdd (Multiplicative.toAdd w.right - 1 + (-1) * n))) = _
  rw [show Multiplicative.toAdd w.right - 1 + (-1) * (n : ℤ) =
    Multiplicative.toAdd w.right - 1 - (n : ℤ) by ring]

/-- Finiteness of the reconstructed lamp configuration from two finitely supported tails. -/
lemma finite_reconstruct_lamps (k : ℤ) (ξ η : ℕ →₀ ZMod 2) :
    (Function.mulSupport (fun z : Multiplicative ℤ ↦
      let m := Multiplicative.toAdd z
      Multiplicative.ofAdd (if k ≤ m then ξ (m - k).toNat else η (k - 1 - m).toNat))).Finite := by
  have hsub : Function.mulSupport (fun z : Multiplicative ℤ ↦
        let m := Multiplicative.toAdd z
        Multiplicative.ofAdd (if k ≤ m then ξ (m - k).toNat else η (k - 1 - m).toNat)) ⊆
      ((fun n : ℕ ↦ Multiplicative.ofAdd (k + (n : ℤ))) '' (ξ.support : Set ℕ)) ∪
      ((fun n : ℕ ↦ Multiplicative.ofAdd (k - 1 - (n : ℤ))) '' (η.support : Set ℕ)) := by
    intro z hz
    change Multiplicative.ofAdd
      (if k ≤ Multiplicative.toAdd z then ξ (Multiplicative.toAdd z - k).toNat
       else η (k - 1 - Multiplicative.toAdd z).toNat) ≠ 1 at hz
    by_cases hkm : k ≤ Multiplicative.toAdd z
    · left; refine ⟨(Multiplicative.toAdd z - k).toNat, ?_, ?_⟩
      · rw [Finset.mem_coe, Finsupp.mem_support_iff]; intro h0; apply hz; simp [hkm, h0]
      · apply Multiplicative.toAdd.injective; simp only [toAdd_ofAdd]; omega
    · right; refine ⟨(k - 1 - Multiplicative.toAdd z).toNat, ?_, ?_⟩
      · rw [Finset.mem_coe, Finsupp.mem_support_iff]; intro h0; apply hz; simp [hkm, h0]
      · apply Multiplicative.toAdd.injective; simp only [toAdd_ofAdd]; omega
  exact ((ξ.support.finite_toSet.image _).union (η.support.finite_toSet.image _)).subset hsub

/-- Inverse map of Woess's bijection $\Theta^{-1} : V(\mathrm{DL}(2,2)) \to \mathbb{Z}_2 \wr
\mathbb{Z}$. -/
def woessOfDL (p : DiestelLeaderTwoVert) : LamplighterGroup :=
  let k := p.val.1.1; let ξ := p.val.1.2; let η := p.val.2.2
  ⟨⟨fun z ↦ let m := Multiplicative.toAdd z
      Multiplicative.ofAdd (if k ≤ m then ξ (m - k).toNat else η (k - 1 - m).toNat),
    Subgroup.mem_restrictedPi.mpr (finite_reconstruct_lamps k ξ η)⟩,
    Multiplicative.ofAdd k⟩

/-- Left inverse property of `woessToDL` and `woessOfDL`. -/
lemma woessToDL_left_inv (w : LamplighterGroup) : woessOfDL (woessToDL w) = w := by
  refine SemidirectProduct.ext (RestrictedBase.ext fun z ↦ ?_) (ofAdd_toAdd w.right)
  dsimp only [woessOfDL, woessToDL]
  set k := Multiplicative.toAdd w.right; set m := Multiplicative.toAdd z
  have hz : Multiplicative.ofAdd m = z := ofAdd_toAdd z
  split_ifs with hkm
  · change Multiplicative.ofAdd ((woessToDL w).val.1.2 (m - k).toNat) = _
    rw [woessToDL_fst_snd_apply, show k + ((m - k).toNat : ℤ) = m by omega, hz, ofAdd_toAdd]
  · change Multiplicative.ofAdd ((woessToDL w).val.2.2 (k - 1 - m).toNat) = _
    rw [woessToDL_snd_snd_apply, show k - 1 - ((k - 1 - m).toNat : ℤ) = m by omega, hz, ofAdd_toAdd]

/-- Right inverse property of `woessToDL` and `woessOfDL`. -/
lemma woessToDL_right_inv (p : DiestelLeaderTwoVert) : woessToDL (woessOfDL p) = p := by
  apply Subtype.ext; rcases p with ⟨⟨⟨ku, ξ⟩, ⟨kv, η⟩⟩, huv⟩; dsimp only at huv
  refine Prod.ext (Prod.ext (by simp [woessToDL, woessOfDL]) ?_)
    (Prod.ext (by change -ku = kv; omega) ?_)
  · ext n; rw [woessToDL_fst_snd_apply]
    change Multiplicative.toAdd (Multiplicative.ofAdd
      (if ku ≤ ku + (n : ℤ) then ξ (ku + (n : ℤ) - ku).toNat
       else η (ku - 1 - (ku + (n : ℤ))).toNat)) = ξ n
    simp [show ku ≤ ku + (n : ℤ) by omega]
  · ext n; rw [woessToDL_snd_snd_apply]
    change Multiplicative.toAdd (Multiplicative.ofAdd
      (if ku ≤ ku - 1 - (n : ℤ) then ξ (ku - 1 - (n : ℤ) - ku).toNat
       else η (ku - 1 - (ku - 1 - (n : ℤ))).toNat)) = η n
    simp [show ¬ ku ≤ ku - 1 - (n : ℤ) by omega]

/-- Forward adjacency preservation of `woessToDL`. -/
lemma woessToDL_adj_of_switchMove_adj {u v : LamplighterGroup}
    (h : lamplighterSwitchMoveCayleyGraph.Adj u v) :
    diestelLeaderTwo.Adj (woessToDL u) (woessToDL v) := by
  have hgen : ∀ (w g : LamplighterGroup),
      Multiplicative.toAdd (w * g).right = Multiplicative.toAdd w.right + 1 →
      (∀ m : ℤ, m ≠ Multiplicative.toAdd w.right →
        ((w * g).left : Multiplicative ℤ → Multiplicative (ZMod 2)) (Multiplicative.ofAdd m) =
        (w.left : Multiplicative ℤ → Multiplicative (ZMod 2)) (Multiplicative.ofAdd m)) →
      (woessToDL (w * g)).val.1 = (woessToDL w).val.1.parent ∧
      (woessToDL w).val.2 = (woessToDL (w * g)).val.2.parent := by
    intro w g hr hl; set k := Multiplicative.toAdd w.right
    refine ⟨Prod.ext (by change Multiplicative.toAdd (w * g).right = k + 1; exact hr) (by
        ext n; change (woessToDL (w * g)).val.1.2 n = shiftDown (woessToDL w).val.1.2 n
        rw [shiftDown_apply, woessToDL_fst_snd_apply, woessToDL_fst_snd_apply, hr,
          hl (k + 1 + n) (by omega), show k + 1 + (n : ℤ) = k + ((n + 1 : ℕ) : ℤ) by omega]),
      Prod.ext (by change -k = -Multiplicative.toAdd (w * g).right + 1; rw [hr]; omega) (by
        ext n; change (woessToDL w).val.2.2 n = shiftDown (woessToDL (w * g)).val.2.2 n
        rw [shiftDown_apply, woessToDL_snd_snd_apply, woessToDL_snd_snd_apply, hr,
          show k + 1 - 1 - ((n + 1 : ℕ) : ℤ) = k - 1 - (n : ℤ) by omega,
          hl (k - 1 - n) (by omega)])⟩
  have hpos : ∀ w, (woessToDL (w * lamplighterStepPos)).val.1 = (woessToDL w).val.1.parent ∧
      (woessToDL w).val.2 = (woessToDL (w * lamplighterStepPos)).val.2.parent := fun w ↦
    hgen w lamplighterStepPos (by simp [lamplighterStepPos]) fun _ _ ↦ by
      rw [RestrictedWreathProduct.mul_left_apply]; simp [lamplighterStepPos]
  have hswp : ∀ w, (woessToDL (w * lamplighterSwitchStepPos)).val.1 = (woessToDL w).val.1.parent ∧
      (woessToDL w).val.2 = (woessToDL (w * lamplighterSwitchStepPos)).val.2.parent := fun w ↦
    hgen w lamplighterSwitchStepPos
      (by simp [lamplighterSwitchStepPos, lamplighterSwitch, lamplighterStepPos]) fun m hmk ↦ by
        rw [RestrictedWreathProduct.mul_left_apply]
        have hne : w.right⁻¹ * Multiplicative.ofAdd m ≠ (1 : Multiplicative ℤ) := fun heq ↦ by
          have h1 := congrArg Multiplicative.toAdd heq
          simp only [toAdd_mul, toAdd_inv, toAdd_ofAdd, toAdd_one] at h1; exact hmk (by omega)
        have hsw : (lamplighterSwitchStepPos.left : Multiplicative ℤ → Multiplicative (ZMod 2))
            (w.right⁻¹ • Multiplicative.ofAdd m) = 1 := by
          simp only [lamplighterSwitchStepPos, lamplighterSwitch, lamplighterStepPos]
          rw [RestrictedWreathProduct.mul_left_apply,
            show (SemidirectProduct.inr (Multiplicative.ofAdd (1 : ℤ)) : LamplighterGroup).left = 1
              by simp]
          simp only [RestrictedWreathProduct.left_single, Subgroup.coe_one, Pi.one_apply, mul_one,
            smul_eq_mul]
          exact RestrictedBase.single_apply_of_ne hne _
        rw [hsw, mul_one]
  have hv : v = u * (u⁻¹ * v) := by group
  rcases mem_lamplighterSwitchMoveGenSet.mp ((lamplighterSwitchMoveCayleyGraph_adj u v).mp h) with
    hs | hs | hs | hs
  · rw [hv, hs]; have ⟨h1, h2⟩ := hpos u; exact ⟨Or.inl h1.symm, Or.inr h2.symm⟩
  · rw [hv, hs]; have ⟨h1, h2⟩ := hswp u; exact ⟨Or.inl h1.symm, Or.inr h2.symm⟩
  · have hu : u = v * lamplighterStepPos := by
      rw [hv, hs, mul_assoc, ← lamplighterStepPos_inv, inv_mul_cancel, mul_one]
    rw [hu]; have ⟨h1, h2⟩ := hpos v; exact ⟨Or.inr h1.symm, Or.inl h2.symm⟩
  · have hu : u = v * lamplighterSwitchStepPos := by
      rw [hv, hs, mul_assoc, ← lamplighterSwitchStepPos_inv, inv_mul_cancel, mul_one]
    rw [hu]; have ⟨h1, h2⟩ := hswp v; exact ⟨Or.inr h1.symm, Or.inl h2.symm⟩

/-- Reverse adjacency reflection of `woessToDL`. -/
lemma switchMove_adj_of_woessToDL_adj {u v : LamplighterGroup}
    (h : diestelLeaderTwo.Adj (woessToDL u) (woessToDL v)) :
    lamplighterSwitchMoveCayleyGraph.Adj u v := by
  suffices hstep : ∀ a b : LamplighterGroup,
      (woessToDL a).val.1.parent = (woessToDL b).val.1 →
      (woessToDL b).val.2.parent = (woessToDL a).val.2 →
      lamplighterSwitchMoveCayleyGraph.Adj a b by
    rcases h with ⟨h1 | h1, h2 | h2⟩
    · have hk1 := congrArg Prod.fst h1; have hk2 := congrArg Prod.fst h2
      dsimp [woessToDL, HorocyclicBinaryTree.parent] at hk1 hk2; omega
    · exact hstep u v h1 h2
    · exact (hstep v u h1 h2).symm
    · have hk1 := congrArg Prod.fst h1; have hk2 := congrArg Prod.fst h2
      dsimp [woessToDL, HorocyclicBinaryTree.parent] at hk1 hk2; omega
  intro a b h1 h2; set ka := Multiplicative.toAdd a.right
  have hkb : Multiplicative.toAdd b.right = ka + 1 := by
    have hk := congrArg Prod.fst h1; change ka + 1 = Multiplicative.toAdd b.right at hk; omega
  have hval_ne : ∀ z : Multiplicative ℤ, Multiplicative.toAdd z ≠ ka →
      (b.left : Multiplicative ℤ → Multiplicative (ZMod 2)) z =
      (a.left : Multiplicative ℤ → Multiplicative (ZMod 2)) z := by
    intro z hz; set m := Multiplicative.toAdd z; rw [(ofAdd_toAdd z).symm]
    rcases lt_or_gt_of_ne hz with hlt | hgt
    · let n := (ka - 1 - m).toNat
      have hf := congrFun (congrArg DFunLike.coe (congrArg Prod.snd h2)) n
      change shiftDown (woessToDL b).val.2.2 n = (woessToDL a).val.2.2 n at hf
      rw [shiftDown_apply, woessToDL_snd_snd_apply, woessToDL_snd_snd_apply, hkb,
        show ka + 1 - 1 - ((n + 1 : ℕ) : ℤ) = m by omega,
        show ka - 1 - (n : ℤ) = m by omega] at hf
      exact Multiplicative.toAdd.injective hf
    · let n := (m - ka - 1).toNat
      have hf := congrFun (congrArg DFunLike.coe (congrArg Prod.snd h1)) n
      change shiftDown (woessToDL a).val.1.2 n = (woessToDL b).val.1.2 n at hf
      rw [shiftDown_apply, woessToDL_fst_snd_apply, woessToDL_fst_snd_apply, hkb,
        show ka + ((n + 1 : ℕ) : ℤ) = m by omega, show ka + 1 + (n : ℤ) = m by omega] at hf
      exact (Multiplicative.toAdd.injective hf).symm
  rw [lamplighterSwitchMoveCayleyGraph_adj]
  by_cases hka : (b.left : Multiplicative ℤ → Multiplicative (ZMod 2)) (Multiplicative.ofAdd ka) =
      (a.left : Multiplicative ℤ → Multiplicative (ZMod 2)) (Multiplicative.ofAdd ka)
  · left; refine SemidirectProduct.ext (RestrictedBase.ext fun z ↦ ?_)
      (Multiplicative.toAdd.injective (by simp [lamplighterStepPos, hkb, ka]))
    rw [RestrictedWreathProduct.mul_left_apply, RestrictedWreathProduct.inv_left_apply,
      show a.right • z = a.right * z from rfl,
      show a⁻¹.right⁻¹ • z = a.right * z by simp [SemidirectProduct.inv_right, smul_eq_mul]]
    have hsame : (b.left : Multiplicative ℤ → Multiplicative (ZMod 2)) (a.right * z) =
        (a.left : Multiplicative ℤ → Multiplicative (ZMod 2)) (a.right * z) := by
      by_cases h0 : Multiplicative.toAdd (a.right * z) = ka
      · rw [show a.right * z = Multiplicative.ofAdd ka by rw [← h0, ofAdd_toAdd]]; exact hka
      · exact hval_ne _ h0
    rw [hsame, inv_mul_cancel]; rfl
  · right; left; refine SemidirectProduct.ext (RestrictedBase.ext fun z ↦ ?_)
      (Multiplicative.toAdd.injective
        (by simp [lamplighterSwitchStepPos, lamplighterSwitch, lamplighterStepPos, hkb, ka]))
    rw [RestrictedWreathProduct.mul_left_apply, RestrictedWreathProduct.inv_left_apply,
      show a.right • z = a.right * z from rfl,
      show a⁻¹.right⁻¹ • z = a.right * z by simp [SemidirectProduct.inv_right, smul_eq_mul]]
    have hl_sw : (lamplighterSwitchStepPos.left : Multiplicative ℤ → Multiplicative (ZMod 2)) z =
        (RestrictedBase.single (1 : Multiplicative ℤ) lampOne :
          Multiplicative ℤ → Multiplicative (ZMod 2)) z := by
      simp only [lamplighterSwitchStepPos, lamplighterSwitch, lamplighterStepPos]
      rw [RestrictedWreathProduct.mul_left_apply]; simp
    rw [hl_sw]
    by_cases hz1 : z = 1
    · subst hz1
      rw [mul_one, RestrictedBase.single_apply_self, show a.right = Multiplicative.ofAdd ka from
        (ofAdd_toAdd a.right).symm]
      rcases mult_zmod2_eq_one_or_lampOne
          ((a.left : Multiplicative ℤ → Multiplicative (ZMod 2)) (Multiplicative.ofAdd ka))
          with ha | ha <;>
        rcases mult_zmod2_eq_one_or_lampOne
          ((b.left : Multiplicative ℤ → Multiplicative (ZMod 2)) (Multiplicative.ofAdd ka))
          with hb | hb
      · exact absurd (hb.trans ha.symm) hka
      · rw [ha, hb]; simp
      · rw [ha, hb, lampOne_inv, mul_one]
      · exact absurd (hb.trans ha.symm) hka
    · rw [RestrictedBase.single_apply_of_ne hz1]
      have hne : Multiplicative.toAdd (a.right * z) ≠ ka := fun heq ↦ hz1 <|
        Multiplicative.toAdd.injective (by simp only [toAdd_mul, toAdd_one] at heq ⊢; omega)
      rw [hval_ne (a.right * z) hne, inv_mul_cancel]

/-- **Woess's isomorphism** (`thm:cw-woess-qi`): the $4$-regular switch-and-move Cayley graph of
the lamplighter group $\mathbb{Z}_2 \wr \mathbb{Z}$ is canonically graph-isomorphic to the
Diestel--Leader graph $\mathrm{DL}(2, 2)$. -/
noncomputable def lamplighterSwitchMoveIsoDiestelLeaderTwo :
    lamplighterSwitchMoveCayleyGraph ≃g diestelLeaderTwo where
  toFun := woessToDL
  invFun := woessOfDL
  left_inv := woessToDL_left_inv
  right_inv := woessToDL_right_inv
  map_rel_iff' := ⟨switchMove_adj_of_woessToDL_adj, woessToDL_adj_of_switchMove_adj⟩

/-- The Diestel--Leader graph $\mathrm{DL}(2, 2)$ is connected. -/
theorem connected_diestelLeaderTwo : diestelLeaderTwo.Connected :=
  lamplighterSwitchMoveIsoDiestelLeaderTwo.connected_iff.mp
    connected_lamplighterSwitchMoveCayleyGraph

/-- `Fact` instance providing connectedness of `diestelLeaderTwo`. -/
instance instFactConnectedDiestelLeaderTwo : Fact diestelLeaderTwo.Connected :=
  ⟨connected_diestelLeaderTwo⟩

/-- The Diestel--Leader graph $\mathrm{DL}(2, 2)$ has maximum degree at most $4$. -/
theorem hasMaxDegreeLE_diestelLeaderTwo : diestelLeaderTwo.HasMaxDegreeLE 4 := fun p ↦ by
  let e := lamplighterSwitchMoveIsoDiestelLeaderTwo
  have hsub : e.symm '' diestelLeaderTwo.neighborSet p ⊆
      lamplighterSwitchMoveCayleyGraph.neighborSet (e.symm p) := by
    rintro u ⟨q, hq, rfl⟩; exact e.symm.map_rel_iff.mpr hq
  exact (e.symm.injective.encard_image _).symm.trans_le
    ((Set.encard_le_encard hsub).trans (hasMaxDegreeLE_lamplighterSwitchMoveCayleyGraph _))

/-- **Woess's quasi-isometry** (`thm:cw-woess-qi`): the standard $3$-regular Cayley graph of the
lamplighter group $\mathbb{Z}_2 \wr \mathbb{Z}$ is $(2, 0)$-quasi-isometric (bi-Lipschitz
equivalent) to the Diestel--Leader graph $\mathrm{DL}(2, 2)$. -/
theorem isQuasiIsometry_lamplighterStandard_diestelLeaderTwo :
    Metric.IsQuasiIsometry 2 0
      (fun x : lamplighterStandardCayleyGraph.WithGraphDist ↦
        WithGraphDist.ofVert (Γ := diestelLeaderTwo)
          (lamplighterSwitchMoveIsoDiestelLeaderTwo x.toVert)) := by
  refine Metric.isQuasiIsometry_iff.mpr ⟨Metric.isQuasiIsometricEmbedding_iff.mpr
    ⟨by norm_num, le_rfl, fun x y ↦ ?_⟩, fun y ↦
    ⟨.ofVert (lamplighterSwitchMoveIsoDiestelLeaderTwo.symm y.toVert), by simp⟩⟩
  simp only [dist_withGraphDist, realDist_def, sub_zero, add_zero]
  rw [lamplighterSwitchMoveIsoDiestelLeaderTwo.dist_eq]
  have h1 : (lamplighterStandardCayleyGraph.dist x.toVert y.toVert : ℝ) ≤
      2 * (lamplighterSwitchMoveCayleyGraph.dist x.toVert y.toVert : ℝ) := by
    exact_mod_cast dist_le_two_mul_of_adj connected_lamplighterSwitchMoveCayleyGraph
      connected_lamplighterStandardCayleyGraph standard_dist_le_two_of_switchMove_adj
      x.toVert y.toVert
  have h2 : (lamplighterSwitchMoveCayleyGraph.dist x.toVert y.toVert : ℝ) ≤
      2 * (lamplighterStandardCayleyGraph.dist x.toVert y.toVert : ℝ) := by
    exact_mod_cast dist_le_two_mul_of_adj connected_lamplighterStandardCayleyGraph
      connected_lamplighterSwitchMoveCayleyGraph
      (fun h ↦ (switchMove_dist_le_two_of_standard_adj h).2) x.toVert y.toVert
  constructor <;> linarith

/-- The standard lamplighter Cayley graph and $\mathrm{DL}(2, 2)$ are quasi-isometric. -/
theorem isQuasiIsometric_lamplighterStandard_diestelLeaderTwo :
    Metric.IsQuasiIsometric lamplighterStandardCayleyGraph.WithGraphDist
      diestelLeaderTwo.WithGraphDist :=
  isQuasiIsometry_lamplighterStandard_diestelLeaderTwo.isQuasiIsometric

end SimpleGraph

end
