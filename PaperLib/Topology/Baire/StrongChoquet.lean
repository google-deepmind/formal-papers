module

public import PaperLib.Topology.Baire.ChoquetGame
public import Mathlib.Topology.Metrizable.CompletelyMetrizable

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Baire.LocallyCompactRegular

/-!
# Strong Choquet Topological Games and Strong Choquet Spaces

This module formalizes the strong Choquet game $G_X^s$ and strong Choquet spaces on an arbitrary
topological space $X$.

In the strong Choquet game $G_X^s$, Player I plays pointed open moves $(x_n, U_n)$ satisfying
$x_n \in U_n$ and $U_{n + 1} \subseteq V_n$, and Player II responds with open neighborhoods $V_n$
satisfying $x_n \in V_n \subseteq U_n$; Player II wins when
$\bigcap_{n \in \mathbb{N}} V_n \neq \emptyset$ (equivalently
$\bigcap_{n \in \mathbb{N}} U_n \neq \emptyset$).

We establish that every strong Choquet space is a Choquet space (and hence a Baire space), prove
that completely pseudometrizable spaces and locally compact $\mathrm{R}_1$ spaces are strong Choquet
spaces, establish permanence under binary Cartesian products, homeomorphisms, arbitrary $G_\delta$
subspaces, and open subspaces, and exhibit nontrivial witnesses on $\mathbb{R} \times \mathbb{R}$,
$(0, 1)$, and $\mathbb{Q}$.

## Main declarations

- `TopologicalSpace.StrongChoquetStrategy`, `TopologicalSpace.StrongChoquetStrategy.IsWinning`:
  Player II strategies and winning condition in the strong Choquet game $G_X^s$.
- `TopologicalSpace.IsStrongChoquetSpace`,
  `TopologicalSpace.instIsStrongChoquetSpaceOfIsEmpty`: strong Choquet topological space mixin
  class and empty-space instance.
- `TopologicalSpace.IsStrongChoquetSpace.isChoquetSpace`,
  `TopologicalSpace.IsStrongChoquetSpace.of_completelyPseudoMetrizable`,
  `TopologicalSpace.IsStrongChoquetSpace.of_r1Space_locallyCompactSpace`,
  `TopologicalSpace.IsStrongChoquetSpace.prod`: hierarchy and fundamental strong Choquet instances.
- `Homeomorph.mapStrongChoquetStrategy`, `Homeomorph.isStrongChoquetSpace`,
  `Homeomorph.isStrongChoquetSpace_iff`, `IsGδ.isStrongChoquetSpace`,
  `IsOpen.isStrongChoquetSpace`: permanence of `TopologicalSpace.IsStrongChoquetSpace`.
- `TopologicalSpace.isStrongChoquetSpace_real_prod_real`,
  `TopologicalSpace.isChoquetSpace_real_prod_real`, `TopologicalSpace.nontrivial_Ioo_zero_one`,
  `TopologicalSpace.isStrongChoquetSpace_Ioo_zero_one`,
  `TopologicalSpace.isChoquetSpace_Ioo_zero_one`, `TopologicalSpace.not_isStrongChoquetSpace_rat`:
  domain-authentic nontrivial witnesses on $\mathbb{R} \times \mathbb{R}$, $(0, 1)$, and
  $\mathbb{Q}$.

## Source correspondence

- Subsection: strong Choquet topological games and
  spaces.
- Definition:
  `TopologicalSpace.StrongChoquetStrategy`, `TopologicalSpace.StrongChoquetStrategy.instInhabited`,
  `TopologicalSpace.StrongChoquetStrategy.IsWinning`,
  `TopologicalSpace.StrongChoquetStrategy.isWinning_def`,
  `TopologicalSpace.StrongChoquetStrategy.isWinning_iff`,
  `TopologicalSpace.StrongChoquetStrategy.iInter_move_eq_iInter`,
  `TopologicalSpace.StrongChoquetStrategy.isWinning_iff_iInter_nonempty`,
  `TopologicalSpace.IsStrongChoquetSpace`, `TopologicalSpace.isStrongChoquetSpace_iff`,
  `TopologicalSpace.instIsStrongChoquetSpaceOfIsEmpty`.
- Theorem:
  `TopologicalSpace.IsStrongChoquetSpace.isChoquetSpace`,
  `TopologicalSpace.IsStrongChoquetSpace.of_completelyPseudoMetrizable`,
  `TopologicalSpace.IsStrongChoquetSpace.of_r1Space_locallyCompactSpace`,
  `TopologicalSpace.IsStrongChoquetSpace.prod`, `Homeomorph.mapStrongChoquetStrategy`,
  `Homeomorph.mapStrongChoquetStrategy_def`, `Homeomorph.mapStrongChoquetStrategy_move`,
  `Homeomorph.isStrongChoquetSpace`, `Homeomorph.isStrongChoquetSpace_iff`,
  `IsGδ.isStrongChoquetSpace`, `IsOpen.isStrongChoquetSpace`.
- Proposition:
  `TopologicalSpace.isStrongChoquetSpace_real_prod_real`,
  `TopologicalSpace.isChoquetSpace_real_prod_real`, `TopologicalSpace.nontrivial_Ioo_zero_one`,
  `TopologicalSpace.isStrongChoquetSpace_Ioo_zero_one`,
  `TopologicalSpace.isChoquetSpace_Ioo_zero_one`, `TopologicalSpace.not_isStrongChoquetSpace_rat`.

## References

* Oleksandr Maslyuchenko, Vadym Myronyk, Roman Ivasiuk, *Compact subspaces of the space of
  separately continuous functions with the cross-uniform topology*, arXiv:2406.05705 (2024)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Set TopologicalSpace

namespace TopologicalSpace

section Games

variable {X : Type*} [TopologicalSpace X]

variable (X) in
/-- A strategy for Player II in the strong Choquet game $G_X^s$ on a topological space $X$:
to any finite history $h \mathbin{+\!\!+} [(x, U)]$ ending in a pointed open move $(x, U)$ with
$x \in U$, Player II responds with an open neighborhood $\tau(h \mathbin{+\!\!+} [(x, U)])$ of $x$
contained in $U$. -/
@[ext]
structure StrongChoquetStrategy where
  /-- Player II's open-set response to a finite history `[(x_0, U_0), ..., (x_n, U_n)]` of
  Player I's pointed open moves. -/
  move : List (X × Opens X) → Opens X
  /-- Whenever Player I's latest pointed open move `(x, U)` satisfies $x \in U$, Player II's
  response contains $x$. -/
  mem_move_concat : ∀ (h : List (X × Opens X)) (x : X) (U : Opens X),
    x ∈ U → x ∈ move (h ++ [(x, U)])
  /-- Whenever Player I's latest pointed open move `(x, U)` satisfies $x \in U$, Player II's
  response satisfies $\tau(h \mathbin{+\!\!+} [(x, U)]) \subseteq U$. -/
  move_concat_le : ∀ (h : List (X × Opens X)) (x : X) (U : Opens X),
    x ∈ U → move (h ++ [(x, U)]) ≤ U

namespace StrongChoquetStrategy

/-- The trivial Player II strategy in $G_X^s$ that echoes the open set from Player I's latest
pointed open move. -/
instance instInhabited : Inhabited (StrongChoquetStrategy X) :=
  ⟨{ move := fun l ↦ (l.map Prod.snd).getLastD ⊥
     mem_move_concat := fun _ _ _ hxU ↦ by simpa using hxU
     move_concat_le := fun _ _ _ _ ↦ by simp }⟩

/-- A Player II strategy $\tau$ in the strong Choquet game $G_X^s$ is *winning* if for every legal
sequence of pointed open moves $(x_n, U_n)$ with $x_n \in U_n$ and
$U_{n + 1} \subseteq \tau([(x_0, U_0), \ldots, (x_n, U_n)])$, the intersection
$\bigcap_{n \in \mathbb{N}} \tau([(x_0, U_0), \ldots, (x_n, U_n)])$ is nonempty. -/
def IsWinning (τ : StrongChoquetStrategy X) : Prop :=
  ∀ (x : ℕ → X) (U : ℕ → Opens X),
    (∀ n, x n ∈ U n) →
    (∀ n, U (n + 1) ≤ τ.move (List.ofFn (fun i : Fin (n + 1) ↦ (x i, U i)))) →
    (⋂ n, (τ.move (List.ofFn (fun i : Fin (n + 1) ↦ (x i, U i))) : Set X)).Nonempty

/-- Definitional expansion of `TopologicalSpace.StrongChoquetStrategy.IsWinning`. -/
lemma isWinning_def (τ : StrongChoquetStrategy X) :
    τ.IsWinning =
      ∀ (x : ℕ → X) (U : ℕ → Opens X),
        (∀ n, x n ∈ U n) →
        (∀ n, U (n + 1) ≤ τ.move (List.ofFn (fun i : Fin (n + 1) ↦ (x i, U i)))) →
        (⋂ n, (τ.move (List.ofFn (fun i : Fin (n + 1) ↦ (x i, U i))) : Set X)).Nonempty :=
  rfl

/-- Logical characterization of `TopologicalSpace.StrongChoquetStrategy.IsWinning`. -/
@[simp, grind =]
lemma isWinning_iff {τ : StrongChoquetStrategy X} :
    τ.IsWinning ↔
      ∀ (x : ℕ → X) (U : ℕ → Opens X),
        (∀ n, x n ∈ U n) →
        (∀ n, U (n + 1) ≤ τ.move (List.ofFn (fun i : Fin (n + 1) ↦ (x i, U i)))) →
        (⋂ n, (τ.move (List.ofFn (fun i : Fin (n + 1) ↦ (x i, U i))) : Set X)).Nonempty :=
  Iff.rfl

/-- Along any legal Player I play $(x, U)$ against $\tau$ in $G_X^s$, the intersection of
Player II's responses equals $\bigcap_{n \in \mathbb{N}} U_n$. -/
theorem iInter_move_eq_iInter (τ : StrongChoquetStrategy X) {x : ℕ → X} {U : ℕ → Opens X}
    (hxU : ∀ n, x n ∈ U n)
    (hstep : ∀ n, U (n + 1) ≤ τ.move (List.ofFn (fun i : Fin (n + 1) ↦ (x i, U i)))) :
    (⋂ n, (τ.move (List.ofFn (fun i : Fin (n + 1) ↦ (x i, U i))) : Set X)) =
      ⋂ n, (U n : Set X) := by
  refine Subset.antisymm (iInter_mono fun n ↦ ?_) fun z hz ↦
    mem_iInter.mpr fun n ↦ hstep n (mem_iInter.mp hz (n + 1))
  rw [List.ofFn_succ', List.concat_eq_append]
  exact τ.move_concat_le _ (x n) (U n) (hxU n)

/-- Equivalent characterization of `TopologicalSpace.StrongChoquetStrategy.IsWinning` via
nonemptiness of $\bigcap_{n \in \mathbb{N}} U_n$. -/
theorem isWinning_iff_iInter_nonempty {τ : StrongChoquetStrategy X} :
    τ.IsWinning ↔
      ∀ (x : ℕ → X) (U : ℕ → Opens X),
        (∀ n, x n ∈ U n) →
        (∀ n, U (n + 1) ≤ τ.move (List.ofFn (fun i : Fin (n + 1) ↦ (x i, U i)))) →
        (⋂ n, (U n : Set X)).Nonempty :=
  forall_congr' fun _ ↦ forall_congr' fun _ ↦ imp_congr_right fun hxU ↦
    imp_congr_right fun hstep ↦ by rw [τ.iInter_move_eq_iInter hxU hstep]

end StrongChoquetStrategy

variable (X) in
/-- A topological space $X$ is a *strong Choquet space* if Player II has a winning strategy in the
strong Choquet game $G_X^s$. -/
@[mk_iff]
class IsStrongChoquetSpace : Prop where
  /-- Existence of a winning strategy for Player II in the strong Choquet game on $X$. -/
  exists_winningStrategy : ∃ τ : StrongChoquetStrategy X, τ.IsWinning

/-- Any empty topological space is vacuously a strong Choquet space, since Player I admits no
pointed open move $(x_0, U_0)$ in $G_X^s$. -/
instance instIsStrongChoquetSpaceOfIsEmpty [IsEmpty X] : IsStrongChoquetSpace X :=
  ⟨default, fun x _ _ _ ↦ IsEmpty.elim ‹_› (x 0)⟩

end Games

section PermanenceInstances

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Every strong Choquet space is a Choquet space. -/
instance (priority := 100) IsStrongChoquetSpace.isChoquetSpace [IsStrongChoquetSpace X] :
    IsChoquetSpace X := by
  by_cases hEmpty : IsEmpty X
  · infer_instance
  · have : Nonempty X := not_isEmpty_iff.mp hEmpty
    obtain ⟨τs, hτs⟩ := IsStrongChoquetSpace.exists_winningStrategy (X := X)
    choose! pt hpt using fun (W : Opens X) (hW : (W : Set X).Nonempty) ↦ hW
    let τ : ChoquetPlayerTwoStrategy X :=
      { move := fun l ↦ τs.move (l.map fun W ↦ (pt W, W))
        move_concat_nonempty := fun _ U hUne ↦ by
          rw [List.map_append, List.map_singleton]
          exact ⟨pt U, τs.mem_move_concat _ (pt U) U (hpt U hUne)⟩
        move_concat_le := fun _ U hUne ↦ by
          rw [List.map_append, List.map_singleton]
          exact τs.move_concat_le _ (pt U) U (hpt U hUne) }
    refine ⟨τ, fun U hU0 hUstep ↦ ?_⟩
    have hUne : ∀ n, (U n : Set X).Nonempty := fun n ↦ Nat.casesOn n hU0 fun k ↦ (hUstep k).1
    have hmap : ∀ n, (List.ofFn (fun i : Fin n ↦ U i)).map (fun W ↦ (pt W, W)) =
        List.ofFn (fun i : Fin n ↦ (pt (U i), U i)) := fun n ↦ by rw [List.map_ofFn]; rfl
    have hUs_step : ∀ n,
        U (n + 1) ≤ τs.move (List.ofFn (fun i : Fin (n + 1) ↦ (pt (U i), U i))) := fun n ↦ by
      rw [← hmap (n + 1)]; exact (hUstep n).2
    simpa only [τ, hmap] using hτs (fun n ↦ pt (U n)) U (fun n ↦ hpt (U n) (hUne n)) hUs_step

/-- Every completely pseudometrizable topological space is a strong Choquet space. -/
instance (priority := 100) IsStrongChoquetSpace.of_completelyPseudoMetrizable
    [IsCompletelyPseudoMetrizableSpace X] : IsStrongChoquetSpace X := by
  classical
  let _ := upgradeIsCompletelyPseudoMetrizable X
  have hex_rad : ∀ (n : ℕ) (x : X) (U : Opens X), x ∈ U →
      ∃ r : ℝ, 0 < r ∧ r ≤ (1 / 2 : ℝ) ^ n ∧ Metric.closedBall x r ⊆ (U : Set X) := by
    intro n x U hxU
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp U.isOpen x hxU
    refine ⟨min (ε / 2) ((1 / 2 : ℝ) ^ n), lt_min (half_pos hε) (by positivity),
      min_le_right _ _, ?_⟩
    exact (Metric.closedBall_subset_ball
      ((min_le_left _ _).trans_lt (half_lt_self hε))).trans hball
  choose! rad hrad_pos hrad_le hrad_sub using hex_rad
  let τ : StrongChoquetStrategy X :=
    { move := fun l ↦ match l.getLast? with
        | none => ⊥
        | some (x, U) =>
            if x ∈ U then ⟨Metric.ball x (rad l.length x U), Metric.isOpen_ball⟩ else U
      mem_move_concat := fun h x U hxU ↦ by
        simp only [List.getLast?_concat, hxU, ↓reduceIte, Opens.mem_mk, Metric.mem_ball, dist_self]
        exact hrad_pos (h ++ [(x, U)]).length x U hxU
      move_concat_le := fun h x U hxU ↦ by
        simp only [List.getLast?_concat, hxU, ↓reduceIte]
        exact Metric.ball_subset_closedBall.trans (hrad_sub (h ++ [(x, U)]).length x U hxU) }
  refine ⟨τ, fun x U hxU hstep ↦ ?_⟩
  let r : ℕ → ℝ := fun n ↦ rad (n + 1) (x n) (U n)
  have hr_pos : ∀ n, 0 < r n := fun n ↦ hrad_pos (n + 1) (x n) (U n) (hxU n)
  have hr_le : ∀ n, r n ≤ (1 / 2 : ℝ) ^ (n + 1) := fun n ↦ hrad_le (n + 1) (x n) (U n) (hxU n)
  have hr_sub : ∀ n, Metric.closedBall (x n) (r n) ⊆ (U n : Set X) :=
    fun n ↦ hrad_sub (n + 1) (x n) (U n) (hxU n)
  have hmove_eq : ∀ n, τ.move (List.ofFn (fun i : Fin (n + 1) ↦ (x i, U i))) =
      ⟨Metric.ball (x n) (r n), Metric.isOpen_ball⟩ := fun n ↦ by
    rw [List.ofFn_succ', List.concat_eq_append]; simp [τ, hxU n, r]
  have hnest : ∀ n, Metric.closedBall (x (n + 1)) (r (n + 1)) ⊆
      Metric.closedBall (x n) (r n) := fun n ↦ by
    refine (hr_sub (n + 1)).trans ((SetLike.coe_subset_coe.mpr (hstep n)).trans ?_)
    rw [hmove_eq n]; exact Metric.ball_subset_closedBall
  have hdist : ∀ n, dist (x n) (x (n + 1)) ≤ (1 : ℝ) / 2 / 2 ^ n := fun n ↦ by
    have hx_mem := hnest n (Metric.mem_closedBall_self (hr_pos (n + 1)).le)
    rw [Metric.mem_closedBall, dist_comm] at hx_mem
    refine hx_mem.trans ((hr_le n).trans ?_)
    have heq : (1 / 2 : ℝ) ^ (n + 1) = (1 : ℝ) / 2 / 2 ^ n := by rw [one_div_pow]; field_simp; ring
    exact heq.le
  obtain ⟨z, hz⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric_two hdist)
  have hnest_le : ∀ n m, n ≤ m →
      Metric.closedBall (x m) (r m) ⊆ Metric.closedBall (x n) (r n) :=
    fun n ↦ Nat.le_induction Subset.rfl fun m _ ih ↦ (hnest m).trans ih
  have hz_cball : ∀ n, z ∈ Metric.closedBall (x n) (r n) := fun n ↦
    Metric.isClosed_closedBall.mem_of_tendsto hz <|
      (eventually_ge_atTop n).mono fun m hm ↦
        hnest_le n m hm (Metric.mem_closedBall_self (hr_pos m).le)
  exact ⟨z, mem_iInter.mpr fun n ↦ (hstep n) (hr_sub (n + 1) (hz_cball (n + 1)))⟩

/-- Every locally compact $\mathrm{R}_1$ topological space is a strong Choquet space. -/
instance (priority := 100) IsStrongChoquetSpace.of_r1Space_locallyCompactSpace
    [R1Space X] [LocallyCompactSpace X] : IsStrongChoquetSpace X := by
  classical
  have hex_cpt : ∀ (x : X) (U : Opens X), x ∈ U →
      ∃ K : Set X, IsCompact K ∧ x ∈ interior K ∧ closure K ⊆ (U : Set X) := fun x U hxU ↦
    let ⟨K, hKc, hxK, hKU⟩ := exists_compact_subset U.isOpen hxU
    ⟨K, hKc, hxK, hKc.closure_subset_of_isOpen U.isOpen hKU⟩
  choose! KSet hKc hxK hKsub using hex_cpt
  let τ : StrongChoquetStrategy X :=
    { move := fun l ↦ match l.getLast? with
        | none => ⊥
        | some (x, U) => if x ∈ U then Opens.interior (KSet x U) else U
      mem_move_concat := fun _ x U hxU ↦ by
        simp only [List.getLast?_concat, hxU, ↓reduceIte, Opens.mem_interior]
        exact hxK x U hxU
      move_concat_le := fun _ x U hxU ↦ by
        simp only [List.getLast?_concat, hxU, ↓reduceIte]
        exact interior_subset.trans (subset_closure.trans (hKsub x U hxU)) }
  refine ⟨τ, fun x U hxU hstep ↦ ?_⟩
  have hmove_eq : ∀ n, τ.move (List.ofFn (fun i : Fin (n + 1) ↦ (x i, U i))) =
      Opens.interior (KSet (x n) (U n)) := fun n ↦ by
    rw [List.ofFn_succ', List.concat_eq_append]; simp [τ, hxU n]
  let F : ℕ → Set X := fun n ↦ closure (KSet (x n) (U n))
  have hF_anti : ∀ n, F (n + 1) ⊆ F n := fun n ↦ by
    refine (hKsub (x (n + 1)) (U (n + 1)) (hxU (n + 1))).trans
      ((SetLike.coe_subset_coe.mpr (hstep n)).trans ?_)
    rw [hmove_eq n]; exact interior_subset.trans subset_closure
  have hF_ne : ∀ n, (F n).Nonempty :=
    fun n ↦ ⟨x n, subset_closure (interior_subset (hxK (x n) (U n) (hxU n)))⟩
  obtain ⟨z, hz⟩ :=
    IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
      F hF_anti hF_ne (hKc (x 0) (U 0) (hxU 0)).closure (fun _ ↦ isClosed_closure)
  exact ⟨z, mem_iInter.mpr fun n ↦
    (hstep n) (hKsub (x (n + 1)) (U (n + 1)) (hxU (n + 1)) (mem_iInter.mp hz (n + 1)))⟩

/-- The binary product of two strong Choquet spaces is a strong Choquet space. -/
instance IsStrongChoquetSpace.prod [IsStrongChoquetSpace X] [IsStrongChoquetSpace Y] :
    IsStrongChoquetSpace (X × Y) := by
  classical
  obtain ⟨τX, hτX⟩ := IsStrongChoquetSpace.exists_winningStrategy (X := X)
  obtain ⟨τY, hτY⟩ := IsStrongChoquetSpace.exists_winningStrategy (X := Y)
  have hex_box : ∀ (p : X × Y) (W : Opens (X × Y)), p ∈ W →
      ∃ (A : Opens X) (B : Opens Y),
        p.1 ∈ A ∧ p.2 ∈ B ∧ (A : Set X) ×ˢ (B : Set Y) ⊆ (W : Set (X × Y)) := fun p W hpW ↦
    let ⟨u, v, hu, hv, hxu, hyv, hsub⟩ := isOpen_prod_iff.mp W.isOpen p.1 p.2 hpW
    ⟨⟨u, hu⟩, ⟨v, hv⟩, hxu, hyv, hsub⟩
  choose! boxA boxB hboxA hboxB hbox_sub using hex_box
  let projX : (X × Y) × Opens (X × Y) → X × Opens X :=
    fun q ↦ (q.1.1, if q.1 ∈ q.2 then boxA q.1 q.2 else ⊤)
  let projY : (X × Y) × Opens (X × Y) → Y × Opens Y :=
    fun q ↦ (q.1.2, if q.1 ∈ q.2 then boxB q.1 q.2 else ⊤)
  let τ : StrongChoquetStrategy (X × Y) :=
    { move := fun l ↦
        let VX := τX.move (l.map projX)
        let VY := τY.move (l.map projY)
        ⟨(VX : Set X) ×ˢ (VY : Set Y), VX.isOpen.prod VY.isOpen⟩
      mem_move_concat := fun h p W hpW ↦ by
        simp only [List.map_append, List.map_singleton, projX, projY, hpW, ↓reduceIte,
          Opens.mem_mk, mem_prod]
        exact ⟨τX.mem_move_concat (h.map projX) p.1 (boxA p W) (hboxA p W hpW),
          τY.mem_move_concat (h.map projY) p.2 (boxB p W) (hboxB p W hpW)⟩
      move_concat_le := fun h p W hpW ↦ by
        simp only [List.map_append, List.map_singleton, projX, projY, hpW, ↓reduceIte]
        exact Subset.trans (Set.prod_mono
          (τX.move_concat_le (h.map projX) p.1 (boxA p W) (hboxA p W hpW))
          (τY.move_concat_le (h.map projY) p.2 (boxB p W) (hboxB p W hpW)))
            (hbox_sub p W hpW) }
  refine ⟨τ, fun p W hpW hstep ↦ ?_⟩
  let A : ℕ → Opens X := fun n ↦ boxA (p n) (W n)
  let B : ℕ → Opens Y := fun n ↦ boxB (p n) (W n)
  have hmapX : ∀ n, (List.ofFn (fun i : Fin n ↦ (p i, W i))).map projX =
      List.ofFn (fun i : Fin n ↦ ((p i).1, A i)) := fun n ↦ by
    rw [List.map_ofFn]; congr 1; funext i; simp [projX, hpW i, A]
  have hmapY : ∀ n, (List.ofFn (fun i : Fin n ↦ (p i, W i))).map projY =
      List.ofFn (fun i : Fin n ↦ ((p i).2, B i)) := fun n ↦ by
    rw [List.map_ofFn]; congr 1; funext i; simp [projY, hpW i, B]
  have hA_step : ∀ n, A (n + 1) ≤
      τX.move (List.ofFn (fun i : Fin (n + 1) ↦ ((p i).1, A i))) := fun n a ha ↦ by
    have hmemW : (a, (p (n + 1)).2) ∈ (W (n + 1) : Set (X × Y)) :=
      hbox_sub (p (n + 1)) (W (n + 1)) (hpW (n + 1))
        ⟨ha, hboxB (p (n + 1)) (W (n + 1)) (hpW (n + 1))⟩
    have hmemV := hstep n hmemW
    dsimp only [τ] at hmemV; rw [hmapX (n + 1)] at hmemV; exact hmemV.1
  have hB_step : ∀ n, B (n + 1) ≤
      τY.move (List.ofFn (fun i : Fin (n + 1) ↦ ((p i).2, B i))) := fun n b hb ↦ by
    have hmemW : ((p (n + 1)).1, b) ∈ (W (n + 1) : Set (X × Y)) :=
      hbox_sub (p (n + 1)) (W (n + 1)) (hpW (n + 1))
        ⟨hboxA (p (n + 1)) (W (n + 1)) (hpW (n + 1)), hb⟩
    have hmemV := hstep n hmemW
    dsimp only [τ] at hmemV; rw [hmapY (n + 1)] at hmemV; exact hmemV.2
  obtain ⟨x, hx⟩ := hτX (fun n ↦ (p n).1) A (fun n ↦ hboxA (p n) (W n) (hpW n)) hA_step
  obtain ⟨y, hy⟩ := hτY (fun n ↦ (p n).2) B (fun n ↦ hboxB (p n) (W n) (hpW n)) hB_step
  refine ⟨(x, y), mem_iInter.mpr fun n ↦ ?_⟩
  dsimp only [τ]; rw [hmapX (n + 1), hmapY (n + 1)]
  exact ⟨mem_iInter.mp hx n, mem_iInter.mp hy n⟩

end PermanenceInstances

end TopologicalSpace

namespace Homeomorph

section Transfer

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Pushforward of a `TopologicalSpace.StrongChoquetStrategy` along a homeomorphism
$e : X \simeq_t Y$. -/
def mapStrongChoquetStrategy (e : X ≃ₜ Y) (τ : StrongChoquetStrategy X) :
    StrongChoquetStrategy Y where
  move l := e.opensCongr (τ.move (l.map fun p ↦ (e.symm p.1, e.symm.opensCongr p.2)))
  mem_move_concat _ y V hyV := by
    rw [List.map_append, List.map_singleton]
    have hx : e.symm y ∈ e.symm.opensCongr V := by simpa using hyV
    simpa using τ.mem_move_concat _ (e.symm y) (e.symm.opensCongr V) hx
  move_concat_le _ y V hyV := by
    rw [List.map_append, List.map_singleton]
    have hx : e.symm y ∈ e.symm.opensCongr V := by simpa using hyV
    exact e.opensCongr.le_symm_apply.mp
      (τ.move_concat_le _ (e.symm y) (e.symm.opensCongr V) hx)

/-- Definitional expansion of `Homeomorph.mapStrongChoquetStrategy`. -/
lemma mapStrongChoquetStrategy_def (e : X ≃ₜ Y) (τ : StrongChoquetStrategy X) :
    e.mapStrongChoquetStrategy τ =
      { move := fun l ↦ e.opensCongr (τ.move (l.map fun p ↦ (e.symm p.1, e.symm.opensCongr p.2)))
        mem_move_concat := fun _ y V hyV ↦ by
          rw [List.map_append, List.map_singleton]
          have hx : e.symm y ∈ e.symm.opensCongr V := by simpa using hyV
          simpa using τ.mem_move_concat _ (e.symm y) (e.symm.opensCongr V) hx
        move_concat_le := fun _ y V hyV ↦ by
          rw [List.map_append, List.map_singleton]
          have hx : e.symm y ∈ e.symm.opensCongr V := by simpa using hyV
          exact e.opensCongr.le_symm_apply.mp
            (τ.move_concat_le _ (e.symm y) (e.symm.opensCongr V) hx) } :=
  rfl

/-- Evaluation of `Homeomorph.mapStrongChoquetStrategy` on a finite move history. -/
@[simp, grind =]
lemma mapStrongChoquetStrategy_move (e : X ≃ₜ Y) (τ : StrongChoquetStrategy X)
    (l : List (Y × Opens Y)) :
    (e.mapStrongChoquetStrategy τ).move l =
      e.opensCongr (τ.move (l.map fun p ↦ (e.symm p.1, e.symm.opensCongr p.2))) :=
  rfl

/-- Transfer of `TopologicalSpace.IsStrongChoquetSpace` along a homeomorphism $e : X \simeq_t Y$. -/
theorem isStrongChoquetSpace (e : X ≃ₜ Y) [IsStrongChoquetSpace X] : IsStrongChoquetSpace Y := by
  obtain ⟨τ, hτ⟩ := IsStrongChoquetSpace.exists_winningStrategy (X := X)
  refine ⟨e.mapStrongChoquetStrategy τ, fun y V hyV hstep ↦ ?_⟩
  let x : ℕ → X := fun n ↦ e.symm (y n)
  let U : ℕ → Opens X := fun n ↦ e.symm.opensCongr (V n)
  have hmap : ∀ n, (List.ofFn (fun i : Fin n ↦ (y i, V i))).map
        (fun p ↦ (e.symm p.1, e.symm.opensCongr p.2)) =
      List.ofFn (fun i : Fin n ↦ (x i, U i)) := fun n ↦ by rw [List.map_ofFn]; rfl
  have hxU : ∀ n, x n ∈ U n := fun n ↦ by simpa [x, U] using hyV n
  have hU_step : ∀ n, U (n + 1) ≤ τ.move (List.ofFn (fun i : Fin (n + 1) ↦ (x i, U i))) :=
    fun n ↦ by
      have hle := hstep n
      rw [mapStrongChoquetStrategy_move, hmap (n + 1)] at hle
      exact e.opensCongr.symm_apply_le.mpr hle
  obtain ⟨z, hz⟩ := hτ x U hxU hU_step
  refine ⟨e z, mem_iInter.mpr fun n ↦ ?_⟩
  rw [mapStrongChoquetStrategy_move, hmap (n + 1)]
  simpa using mem_iInter.mp hz n

/-- Homeomorphism invariance of `TopologicalSpace.IsStrongChoquetSpace`. -/
theorem isStrongChoquetSpace_iff (e : X ≃ₜ Y) : IsStrongChoquetSpace X ↔ IsStrongChoquetSpace Y :=
  ⟨fun _ ↦ e.isStrongChoquetSpace, fun _ ↦ e.symm.isStrongChoquetSpace⟩

end Transfer

end Homeomorph

section Subspaces

variable {X : Type*} [TopologicalSpace X]

/-- Every $G_\delta$ subset of a strong Choquet space (whether dense or not) is a strong Choquet
space in the subspace topology. -/
theorem IsGδ.isStrongChoquetSpace [IsStrongChoquetSpace X] {s : Set X} (hs : IsGδ s) :
    IsStrongChoquetSpace s := by
  classical
  obtain ⟨τX, hτX⟩ := IsStrongChoquetSpace.exists_winningStrategy (X := X)
  obtain ⟨Gs, hGs_open, hs_eq⟩ := hs.eq_iInter_nat
  let G : ℕ → Opens X := fun n ↦ ⟨Gs n, hGs_open n⟩
  let valMap : C(s, X) := ⟨Subtype.val, continuous_subtypeVal⟩
  let stepFn : List (X × Opens X) → s × Opens s → X × Opens X := fun acc p ↦
    (p.1.val, liftSubspaceOpen p.2 ⊓ G acc.length ⊓ (if acc.isEmpty then ⊤ else τX.move acc))
  let rawMove : List (s × Opens s) → Opens s :=
    fun l ↦ Opens.comap valMap (τX.move (choquetScanMoves stepFn l))
  let τs : StrongChoquetStrategy s :=
    { move := fun l ↦ match l.getLast? with
        | none => ⊥
        | some (x, u) => if x ∈ rawMove l ∧ rawMove l ≤ u then rawMove l else u
      mem_move_concat := fun _ x u hxu ↦ by
        simp only [List.getLast?_concat]; split_ifs with hcond; exacts [hcond.1, hxu]
      move_concat_le := fun _ _ _ _ ↦ by
        simp only [List.getLast?_concat]; split_ifs with hcond; exacts [hcond.2, le_rfl] }
  refine ⟨τs, fun x u hxu hstep ↦ ?_⟩
  let U : ℕ → Opens X := fun n ↦
    (stepFn (choquetScanMoves stepFn (List.ofFn (fun j : Fin n ↦ (x j, u j)))) (x n, u n)).2
  have hsim : ∀ n, choquetScanMoves stepFn (List.ofFn (fun i : Fin n ↦ (x i, u i))) =
      List.ofFn (fun i : Fin n ↦ ((x i).val, U i)) :=
    fun n ↦ choquetScanMoves_ofFn stepFn (fun m ↦ (x m, u m)) n
  have hUn_eq : ∀ n, U n = liftSubspaceOpen (u n) ⊓ G n ⊓
      (if n = 0 then ⊤ else τX.move (List.ofFn (fun i : Fin n ↦ ((x i).val, U i)))) := fun n ↦ by
    dsimp only [U, stepFn]
    rw [choquetScanMoves_length, List.length_ofFn, hsim n]
    cases n with
    | zero => simp only [List.ofFn_zero, List.isEmpty_nil, ↓reduceIte]
    | succ k =>
      have hne : (List.ofFn (fun i : Fin (k + 1) ↦ ((x i).val, U i))).isEmpty = false := by simp
      rw [hne]; simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero,
        and_false]
      rfl
  have hraw_eq : ∀ n, (x n).val ∈ U n →
      rawMove (List.ofFn (fun i : Fin (n + 1) ↦ (x i, u i))) =
        τs.move (List.ofFn (fun i : Fin (n + 1) ↦ (x i, u i))) := fun n hxn ↦ by
    have hmem : x n ∈ rawMove (List.ofFn (fun i : Fin (n + 1) ↦ (x i, u i))) := by
      change (x n).val ∈
        τX.move (choquetScanMoves stepFn (List.ofFn (fun i : Fin (n + 1) ↦ (x i, u i))))
      rw [hsim (n + 1), List.ofFn_succ', List.concat_eq_append]
      exact τX.mem_move_concat _ (x n).val (U n) hxn
    have hle : rawMove (List.ofFn (fun i : Fin (n + 1) ↦ (x i, u i))) ≤ u n := by
      have hleX :
          τX.move (choquetScanMoves stepFn (List.ofFn (fun i : Fin (n + 1) ↦ (x i, u i)))) ≤
          liftSubspaceOpen (u n) := by
        rw [hsim (n + 1), List.ofFn_succ', List.concat_eq_append]
        exact (τX.move_concat_le _ (x n).val (U n) hxn).trans
          (hUn_eq n ▸ inf_le_left.trans inf_le_left)
      exact (Opens.comap_mono valMap hleX).trans (comap_liftSubspaceOpen (u n)).le
    have hlast : (List.ofFn (fun i : Fin (n + 1) ↦ (x i, u i))).getLast? = some (x n, u n) := by
      rw [List.ofFn_succ', List.concat_eq_append, List.getLast?_concat]; rfl
    simp only [τs, hlast, hmem, hle, and_self, ↓reduceIte]
  have hU_valid : ∀ n, (x n).val ∈ U n ∧
      rawMove (List.ofFn (fun i : Fin (n + 1) ↦ (x i, u i))) =
        τs.move (List.ofFn (fun i : Fin (n + 1) ↦ (x i, u i))) := fun n ↦ by
    induction n with
    | zero =>
      have hx0 : (x 0).val ∈ U 0 := by
        rw [hUn_eq 0]
        exact ⟨⟨mem_liftSubspaceOpen (hxu 0), mem_iInter.mp (hs_eq ▸ (x 0).property) 0⟩, trivial⟩
      exact ⟨hx0, hraw_eq 0 hx0⟩
    | succ k ih =>
      have hxk_prev :
          (x (k + 1)).val ∈ τX.move (List.ofFn (fun i : Fin (k + 1) ↦ ((x i).val, U i))) := by
        have h1 : x (k + 1) ∈ rawMove (List.ofFn (fun i : Fin (k + 1) ↦ (x i, u i))) :=
          ih.2 ▸ hstep k (hxu (k + 1))
        rwa [← hsim (k + 1)]
      have hxk : (x (k + 1)).val ∈ U (k + 1) := by
        rw [hUn_eq (k + 1)]
        exact ⟨⟨mem_liftSubspaceOpen (hxu (k + 1)),
          mem_iInter.mp (hs_eq ▸ (x (k + 1)).property) (k + 1)⟩,
          by simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]; exact hxk_prev⟩
      exact ⟨hxk, hraw_eq (k + 1) hxk⟩
  have hUX_step : ∀ n, U (n + 1) ≤ τX.move (List.ofFn (fun i : Fin (n + 1) ↦ ((x i).val, U i))) :=
    fun n ↦ by rw [hUn_eq (n + 1)]; simp
  obtain ⟨z, hz⟩ := hτX (fun n ↦ (x n).val) U (fun n ↦ (hU_valid n).1) hUX_step
  have hzs : z ∈ s := hs_eq ▸ mem_iInter.mpr fun n ↦ by
    have hleU : τX.move (List.ofFn (fun i : Fin (n + 1) ↦ ((x i).val, U i))) ≤ U n := by
      rw [List.ofFn_succ', List.concat_eq_append]
      exact τX.move_concat_le _ (x n).val (U n) (hU_valid n).1
    exact (hUn_eq n ▸ inf_le_left.trans inf_le_right : U n ≤ G n) (hleU (mem_iInter.mp hz n))
  refine ⟨⟨z, hzs⟩, mem_iInter.mpr fun n ↦ ?_⟩
  rw [← (hU_valid n).2]
  change z ∈ τX.move (choquetScanMoves stepFn (List.ofFn (fun i : Fin (n + 1) ↦ (x i, u i))))
  rw [hsim (n + 1)]; exact mem_iInter.mp hz n

/-- Every open subset of a strong Choquet space is a strong Choquet space in the subspace
topology. -/
theorem IsOpen.isStrongChoquetSpace [IsStrongChoquetSpace X] {s : Set X} (hs : IsOpen s) :
    IsStrongChoquetSpace s :=
  hs.isGδ.isStrongChoquetSpace

end Subspaces

namespace TopologicalSpace

section Witnesses

/-- The Euclidean plane $\mathbb{R} \times \mathbb{R}$ is a strong Choquet space. -/
theorem isStrongChoquetSpace_real_prod_real : IsStrongChoquetSpace (ℝ × ℝ) :=
  inferInstance

/-- The Euclidean plane $\mathbb{R} \times \mathbb{R}$ is a Choquet space. -/
theorem isChoquetSpace_real_prod_real : IsChoquetSpace (ℝ × ℝ) :=
  inferInstance

/-- The open unit interval $(0, 1) \subseteq \mathbb{R}$ is a nontrivial subtype. -/
theorem nontrivial_Ioo_zero_one : Nontrivial (Set.Ioo (0 : ℝ) 1) :=
  ⟨⟨1 / 3, by norm_num⟩, ⟨2 / 3, by norm_num⟩, by norm_num [Subtype.ext_iff]⟩

/-- The open unit interval $(0, 1) \subseteq \mathbb{R}$ is a strong Choquet space in the subspace
topology. -/
theorem isStrongChoquetSpace_Ioo_zero_one : IsStrongChoquetSpace (Set.Ioo (0 : ℝ) 1) :=
  isOpen_Ioo.isStrongChoquetSpace

/-- The open unit interval $(0, 1) \subseteq \mathbb{R}$ is a Choquet space in the subspace
topology. -/
theorem isChoquetSpace_Ioo_zero_one : IsChoquetSpace (Set.Ioo (0 : ℝ) 1) :=
  isOpen_Ioo.isChoquetSpace

/-- The space $\mathbb{Q}$ of rational numbers is not a strong Choquet space. -/
theorem not_isStrongChoquetSpace_rat : ¬ IsStrongChoquetSpace ℚ :=
  fun _ ↦ not_isChoquetSpace_rat inferInstance

end Witnesses

end TopologicalSpace
