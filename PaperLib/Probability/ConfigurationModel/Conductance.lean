module

public import PaperLib.Probability.ConfigurationModel.CutCounting
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
public import Mathlib.Combinatorics.SimpleGraph.Diam

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Configuration Model Conductance, Connectedness, Diameter, and Vertex Splitting

Simple-graph cut comparison with erased-edge loss, uniform multigraph conductance lower bounds,
$O(1 / L)$ zero-cut connectedness, deterministic conductance-to-diameter bounds, uniform
$O(\log n)$ diameter for bounded maximum degree and polynomial/linear stub volume, and
vertex-splitting / quotient diameter contraction for $\mathbb{CM}(\mathbf{d})$.

## Main declarations

- **Simple-graph cuts**: `simpleCutCount`, `simpleCutCount_toSimpleGraph_le_cutStubCount`,
  `cutStubCount_le_simpleCutCount_add_erasedEdgeLoss`,
  `cutStubCount_eq_zero_iff_simpleCutCount_eq_zero`, `connected_iff_forall_simpleCutCount_pos`.
- **Conductance & connectedness**: `HasConductance`, `hasConductance_iff`,
  `hasConductance_iff_forall_proper`, `connected_of_conductance`, `connected_of_hasConductance`,
  `configProb_not_hasConductance_le`, `configProb_hasConductance_tendsto_one`,
  `configProb_not_connected_le`, `configProb_not_connected_le_div_card`,
  `configProb_connected_tendsto_one`.
- **Conductance-to-diameter**: `edist_le_of_conductance`, `diam_le_of_conductance`,
  `diam_real_le_of_conductance`, `edist_le_of_hasConductance`, `diam_le_of_hasConductance`,
  `diam_real_le_of_hasConductance`, `configProb_diam_le_of_poly_volume`,
  `configProb_diam_le_of_linear_volume`, `configProb_diam_le_of_bounded_degree`.
- **Vertex splitting & quotient contraction**: `quotientConfigEquiv`,
  `configProb_quotientConfigEquiv`, `edist_quotientConfigEquiv_le`, `ediam_quotientConfigEquiv_le`,
  `diam_quotientConfigEquiv_le`, `SplitVertex`, `splitDegree`, `splitDegree_mem_three_to_five`,
  `degreeSequenceSum_splitDegree`, `card_splitVertex_le`, `splitStubEquiv`, `splitConfigEquiv`,
  `configProb_splitConfigEquiv`, `edist_splitConfigEquiv_le`, `ediam_splitConfigEquiv_le`,
  `dist_splitConfigEquiv_le_diam`, `diam_splitConfigEquiv_le`.
- **Non-vacuity**: `exists_hasConductance_pos_fin_two`, `exists_not_hasConductance_fin_four`,
  `exists_splitVertex_fin_two`.
-/

@[expose] public section

namespace ProbabilityTheory.ConfigurationModel

open Finset Filter
open scoped Nat Topology

/-! ### 1. Simple-Graph Cut Counts and Multigraph Conductance -/

section SimpleCutAndConductance

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Number of simple-graph cut edges $e_G(A, A^c)$ between $A$ and $A^c$ in a simple graph $G$. -/
def simpleCutCount (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V) : ℕ :=
  #((A ×ˢ Aᶜ).filter (fun p : V × V ↦ G.Adj p.1 p.2))

theorem simpleCutCount_def (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V) :
    simpleCutCount G A = #((A ×ˢ Aᶜ).filter (fun p : V × V ↦ G.Adj p.1 p.2)) := rfl

@[simp] theorem simpleCutCount_empty (G : SimpleGraph V) [DecidableRel G.Adj] :
    simpleCutCount G (∅ : Finset V) = 0 := by simp [simpleCutCount]

@[simp] theorem simpleCutCount_univ (G : SimpleGraph V) [DecidableRel G.Adj] :
    simpleCutCount G (Finset.univ : Finset V) = 0 := by simp [simpleCutCount]

/-- Simple cut symmetry: $e_G(A^c, A) = e_G(A, A^c)$. -/
@[simp] theorem simpleCutCount_compl (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V) :
    simpleCutCount G Aᶜ = simpleCutCount G A := by
  rw [simpleCutCount_def, simpleCutCount_def]
  refine Finset.card_bij (fun p _ ↦ (p.2, p.1)) ?_
    (fun ⟨_, _⟩ _ ⟨_, _⟩ _ h ↦ Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1) ?_
  · intro ⟨u, v⟩ hp; obtain ⟨hmem, hadj⟩ := Finset.mem_filter.mp hp
    obtain ⟨hu, hv⟩ := Finset.mem_product.mp hmem
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨by simpa using hv, by simpa using hu⟩, hadj.symm⟩
  · intro ⟨u, v⟩ hp; obtain ⟨hmem, hadj⟩ := Finset.mem_filter.mp hp
    obtain ⟨hu, hv⟩ := Finset.mem_product.mp hmem
    exact ⟨(v, u), Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨hv, by simpa using hu⟩, hadj.symm⟩, rfl⟩

/-- Every erased simple-graph cut edge is witnessed by at least one crossing stub:
$e_{G(C)}(A, A^c) \le e^{\mathrm{full}}_C(A, A^c)$. -/
theorem simpleCutCount_toSimpleGraph_le_cutStubCount {d : V → ℕ} (C : Configuration d)
    (A : Finset V) : simpleCutCount C.toSimpleGraph A ≤ cutStubCount C A := by
  rw [simpleCutCount_def, cutStubCount_def]
  refine (Finset.card_le_card (t := (Finset.univ.filter
    (fun x : Stub d ↦ x.1 ∈ A ∧ (C x).1 ∉ A)).image (fun x ↦ (x.1, (C x).1))) ?_).trans
    Finset.card_image_le
  intro ⟨u, v⟩ hp; obtain ⟨hmem, hadj⟩ := Finset.mem_filter.mp hp
  obtain ⟨hu, hv⟩ := Finset.mem_product.mp hmem
  obtain ⟨_, s, hs⟩ := (Configuration.toSimpleGraph_adj C u v).mp hadj
  exact Finset.mem_image.mpr ⟨⟨u, s⟩, Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, hu, by rw [hs]; exact Finset.mem_compl.mp hv⟩, Prod.ext rfl hs⟩

private lemma sum_card_fiber_sub_one {α β : Type*} [DecidableEq β]
    (s : Finset α) (t : Finset β) (f : α → β) (hmaps : ∀ x ∈ s, f x ∈ t)
    (hpos : ∀ y ∈ t, 1 ≤ #(s.filter (fun x ↦ f x = y))) :
    ∑ y ∈ t, (#(s.filter (fun x ↦ f x = y)) - 1) + #t = #s := by
  rw [show #t = ∑ _y ∈ t, 1 by simp, ← Finset.sum_add_distrib,
    Finset.card_eq_sum_card_fiberwise hmaps]
  exact Finset.sum_congr rfl fun y hy ↦ Nat.sub_add_cancel (hpos y hy)

/-- Erased-edge comparison: $e^{\mathrm{full}}_C(A, A^c) \le e_{G(C)}(A, A^c) + R(C)$. -/
theorem cutStubCount_le_simpleCutCount_add_erasedEdgeLoss {d : V → ℕ} (C : Configuration d)
    (A : Finset V) : cutStubCount C A ≤ simpleCutCount C.toSimpleGraph A + C.erasedEdgeLoss := by
  classical
  let f : Stub d → V × V := fun x ↦ (x.1, (C x).1)
  let cross := Finset.univ.filter (fun x : Stub d ↦ x.1 ∈ A ∧ (C x).1 ∉ A)
  let dirE := Finset.univ.filter (fun p : V × V ↦ C.toSimpleGraph.Adj p.1 p.2)
  let cutE := (A ×ˢ Aᶜ).filter (fun p : V × V ↦ C.toSimpleGraph.Adj p.1 p.2)
  let cutEC := (Aᶜ ×ˢ A).filter (fun p : V × V ↦ C.toSimpleGraph.Adj p.1 p.2)
  let fib (p : V × V) : ℕ := #(Finset.univ.filter (fun x : Stub d ↦ f x = p))
  have hcross_im : ∀ x ∈ cross, f x ∈ cutE := fun x hx ↦ by
    obtain ⟨h1, h2⟩ := (Finset.mem_filter.mp hx).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h1, Finset.mem_compl.mpr h2⟩,
      (Configuration.toSimpleGraph_adj C x.1 (C x).1).mpr ⟨fun h ↦ h2 (h ▸ h1), x.2, rfl⟩⟩
  have hfib_eq : ∀ p ∈ cutE, #(cross.filter (fun x ↦ f x = p)) = fib p := fun ⟨u, v⟩ hp ↦ by
    obtain ⟨hu, hv⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hp).1
    refine congrArg Finset.card (by
      ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, cross, f]
      exact ⟨fun h ↦ h.2, fun hfx ↦
        ⟨⟨(Prod.mk.inj hfx).1 ▸ hu, (Prod.mk.inj hfx).2 ▸ Finset.mem_compl.mp hv⟩, hfx⟩⟩)
  have hdir_pos : ∀ p ∈ dirE, 1 ≤ fib p := fun ⟨u, v⟩ hp ↦ by
    obtain ⟨_, s, hs⟩ := (Configuration.toSimpleGraph_adj C u v).mp (Finset.mem_filter.mp hp).2
    exact Finset.card_pos.mpr ⟨⟨u, s⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Prod.ext rfl hs⟩⟩
  have hcut_sub : cutE ⊆ dirE :=
    fun p hp ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩
  have hcutC_sub : cutEC ⊆ dirE :=
    fun p hp ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩
  have hsum_cross : ∑ p ∈ cutE, (fib p - 1) + #cutE = #cross := by
    have h := sum_card_fiber_sub_one cross cutE f hcross_im fun p hp ↦
      (hfib_eq p hp).symm ▸ hdir_pos p (hcut_sub hp)
    rwa [Finset.sum_congr rfl fun p hp ↦ by rw [hfib_eq p hp]] at h
  have hsymm_fib : ∀ p : V × V, fib (p.2, p.1) = fib p := fun ⟨u, v⟩ ↦ by
    refine Finset.card_bij (fun x _ ↦ C x) ?_ (fun _ _ _ _ h ↦ C.injective h) ?_
    · intro x hx; obtain ⟨h1, h2⟩ := Prod.mk.inj (Finset.mem_filter.mp hx).2
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, Prod.ext h2 (by dsimp only [f]; rw [C.apply_apply, h1])⟩
    · intro y hy; obtain ⟨h1, h2⟩ := Prod.mk.inj (Finset.mem_filter.mp hy).2
      exact ⟨C y, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        Prod.ext h2 (by dsimp only [f]; rw [C.apply_apply, h1])⟩, C.apply_apply y⟩
  have hsum_compl : ∑ p ∈ cutEC, (fib p - 1) = ∑ p ∈ cutE, (fib p - 1) := by
    refine Finset.sum_bij (fun p _ ↦ (p.2, p.1)) ?_
      (fun ⟨_, _⟩ _ ⟨_, _⟩ _ h ↦ Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1) ?_
      (fun ⟨u, v⟩ _ ↦ congrArg (· - 1) (hsymm_fib (v, u)))
    · intro ⟨u, v⟩ hp; obtain ⟨hmem, hadj⟩ := Finset.mem_filter.mp hp
      obtain ⟨hu, hv⟩ := Finset.mem_product.mp hmem
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hv, hu⟩, hadj.symm⟩
    · intro ⟨u, v⟩ hp; obtain ⟨hmem, hadj⟩ := Finset.mem_filter.mp hp
      obtain ⟨hu, hv⟩ := Finset.mem_product.mp hmem
      exact ⟨(v, u), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hv, hu⟩, hadj.symm⟩, rfl⟩
  have hdisj : Disjoint cutE cutEC := Finset.disjoint_left.mpr fun ⟨_, _⟩ h1 h2 ↦
    (Finset.mem_compl.mp (Finset.mem_product.mp (Finset.mem_filter.mp h2).1).1)
      (Finset.mem_product.mp (Finset.mem_filter.mp h1).1).1
  have htwo_le : 2 * ∑ p ∈ cutE, (fib p - 1) ≤ ∑ p ∈ dirE, (fib p - 1) := by
    rw [two_mul]
    nth_rw 2 [← hsum_compl]
    rw [← Finset.sum_union hdisj]
    exact Finset.sum_le_sum_of_subset (Finset.union_subset hcut_sub hcutC_sub)
  have hdir_sum : ∑ p ∈ dirE, (fib p - 1) + #dirE ≤ degreeSequenceSum d := by
    let Sdir := Finset.univ.filter (fun x : Stub d ↦ f x ∈ dirE)
    have hfib_S : ∀ p ∈ dirE, #(Sdir.filter (fun x ↦ f x = p)) = fib p := fun p hp ↦
      congrArg Finset.card (by
        ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Sdir]
        exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ hp, h⟩⟩)
    have h := sum_card_fiber_sub_one Sdir dirE f (fun _ hx ↦ (Finset.mem_filter.mp hx).2)
      fun p hp ↦ (hfib_S p hp).symm ▸ hdir_pos p hp
    rw [Finset.sum_congr rfl fun p hp ↦ by rw [hfib_S p hp]] at h
    rw [h]; exact (Finset.card_filter_le _ _).trans_eq (by rw [Finset.card_univ, card_stub])
  have hdirE : #dirE = 2 * C.toSimpleGraph.edgeFinset.card := by
    rw [← SimpleGraph.sum_degrees_eq_twice_card_edges]
    have hdir : dirE =
        Finset.univ.biUnion (fun u : V ↦ (C.toSimpleGraph.neighborFinset u).image (u, ·)) := by
      ext ⟨u, v⟩; simp [dirE]
    rw [hdir, Finset.card_biUnion]
    · exact Finset.sum_congr rfl fun u _ ↦ by
        rw [Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).2),
          SimpleGraph.card_neighborFinset_eq_degree]
    · intro u₁ _ u₂ _ hne; rw [Function.onFun, Finset.disjoint_left]; rintro ⟨_, _⟩ h1 h2
      obtain ⟨_, _, h1'⟩ := Finset.mem_image.mp h1; obtain ⟨_, _, h2'⟩ := Finset.mem_image.mp h2
      exact hne ((Prod.mk.inj h1').1.trans (Prod.mk.inj h2').1.symm)
  obtain ⟨m, hm⟩ := show Even (degreeSequenceSum d) by rw [← card_stub]; exact C.even_card
  have hloss : 2 * C.erasedEdgeLoss = degreeSequenceSum d - #dirE := by
    have hm' : degreeSequenceSum d = 2 * m := by omega
    rw [Configuration.erasedEdgeLoss_def, hdirE, hm', Nat.mul_div_right _ (by decide : 0 < 2)]
    have := hm' ▸ C.card_edgeFinset_toSimpleGraph_le; omega
  change #cross ≤ #cutE + C.erasedEdgeLoss; omega

/-- Zero-cut equivalence: $e^{\mathrm{full}}_C(A, A^c) = 0 \iff e_{G(C)}(A, A^c) = 0$. -/
theorem cutStubCount_eq_zero_iff_simpleCutCount_eq_zero {d : V → ℕ} (C : Configuration d)
    (A : Finset V) : cutStubCount C A = 0 ↔ simpleCutCount C.toSimpleGraph A = 0 := by
  refine ⟨fun h ↦ Nat.eq_zero_of_le_zero
    ((simpleCutCount_toSimpleGraph_le_cutStubCount C A).trans_eq h), fun h ↦ ?_⟩
  rw [cutStubCount_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro x hx; obtain ⟨hx1, hx2⟩ := (Finset.mem_filter.mp hx).2
  have hadj : C.toSimpleGraph.Adj x.1 (C x).1 :=
    (Configuration.toSimpleGraph_adj C x.1 (C x).1).mpr ⟨fun heq ↦ hx2 (heq ▸ hx1), x.2, rfl⟩
  have hpos : 0 < simpleCutCount C.toSimpleGraph A := simpleCutCount_def C.toSimpleGraph A ▸
    Finset.card_pos.mpr ⟨(x.1, (C x).1), Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨hx1, Finset.mem_compl.mpr hx2⟩, hadj⟩⟩
  omega

/-- A finite simple graph on $|V| \ge 2$ vertices is connected iff every nonempty proper subset
$A \subsetneq V$ has $e_G(A, A^c) > 0$. -/
theorem connected_iff_forall_simpleCutCount_pos (G : SimpleGraph V) [DecidableRel G.Adj]
    (hV : 2 ≤ Fintype.card V) :
    G.Connected ↔ ∀ A : Finset V, A.Nonempty → A ≠ Finset.univ → 0 < simpleCutCount G A := by
  classical
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  refine ⟨fun hconn A ⟨u, hu⟩ hAu ↦ ?_, fun hcut ↦ ⟨fun u v ↦ ?_⟩⟩
  · have hAc : Aᶜ.Nonempty := by
      by_contra h; rw [Finset.not_nonempty_iff_eq_empty, Finset.compl_eq_empty_iff] at h
      exact hAu h
    obtain ⟨v, hv⟩ := hAc; obtain ⟨w⟩ := hconn u v
    have hstep : ∀ {a b : V} (p : G.Walk a b), a ∈ A → b ∉ A →
        ∃ x ∈ A, ∃ y ∉ A, G.Adj x y := fun p ↦ by
      induction p with
      | nil => intro ha hb; exact absurd ha hb
      | @cons a c b hac p ih =>
        intro ha hb; exact if hc : c ∈ A then ih hc hb else ⟨a, ha, c, hc, hac⟩
    obtain ⟨x, hx, y, hy, hxy⟩ := hstep w hu (Finset.mem_compl.mp hv)
    exact simpleCutCount_def G A ▸ Finset.card_pos.mpr ⟨(x, y),
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx, Finset.mem_compl.mpr hy⟩, hxy⟩⟩
  · by_contra hnr
    let A : Finset V := Finset.univ.filter (fun w ↦ G.Reachable u w)
    have hA_ne : A.Nonempty :=
      ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, SimpleGraph.Reachable.rfl⟩⟩
    have hA_ne_univ : A ≠ Finset.univ :=
      fun h ↦ hnr (Finset.mem_filter.mp (h ▸ Finset.mem_univ v)).2
    obtain ⟨⟨x, y⟩, hxy⟩ :=
      Finset.card_pos.mp (simpleCutCount_def G A ▸ hcut A hA_ne hA_ne_univ)
    obtain ⟨hmem, hadj⟩ := Finset.mem_filter.mp hxy
    obtain ⟨hx, hy⟩ := Finset.mem_product.mp hmem
    exact Finset.mem_compl.mp hy (Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2.trans hadj.reachable⟩)

/-- Multigraph conductance lower bound $\phi^{\mathrm{full}}(C) > \phi$ on every nonempty subset
$A \subseteq V$ of stub volume at most $L(d) / 2$. -/
def HasConductance {d : V → ℕ} (C : Configuration d) (ϕ : ℝ) : Prop :=
  ∀ A : Finset V, A.Nonempty → 2 * stubVolume d A ≤ degreeSequenceSum d →
    ϕ * (stubVolume d A : ℝ) < (cutStubCount C A : ℝ)

noncomputable instance instDecidableHasConductance {d : V → ℕ} (C : Configuration d) (ϕ : ℝ) :
    Decidable (HasConductance C ϕ) := Classical.dec _

theorem hasConductance_def {d : V → ℕ} (C : Configuration d) (ϕ : ℝ) :
    HasConductance C ϕ ↔
      ∀ A : Finset V, A.Nonempty → 2 * stubVolume d A ≤ degreeSequenceSum d →
        ϕ * (stubVolume d A : ℝ) < (cutStubCount C A : ℝ) := Iff.rfl

@[simp] theorem hasConductance_iff {d : V → ℕ} (C : Configuration d) (ϕ : ℝ) :
    HasConductance C ϕ ↔
      ∀ A : Finset V, A.Nonempty → 2 * stubVolume d A ≤ degreeSequenceSum d →
        ϕ * (stubVolume d A : ℝ) < (cutStubCount C A : ℝ) := Iff.rfl

/-- Symmetric characterization of `HasConductance` over all nonempty proper subsets $A \subsetneq V$
using $\min(\mathrm{vol}_d(A), \mathrm{vol}_d(A^c))$ (when $\forall v, 1 \le d(v)$). -/
theorem hasConductance_iff_forall_proper {d : V → ℕ} (hd : ∀ v, 1 ≤ d v)
    (C : Configuration d) (ϕ : ℝ) :
    HasConductance C ϕ ↔
      ∀ A : Finset V, A.Nonempty → A ≠ Finset.univ →
        ϕ * (min (stubVolume d A) (stubVolume d Aᶜ) : ℕ) < (cutStubCount C A : ℝ) := by
  constructor
  · intro hC A hA hAu
    have hAc_ne : Aᶜ.Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty, Finset.compl_eq_empty_iff] at h; exact hAu h
    by_cases hle : stubVolume d A ≤ stubVolume d Aᶜ
    · rw [Nat.min_eq_left hle]; exact hC A hA (by have := stubVolume_add_compl d A; omega)
    · rw [Nat.min_eq_right (Nat.le_of_not_le hle), ← cutStubCount_compl]
      exact hC Aᶜ hAc_ne (by have := stubVolume_add_compl d A; omega)
  · intro hproper A hA hvol
    by_cases hAu : A = Finset.univ
    · subst hAu; obtain ⟨u, _⟩ := hA
      have hpos : 1 ≤ degreeSequenceSum d :=
        (hd u).trans (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ u))
      rw [stubVolume_univ] at hvol; omega
    · have hle : stubVolume d A ≤ stubVolume d Aᶜ := by have := stubVolume_add_compl d A; omega
      simpa [Nat.min_eq_left hle] using hproper A hA hAu

theorem hasConductance_mono {d : V → ℕ} {C : Configuration d} {ϕ₁ ϕ₂ : ℝ}
    (h12 : ϕ₁ ≤ ϕ₂) (hC : HasConductance C ϕ₂) : HasConductance C ϕ₁ := fun A hA hvol ↦
  lt_of_le_of_lt (mul_le_mul_of_nonneg_right h12 (Nat.cast_nonneg _)) (hC A hA hvol)

private lemma connected_of_pos_cuts {d : V → ℕ} {C : Configuration d} (hV : 2 ≤ Fintype.card V)
    (hpos : ∀ A : Finset V, A.Nonempty → 2 * stubVolume d A ≤ degreeSequenceSum d →
      0 < cutStubCount C A) : C.toSimpleGraph.Connected := by
  rw [connected_iff_forall_simpleCutCount_pos C.toSimpleGraph hV]
  intro A hA hAu
  have hAc_ne : Aᶜ.Nonempty := by
    by_contra h; rw [Finset.not_nonempty_iff_eq_empty, Finset.compl_eq_empty_iff] at h; exact hAu h
  have hcut : 0 < cutStubCount C A := by
    by_cases hv : 2 * stubVolume d A ≤ degreeSequenceSum d
    · exact hpos A hA hv
    · rw [← cutStubCount_compl]; exact hpos Aᶜ hAc_ne (by have := stubVolume_add_compl d A; omega)
  by_contra h0
  have hz := (cutStubCount_eq_zero_iff_simpleCutCount_eq_zero C A).mpr (Nat.eq_zero_of_not_pos h0)
  omega

/-- If every vertex has $d(v) \ge 1$ and $C$ has weak conductance at least $\phi > 0$,
then $G(C)$ is connected (for $|V| \ge 2$). -/
theorem connected_of_conductance {d : V → ℕ} {C : Configuration d} {ϕ : ℝ}
    (hV : 2 ≤ Fintype.card V) (hd : ∀ v, 1 ≤ d v) (hϕ : 0 < ϕ)
    (hC : ∀ A : Finset V, A.Nonempty → 2 * stubVolume d A ≤ degreeSequenceSum d →
      ϕ * (stubVolume d A : ℝ) ≤ (cutStubCount C A : ℝ)) : C.toSimpleGraph.Connected :=
  connected_of_pos_cuts hV fun A ⟨u, hu⟩ hv ↦ Nat.cast_pos.mp (lt_of_lt_of_le
    (mul_pos hϕ (Nat.cast_pos.mpr ((hd u).trans
      (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hu)))) (hC A ⟨u, hu⟩ hv))

/-- If `HasConductance C ϕ` holds with $\phi \ge 0$, then $G(C)$ is connected (for $|V| \ge 2$). -/
theorem connected_of_hasConductance {d : V → ℕ} {C : Configuration d} {ϕ : ℝ}
    (hV : 2 ≤ Fintype.card V) (hϕ : 0 ≤ ϕ) (hC : HasConductance C ϕ) :
    C.toSimpleGraph.Connected :=
  connected_of_pos_cuts hV fun A hA hv ↦
    Nat.cast_pos.mp (lt_of_le_of_lt (mul_nonneg hϕ (Nat.cast_nonneg _)) (hC A hA hv))

end SimpleCutAndConductance

/-! ### 2. Uniform Conductance Lower Bound for Minimum Degree ≥ 3 -/

section UniformConductance

private lemma card_filter_card_eq_choose {V : Type*} [Fintype V] (k : ℕ) :
    #(Finset.univ.filter (fun A : Finset V ↦ #A = k)) = (Fintype.card V).choose k := by
  classical
  rw [show Finset.univ.filter (fun A : Finset V ↦ #A = k) =
    (Finset.univ : Finset V).powersetCard k by ext A; simp [Finset.mem_powersetCard],
    Finset.card_powersetCard, Finset.card_univ]

private lemma sum_Icc_pow_le_two_mul {q : ℝ} (hq0 : 0 ≤ q) (hq : q ≤ 1 / 2) (a b : ℕ) :
    ∑ k ∈ Finset.Icc a b, q ^ k ≤ 2 * q ^ a := by
  by_cases hab : a ≤ b
  · have hIcc : Finset.Icc a b = (Finset.range (b + 1 - a)).image (· + a) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨k - a, by omega, by omega⟩, by rintro ⟨j, hj, rfl⟩; omega⟩
    have hsum : ∑ k ∈ Finset.Icc a b, q ^ k = q ^ a * ∑ j ∈ Finset.range (b + 1 - a), q ^ j := by
      rw [hIcc, Finset.sum_image (fun _ _ _ _ h ↦ by omega), Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [pow_add, mul_comm (q ^ j)]
    rw [hsum, geom_sum_eq (by linarith : q ≠ 1)]
    have hfrac : (q ^ (b + 1 - a) - 1) / (q - 1) ≤ 2 := by
      rw [show (q ^ (b + 1 - a) - 1) / (q - 1) = (1 - q ^ (b + 1 - a)) / (1 - q) by
        have : q - 1 ≠ 0 := by linarith
        have : 1 - q ≠ 0 := by linarith
        field_simp; ring, div_le_iff₀ (by linarith)]
      linarith [pow_nonneg hq0 (b + 1 - a)]
    exact (mul_le_mul_of_nonneg_left hfrac (pow_nonneg hq0 a)).trans_eq (mul_comm _ _)
  · rw [Finset.Icc_eq_empty hab, Finset.sum_empty]; positivity

private lemma fiber_entropy_sum_bound {V : Type*} [Fintype V] {d : V → ℕ}
    (hd : ∀ v : V, 3 ≤ d v) (hn1 : 1 ≤ Fintype.card V)
    {c : ℝ} (hc : 0 ≤ c) (f : Finset V → ℝ) {k : ℕ} (hk1 : 1 ≤ k)
    (hkK : 2 * (3 * k) ≤ degreeSequenceSum d)
    (hf : ∀ A : Finset V, #A = k → 2 * stubVolume d A ≤ degreeSequenceSum d →
      f A ≤ Real.sqrt 2 * Real.exp (-c * (degreeSequenceSum d : ℝ) *
        binaryEntropy ((stubVolume d A : ℝ) / (degreeSequenceSum d : ℝ)))) :
    ∑ A ∈ (Finset.univ.filter (fun A : Finset V ↦ A.Nonempty ∧
        2 * stubVolume d A ≤ degreeSequenceSum d)).filter (fun A ↦ #A = k), f A ≤
      Real.sqrt 2 * Real.exp ((1 / 3 - c) * (degreeSequenceSum d : ℝ) *
        binaryEntropy (3 * (k : ℝ) / (degreeSequenceSum d : ℝ))) := by
  classical
  set n := Fintype.card V; set L := degreeSequenceSum d
  have h3n : 3 * n ≤ L := by
    have hsum : ∑ _v : V, 3 ≤ ∑ v : V, d v := Finset.sum_le_sum fun v _ ↦ hd v
    simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul] at hsum
    change n * 3 ≤ L at hsum; omega
  have hL_pos : (0 : ℝ) < L := Nat.cast_pos.mpr (by omega)
  have hterm : ∀ A ∈ (Finset.univ.filter (fun A : Finset V ↦ A.Nonempty ∧
      2 * stubVolume d A ≤ L)).filter (fun A ↦ #A = k),
      f A ≤ Real.sqrt 2 * Real.exp (-c * (L : ℝ) * binaryEntropy (3 * (k : ℝ) / (L : ℝ))) :=
    fun A hA ↦ by
      obtain ⟨hbad, hcard⟩ := Finset.mem_filter.mp hA
      obtain ⟨_, hvol⟩ := (Finset.mem_filter.mp hbad).2
      have h3k : 3 * k ≤ stubVolume d A := by
        have := Finset.sum_le_sum (s := A) fun v _ ↦ hd v
        simp only [Finset.sum_const, smul_eq_mul, hcard] at this
        change k * 3 ≤ stubVolume d A at this; omega
      have hx1 : 3 * (k : ℝ) / (L : ℝ) ≤ (stubVolume d A : ℝ) / (L : ℝ) :=
        div_le_div_of_nonneg_right (by exact_mod_cast h3k) hL_pos.le
      have hx2 : (stubVolume d A : ℝ) / (L : ℝ) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ hL_pos two_pos]
        exact_mod_cast (by omega : stubVolume d A * 2 ≤ 1 * L)
      have hHm := binaryEntropy_mono_on ⟨by positivity, hx1.trans hx2⟩ ⟨by positivity, hx2⟩ hx1
      exact (hf A hcard hvol).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (by nlinarith [mul_le_mul_of_nonneg_left hHm (mul_nonneg hc hL_pos.le)])) (by positivity))
  have hfib_card : #((Finset.univ.filter (fun A : Finset V ↦ A.Nonempty ∧
      2 * stubVolume d A ≤ L)).filter (fun A ↦ #A = k)) ≤ n.choose k := by
    rw [← card_filter_card_eq_choose (V := V) k]
    exact Finset.card_le_card fun A hA ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hA).2⟩
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hfib_card) (by positivity)).trans ?_
  by_cases hkn : k ≤ n
  · have hch := choose_le_exp_volume_binaryEntropy hn1 h3n hk1 hkn (le_refl (3 * k)) hkK
    rw [show ((3 * k : ℕ) : ℝ) / (L : ℝ) = 3 * (k : ℝ) / (L : ℝ) by push_cast; ring] at hch
    refine (mul_le_mul_of_nonneg_right hch (by positivity)).trans_eq ?_
    rw [← mul_left_comm (Real.sqrt 2), ← Real.exp_add]; congr 2; ring
  · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, zero_mul]; positivity

private lemma two_mul_three_rpow_one_fifth_lt_three : 2 * (3 : ℝ) ^ (1 / 5 : ℝ) < 3 := by
  have hpow : ((2 * (3 : ℝ) ^ (1 / 5 : ℝ)) ^ (5 : ℕ)) < (3 : ℝ) ^ (5 : ℕ) := by
    rw [mul_pow, ← Real.rpow_natCast ((3 : ℝ) ^ (1 / 5 : ℝ)),
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3)]; norm_num
  by_contra hge; push Not at hge
  linarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 3) hge 5]

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Uniform conductance lower bound for minimum degree at least $3$: for any finite vertex set $V$
with stub counts $d(v) \ge 3$ and even total stub count $L = \sum_v d(v) \ge 9216$,
$\Pr_d(\neg\,\mathrm{HasConductance}\ C\ (1 / 100))
\le \sqrt{2}(3 L^{-1 / 10} + \frac{L}{6} \exp(-\frac{4}{15} \sqrt{L}))$. -/
theorem configProb_not_hasConductance_le {d : V → ℕ}
    (hd : ∀ v : V, 3 ≤ d v) (heven : Even (degreeSequenceSum d))
    (hL : 9216 ≤ degreeSequenceSum d) :
    configProb d (fun C ↦ ¬ HasConductance C conductanceEps) ≤
      Real.sqrt 2 * (3 * (degreeSequenceSum d : ℝ) ^ (-(1 / 10 : ℝ)) +
        ((degreeSequenceSum d : ℝ) / 6) *
          Real.exp (-(4 / 15 : ℝ) * Real.sqrt (degreeSequenceSum d))) := by
  classical
  set n : ℕ := Fintype.card V; set L : ℕ := degreeSequenceSum d
  obtain ⟨m, hm⟩ := heven; have hm' : L = 2 * m := by omega
  have hn1 : 1 ≤ n := by
    by_contra h0; have hemp : IsEmpty V := Fintype.card_eq_zero_iff.mp (by omega : n = 0)
    have : L = 0 := by simp [L, degreeSequenceSum]
    omega
  set K : ℕ := L / 6
  set badSets := Finset.univ.filter (fun A : Finset V ↦ A.Nonempty ∧ 2 * stubVolume d A ≤ L)
  have hunion : configProb d (fun C ↦ ¬ HasConductance C conductanceEps) ≤
      ∑ A ∈ badSets,
        configProb d (fun C ↦ (cutStubCount C A : ℝ) ≤ conductanceEps * (stubVolume d A : ℝ)) := by
    refine (configProb_mono
      (Q := fun C ↦ ∃ A ∈ badSets,
        (cutStubCount C A : ℝ) ≤ conductanceEps * (stubVolume d A : ℝ)) fun C hC ↦ ?_).trans
      (configProb_biUnion_le badSets d _)
    rw [hasConductance_iff] at hC; push Not at hC
    obtain ⟨A, hA, hvol, hcut⟩ := hC
    exact ⟨A, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hA, hvol⟩, hcut⟩
  have hL_pos : (0 : ℝ) < L := Nat.cast_pos.mpr (by omega)
  have hpart : ∀ A ∈ badSets, #A ∈ Finset.Icc 1 K := fun A hA ↦ by
    obtain ⟨hne, hvol⟩ := (Finset.mem_filter.mp hA).2
    have h3k : 3 * #A ≤ stubVolume d A := by
      have := Finset.sum_le_sum (s := A) fun v _ ↦ hd v
      simp only [Finset.sum_const, smul_eq_mul] at this
      change #A * 3 ≤ stubVolume d A at this; omega
    exact Finset.mem_Icc.mpr ⟨Finset.card_pos.mpr hne, by omega⟩
  have hsum_A : ∑ A ∈ badSets,
      configProb d (fun C ↦ (cutStubCount C A : ℝ) ≤ conductanceEps * (stubVolume d A : ℝ)) ≤
      Real.sqrt 2 * ∑ k ∈ Finset.Icc 1 K,
        Real.exp (-(1 / 15 : ℝ) * (L : ℝ) * binaryEntropy (3 * (k : ℝ) / (L : ℝ))) := by
    rw [← Finset.sum_fiberwise_of_maps_to hpart, Finset.mul_sum]
    refine Finset.sum_le_sum fun k hk ↦ ?_
    obtain ⟨hk1, hkK⟩ := Finset.mem_Icc.mp hk
    refine (fiber_entropy_sum_bound hd hn1 (c := 2 / 5) (by norm_num) _ hk1 (by omega)
      fun A hcard hvol ↦ ?_).trans_eq (by congr 2; ring)
    have hs1 : 1 ≤ stubVolume d A := by
      have := Finset.sum_le_sum (s := A) fun v _ ↦ hd v
      simp only [Finset.sum_const, smul_eq_mul, hcard] at this
      change k * 3 ≤ stubVolume d A at this; omega
    simpa [neg_div, mul_assoc] using configProb_cutStubCount_le_eps_le hm' A hs1 hvol
  refine hunion.trans (hsum_A.trans (mul_le_mul_of_nonneg_left ?_ (by positivity)))
  set k₀ : ℕ := Nat.sqrt L
  have hsqrtL_ge : (96 : ℝ) ≤ Real.sqrt L := by
    rw [Real.le_sqrt (by norm_num) hL_pos.le]; linarith [show (9216 : ℝ) ≤ L by exact_mod_cast hL]
  have hk0_ge : 96 ≤ k₀ := Nat.le_sqrt.mpr (by omega)
  have hk0_le_K : k₀ ≤ K := by
    have hsq : k₀ * k₀ ≤ L := Nat.sqrt_le L
    have : 6 * k₀ ≤ k₀ * k₀ := by nlinarith
    omega
  have hk0_le_sqrt : (k₀ : ℝ) ≤ Real.sqrt L := by
    rw [Real.le_sqrt (Nat.cast_nonneg _) hL_pos.le, sq]
    exact_mod_cast Nat.sqrt_le L
  have hsqrt_lt_k0 : Real.sqrt L < (k₀ : ℝ) + 1 := by
    rw [Real.sqrt_lt' (by positivity)]
    have hlt' : (L : ℝ) < ((k₀ + 1 : ℕ) : ℝ) * ((k₀ + 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.lt_succ_sqrt L
    push_cast at hlt'; nlinarith
  have hsplit : Finset.Icc 1 K = Finset.Icc 1 k₀ ∪ Finset.Icc (k₀ + 1) K := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hdisj : Disjoint (Finset.Icc 1 k₀) (Finset.Icc (k₀ + 1) K) :=
    Finset.disjoint_left.mpr fun _ h1 h2 ↦ by
      have := (Finset.mem_Icc.mp h1).2; have := (Finset.mem_Icc.mp h2).1; omega
  rw [hsplit, Finset.sum_union hdisj]
  refine add_le_add ?_ ?_
  · set q : ℝ := (Real.sqrt L / 3) ^ (-(1 / 5 : ℝ))
    have hbase_ge : (32 : ℝ) ≤ Real.sqrt L / 3 := by linarith
    have hbase_pos : 0 < Real.sqrt L / 3 := by linarith
    have hq_pos : 0 < q := Real.rpow_pos_of_pos hbase_pos _
    have hq_le : q ≤ 1 / 2 := by
      have h32 : (32 : ℝ) ^ (-(1 / 5 : ℝ)) = 1 / 2 := by
        rw [show (32 : ℝ) = (2 : ℝ) ^ (5 : ℕ) by norm_num, ← Real.rpow_natCast,
          ← Real.rpow_mul two_pos.le]; norm_num [Real.rpow_neg_one]
      rw [← h32]; exact Real.rpow_le_rpow_of_nonpos (by norm_num) hbase_ge (by norm_num)
    have hterm_small : ∀ k ∈ Finset.Icc 1 k₀,
        Real.exp (-(1 / 15 : ℝ) * (L : ℝ) * binaryEntropy (3 * (k : ℝ) / (L : ℝ))) ≤ q ^ k :=
      fun k hk ↦ by
        obtain ⟨hk1, hkk0⟩ := Finset.mem_Icc.mp hk
        have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
        have hkx_pos : 0 < 3 * (k : ℝ) / (L : ℝ) := by positivity
        have hk_le_sq : (k : ℝ) ≤ Real.sqrt L := (Nat.cast_le.mpr hkk0).trans hk0_le_sqrt
        have hsq : Real.sqrt L * Real.sqrt L = (L : ℝ) := Real.mul_self_sqrt hL_pos.le
        have hkx_le : 3 * (k : ℝ) / (L : ℝ) ≤ 1 := by rw [div_le_one hL_pos]; nlinarith
        have hH_lb := neg_mul_log_le_binaryEntropy hkx_pos.le hkx_le
        have hlog_ge : Real.log (Real.sqrt L / 3) ≤ -Real.log (3 * (k : ℝ) / (L : ℝ)) := by
          rw [← Real.log_inv, inv_div]
          exact Real.log_le_log hbase_pos
            ((div_le_div_iff₀ (by norm_num : (0 : ℝ) < 3) (by positivity)).mpr (by nlinarith))
        have hq_pow : q ^ k = Real.exp (-((k : ℝ) / 5) * Real.log (Real.sqrt L / 3)) := by
          rw [← Real.rpow_natCast, Real.rpow_def_of_pos hq_pos, Real.log_rpow hbase_pos]
          congr 1; ring
        rw [hq_pow, Real.exp_le_exp]
        have h1 : ((k : ℝ) / 5) * (-Real.log (3 * (k : ℝ) / (L : ℝ))) ≤
            (1 / 15 : ℝ) * (L : ℝ) * binaryEntropy (3 * (k : ℝ) / (L : ℝ)) :=
          calc ((k : ℝ) / 5) * (-Real.log (3 * (k : ℝ) / (L : ℝ)))
              = (1 / 15 : ℝ) * (L : ℝ) * (-((3 * (k : ℝ) / (L : ℝ)) *
                  Real.log (3 * (k : ℝ) / (L : ℝ)))) := by field_simp; ring
            _ ≤ _ := mul_le_mul_of_nonneg_left hH_lb (by positivity)
        linarith [mul_le_mul_of_nonneg_left hlog_ge (show (0 : ℝ) ≤ (k : ℝ) / 5 by positivity)]
    have h2q : 2 * q ^ 1 ≤ 3 * (L : ℝ) ^ (-(1 / 10 : ℝ)) := by
      rw [pow_one]
      have hq_eq : q = (3 : ℝ) ^ (1 / 5 : ℝ) * (L : ℝ) ^ (-(1 / 10 : ℝ)) := by
        rw [show q = (Real.sqrt L / 3) ^ (-(1 / 5 : ℝ)) from rfl,
          Real.div_rpow (Real.sqrt_nonneg _) (by norm_num), Real.sqrt_eq_rpow,
          ← Real.rpow_mul hL_pos.le, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 3),
          div_inv_eq_mul, mul_comm]; congr 2; norm_num
      rw [hq_eq, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right two_mul_three_rpow_one_fifth_lt_three.le (by positivity)
    exact (Finset.sum_le_sum hterm_small).trans
      ((sum_Icc_pow_le_two_mul hq_pos.le hq_le 1 k₀).trans h2q)
  · have hterm_large : ∀ k ∈ Finset.Icc (k₀ + 1) K,
        Real.exp (-(1 / 15 : ℝ) * (L : ℝ) * binaryEntropy (3 * (k : ℝ) / (L : ℝ))) ≤
          Real.exp (-(4 / 15 : ℝ) * Real.sqrt L) := fun k hk ↦ by
      obtain ⟨hk_lo, hk_hi⟩ := Finset.mem_Icc.mp hk
      have hkx12 : 3 * (k : ℝ) / (L : ℝ) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ hL_pos two_pos]; exact_mod_cast (by omega : 3 * k * 2 ≤ 1 * L)
      have hH := two_mul_log_two_mul_le_binaryEntropy (by positivity) hkx12
      rw [Real.exp_le_exp]
      have hL_mul : (1 / 15 : ℝ) * (L : ℝ) * ((2 * Real.log 2) * (3 * (k : ℝ) / (L : ℝ))) =
          (2 * Real.log 2 / 5) * (k : ℝ) := by field_simp; ring
      have hk_gt_sq : Real.sqrt L ≤ (k : ℝ) := by
        have : ((k₀ + 1 : ℕ) : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk_lo
        push_cast at this; linarith
      have h1 : (4 / 15 : ℝ) * Real.sqrt L ≤ (2 * Real.log 2 / 5) * (k : ℝ) :=
        mul_le_mul (by linarith [Real.log_two_gt_d9]) hk_gt_sq (Real.sqrt_nonneg _) (by positivity)
      have h2 := mul_le_mul_of_nonneg_left hH
        (show (0 : ℝ) ≤ (1 / 15 : ℝ) * (L : ℝ) by positivity)
      linarith
    refine (Finset.sum_le_sum hterm_large).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have hcard : #(Finset.Icc (k₀ + 1) K) ≤ K := by rw [Nat.card_Icc]; omega
    have hK_le : (K : ℝ) ≤ (L : ℝ) / 6 := by
      linarith [show (6 : ℝ) * (K : ℝ) ≤ (L : ℝ) by exact_mod_cast Nat.mul_div_le L 6]
    exact (Nat.cast_le.mpr hcard).trans hK_le

/-- Uniform conductance convergence: for every $\varepsilon > 0$, there exists $N_0$ such that
for every $n \ge N_0$ and every stub-count sequence $d : \mathrm{Fin}\, n \to \mathbb{N}$ with
$d(i) \ge 3$ and even sum, $\Pr_d(\mathrm{HasConductance}\ C\ (1 / 100)) \ge 1 - \varepsilon$. -/
theorem configProb_hasConductance_tendsto_one :
    ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ (d : Fin n → ℕ),
      (∀ i, 3 ≤ d i) → Even (degreeSequenceSum d) →
        1 - ε ≤ configProb d (fun C ↦ HasConductance C conductanceEps) := by
  classical
  intro ε hε
  have htend1 : Tendsto (fun x : ℝ ↦ 3 * x ^ (-(1 / 10 : ℝ))) atTop (nhds 0) := by
    simpa using (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 10)).const_mul 3
  have htend2 : Tendsto (fun x : ℝ ↦ (x / 6) * Real.exp (-(4 / 15 : ℝ) * Real.sqrt x))
      atTop (nhds 0) := by
    have hupper : Tendsto (fun x : ℝ ↦ (60 : ℝ) * x ^ (-(1 / 2 : ℝ))) atTop (nhds 0) := by
      simpa using (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).const_mul 60
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx using by positivity
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      set u : ℝ := (4 / 15 : ℝ) * Real.sqrt x; have hu : 0 < u := by positivity
      have hexp : u ^ 3 / 6 ≤ Real.exp u := by
        have h := Real.sum_le_exp_of_nonneg hu.le 4
        rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
          Finset.sum_range_succ, Finset.sum_range_zero] at h
        norm_num [Nat.factorial] at h; linarith [show 0 ≤ 1 + u + u ^ 2 / 2 by positivity]
      have hinv : Real.exp (-(4 / 15 : ℝ) * Real.sqrt x) ≤ 6 / u ^ 3 := by
        rw [show -(4 / 15 : ℝ) * Real.sqrt x = -u by simp [u],
          Real.exp_neg, le_div_iff₀ (pow_pos hu 3), inv_mul_le_iff₀ (Real.exp_pos u)]; linarith
      have hsq2 : Real.sqrt x ^ 2 = x := Real.sq_sqrt hx.le
      rw [← show (60 : ℝ) / Real.sqrt x = 60 * x ^ (-(1 / 2 : ℝ)) by
        rw [Real.rpow_neg hx.le, ← Real.sqrt_eq_rpow, div_eq_mul_inv]]
      calc (x / 6) * Real.exp (-(4 / 15 : ℝ) * Real.sqrt x)
          ≤ (x / 6) * (6 / u ^ 3) := mul_le_mul_of_nonneg_left hinv (by positivity)
        _ = (3375 / 64 : ℝ) / Real.sqrt x := by
            simp only [u]; have : Real.sqrt x ≠ 0 := by positivity
            field_simp; rw [hsq2]; ring
        _ ≤ 60 / Real.sqrt x := div_le_div_of_nonneg_right (by norm_num) (by positivity)
  have htend : Tendsto (fun x : ℝ ↦ Real.sqrt 2 *
      (3 * x ^ (-(1 / 10 : ℝ)) + (x / 6) * Real.exp (-(4 / 15 : ℝ) * Real.sqrt x)))
      atTop (nhds 0) := by simpa using (htend1.add htend2).const_mul (Real.sqrt 2)
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp (htend.eventually (gt_mem_nhds hε))
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt (max M 9216)
  refine ⟨N₁, fun n hn d hd heven ↦ ?_⟩
  have h3n : 3 * n ≤ degreeSequenceSum d := by
    have hsum : ∑ _i : Fin n, 3 ≤ ∑ i : Fin n, d i := Finset.sum_le_sum fun i _ ↦ hd i
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hsum
    change n * 3 ≤ degreeSequenceSum d at hsum; omega
  have hN1_9216 : 9216 < N₁ := by exact_mod_cast lt_of_le_of_lt (le_max_right _ _) hN₁
  have hL_ge_M : M ≤ (degreeSequenceSum d : ℝ) :=
    (lt_of_le_of_lt (le_max_left _ _) hN₁).le.trans (Nat.cast_le.mpr (by omega))
  have hcompl := configProb_compl d (fun C ↦ HasConductance C conductanceEps)
    (Configuration.nonempty_of_even heven)
  linarith [(configProb_not_hasConductance_le hd heven (by omega)).trans (hM _ hL_ge_M).le]

end UniformConductance

/-! ### 3. Zero-Cut Connectedness for Arbitrary Stub Counts ≥ 3 -/

section ZeroCutConnectedness

private lemma choose_two_ratio_bound {m : ℕ} (hm : 500 ≤ m) :
    (m.choose 2 : ℝ) / ((2 * m).choose 4 : ℝ) ≤ 4 / ((2 * m : ℕ) : ℝ) ^ 2 := by
  have hm_r : (500 : ℝ) ≤ m := Nat.cast_le.mpr hm
  rw [show (4 : ℕ) = 2 * 2 by rfl, ← pairingCount_ratio_eq_choose_div (by omega),
    show pairingCount 2 = 3 by decide, Nat.cast_ofNat, mul_div_assoc]
  refine (mul_le_mul_of_nonneg_left (pairingCount_sub_div_pairingCount_le (by omega))
    (by norm_num)).trans ?_
  rw [Nat.cast_ofNat, Nat.cast_mul, Nat.cast_ofNat, ← div_eq_mul_inv,
    div_le_div_iff₀ (by nlinarith) (by positivity)]; nlinarith

private lemma choose_three_ratio_bound {m : ℕ} (hm : 500 ≤ m) :
    (m.choose 3 : ℝ) / ((2 * m).choose 6 : ℝ) ≤ 20 / ((2 * m : ℕ) : ℝ) ^ 3 := by
  have hm_r : (500 : ℝ) ≤ m := Nat.cast_le.mpr hm
  have hpos_base : (0 : ℝ) < 2 * (m : ℝ) - 2 * 3 + 1 := by linarith
  rw [show (6 : ℕ) = 2 * 3 by rfl, ← pairingCount_ratio_eq_choose_div (by omega),
    show pairingCount 3 = 15 by decide, Nat.cast_ofNat, mul_div_assoc]
  refine (mul_le_mul_of_nonneg_left (pairingCount_sub_div_pairingCount_le (by omega))
    (by norm_num)).trans ?_
  rw [Nat.cast_ofNat, Nat.cast_mul, Nat.cast_ofNat, ← div_eq_mul_inv,
    div_le_div_iff₀ (pow_pos hpos_base 3) (by positivity)]
  nlinarith [sq_nonneg ((m : ℝ) - 500)]

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Zero-cut connectedness bound for arbitrary stub counts $d(v) \ge 3$ (with NO upper bound on
maximum degree): for $|V| \ge 2$, $d(v) \ge 3$ for all $v$, and even $L = \sum_v d(v)$,
$\Pr_d(\neg\, G(C).\mathrm{Connected}) \le 1000 / L$. -/
theorem configProb_not_connected_le {d : V → ℕ} (hV : 2 ≤ Fintype.card V)
    (hd : ∀ v : V, 3 ≤ d v) (heven : Even (degreeSequenceSum d)) :
    configProb d (fun C ↦ ¬ C.toSimpleGraph.Connected) ≤ 1000 / (degreeSequenceSum d : ℝ) := by
  classical
  set n : ℕ := Fintype.card V; set L : ℕ := degreeSequenceSum d
  have h3n : 3 * n ≤ L := by
    have hsum : ∑ _v : V, 3 ≤ ∑ v : V, d v := Finset.sum_le_sum fun v _ ↦ hd v
    simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul] at hsum
    change n * 3 ≤ L at hsum; omega
  have hL_pos : (0 : ℝ) < L := Nat.cast_pos.mpr (by omega)
  by_cases hL1000 : L < 1000
  · exact (configProb_le_one d _).trans
      ((one_le_div hL_pos).mpr (by exact_mod_cast (by omega : L ≤ 1000)))
  · push Not at hL1000
    obtain ⟨m, hm⟩ := heven; have hm' : L = 2 * m := by omega
    have hm500 : 500 ≤ m := by omega
    set K : ℕ := L / 6
    set badSets := Finset.univ.filter (fun A : Finset V ↦ A.Nonempty ∧ 2 * stubVolume d A ≤ L)
    have hunion : configProb d (fun C ↦ ¬ C.toSimpleGraph.Connected) ≤
        ∑ A ∈ badSets, configProb d (fun C ↦ cutStubCount C A = 0) := by
      refine (configProb_mono (Q := fun C ↦ ∃ A ∈ badSets, cutStubCount C A = 0) fun C hC ↦
        ?_).trans (configProb_biUnion_le badSets d _)
      rw [connected_iff_forall_simpleCutCount_pos C.toSimpleGraph hV] at hC
      push Not at hC; obtain ⟨A, hA, hAu, h0⟩ := hC
      have hcut0 := (cutStubCount_eq_zero_iff_simpleCutCount_eq_zero C A).mpr (Nat.le_zero.mp h0)
      by_cases hvol : 2 * stubVolume d A ≤ L
      · exact ⟨A, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hA, hvol⟩, hcut0⟩
      · have hAc_ne : Aᶜ.Nonempty := by
          by_contra h; rw [Finset.not_nonempty_iff_eq_empty, Finset.compl_eq_empty_iff] at h
          exact hAu h
        exact ⟨Aᶜ, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, hAc_ne, by have := stubVolume_add_compl d A; omega⟩,
          by rwa [cutStubCount_compl]⟩
    have hpart : ∀ A ∈ badSets, #A ∈ Finset.Icc 1 K := fun A hA ↦ by
      obtain ⟨hne, hvol⟩ := (Finset.mem_filter.mp hA).2
      have h3k : 3 * #A ≤ stubVolume d A := by
        have := Finset.sum_le_sum (s := A) fun v _ ↦ hd v
        simp only [Finset.sum_const, smul_eq_mul] at this
        change #A * 3 ≤ stubVolume d A at this; omega
      exact Finset.mem_Icc.mpr ⟨Finset.card_pos.mpr hne, by omega⟩
    rw [← Finset.sum_fiberwise_of_maps_to hpart] at hunion
    have hsplit12 : Finset.Icc 1 K = insert 1 (insert 2 (Finset.Icc 3 K)) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit12, Finset.sum_insert (by simp), Finset.sum_insert (by simp)] at hunion
    have hzero_le_antitone : ∀ (A : Finset V) (a₀ : ℕ), 2 * a₀ ≤ stubVolume d A + 1 →
        2 * stubVolume d A ≤ L → configProb d (fun C ↦ cutStubCount C A = 0) ≤
          (m.choose a₀ : ℝ) / ((2 * m).choose (2 * a₀) : ℝ) := fun A a₀ ha₀ hvol ↦ by
      by_cases hevA : Even (stubVolume d A)
      · obtain ⟨a, ha⟩ := hevA; have ha' : stubVolume d A = 2 * a := by omega
        rw [configProb_cutStubCount_eq_zero hm' A ha']
        exact pairingCount_ratio_antitone (by omega : a₀ ≤ a) (by omega)
      · have hemp : Finset.univ.filter (fun C : Configuration d ↦ cutStubCount C A = 0) = ∅ := by
          rw [Finset.filter_eq_empty_iff]; intro C _ h0
          have := cutStubCount_parity C A; rw [h0, Nat.sub_zero] at this; exact hevA this
        rw [configProb_def, hemp, Finset.card_empty, Nat.cast_zero, zero_div]; positivity
    have hk1_bd : ∑ A ∈ badSets.filter (fun A ↦ #A = 1),
        configProb d (fun C ↦ cutStubCount C A = 0) ≤ 4 / (3 * (L : ℝ)) := by
      have hterm : ∀ A ∈ badSets.filter (fun A ↦ #A = 1),
          configProb d (fun C ↦ cutStubCount C A = 0) ≤ 4 / (L : ℝ) ^ 2 := fun A hA ↦ by
        obtain ⟨hbad, hcard⟩ := Finset.mem_filter.mp hA
        have hs3 : 3 ≤ stubVolume d A := by
          have := Finset.sum_le_sum (s := A) fun v _ ↦ hd v
          simp only [Finset.sum_const, smul_eq_mul, hcard] at this
          change 1 * 3 ≤ stubVolume d A at this; omega
        exact (hzero_le_antitone A 2 (by omega) (Finset.mem_filter.mp hbad).2.2).trans
          (hm' ▸ choose_two_ratio_bound hm500)
      have hcard1 : #(badSets.filter (fun A ↦ #A = 1)) ≤ n := by
        rw [← Nat.choose_one_right n, ← card_filter_card_eq_choose (V := V) 1]
        exact Finset.card_le_card fun A hA ↦
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hA).2⟩
      refine (Finset.sum_le_sum hterm).trans ?_; rw [Finset.sum_const, nsmul_eq_mul]
      have hn_le : (n : ℝ) ≤ (L : ℝ) / 3 := by
        linarith [show (3 : ℝ) * (n : ℝ) ≤ (L : ℝ) by exact_mod_cast h3n]
      exact (mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr hcard1).trans hn_le)
        (by positivity)).trans_eq (by field_simp)
    have hk2_bd : ∑ A ∈ badSets.filter (fun A ↦ #A = 2),
        configProb d (fun C ↦ cutStubCount C A = 0) ≤ 10 / (9 * (L : ℝ)) := by
      have hterm : ∀ A ∈ badSets.filter (fun A ↦ #A = 2),
          configProb d (fun C ↦ cutStubCount C A = 0) ≤ 20 / (L : ℝ) ^ 3 := fun A hA ↦ by
        obtain ⟨hbad, hcard⟩ := Finset.mem_filter.mp hA
        have hs6 : 6 ≤ stubVolume d A := by
          have := Finset.sum_le_sum (s := A) fun v _ ↦ hd v
          simp only [Finset.sum_const, smul_eq_mul, hcard] at this
          change 2 * 3 ≤ stubVolume d A at this; omega
        exact (hzero_le_antitone A 3 (by omega) (Finset.mem_filter.mp hbad).2.2).trans
          (hm' ▸ choose_three_ratio_bound hm500)
      have hcard2 : (#(badSets.filter (fun A ↦ #A = 2)) : ℝ) ≤ (L : ℝ) ^ 2 / 18 := by
        have h1 : #(badSets.filter (fun A ↦ #A = 2)) ≤ n.choose 2 := by
          rw [← card_filter_card_eq_choose (V := V) 2]
          exact Finset.card_le_card fun A hA ↦
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hA).2⟩
        have h2 : (n.choose 2 : ℝ) ≤ (n : ℝ) ^ 2 / 2 := by
          rw [Nat.choose_two_right, Nat.cast_div (Nat.even_mul_pred_self n).two_dvd two_ne_zero,
            Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ n)]; norm_num
          nlinarith [Nat.cast_nonneg (α := ℝ) n]
        have h3 : (3 : ℝ) * (n : ℝ) ≤ (L : ℝ) := by exact_mod_cast h3n
        exact (Nat.cast_le.mpr h1).trans (h2.trans (by nlinarith))
      refine (Finset.sum_le_sum hterm).trans ?_; rw [Finset.sum_const, nsmul_eq_mul]
      exact (mul_le_mul_of_nonneg_right hcard2 (by positivity)).trans_eq (by field_simp; ring)
    have hk3_bd : ∑ k ∈ Finset.Icc 3 K, ∑ A ∈ badSets.filter (fun A ↦ #A = k),
        configProb d (fun C ↦ cutStubCount C A = 0) ≤ 100 / (L : ℝ) := by
      have hstep_k : ∀ k ∈ Finset.Icc 3 K,
          ∑ A ∈ badSets.filter (fun A ↦ #A = k), configProb d (fun C ↦ cutStubCount C A = 0) ≤
          Real.sqrt 2 *
            Real.exp (-(1 / 6 : ℝ) * (L : ℝ) * binaryEntropy (3 * (k : ℝ) / (L : ℝ))) :=
        fun k hk ↦ by
          obtain ⟨hk3, hkK⟩ := Finset.mem_Icc.mp hk
          refine (fiber_entropy_sum_bound hd (by omega) (c := 1 / 2) (by norm_num) _
            (by omega) (by omega) fun A _ _ ↦ ?_).trans_eq (by congr 2; ring)
          exact (configProb_cutStubCount_eq_zero_le (by omega) hm' A).trans_eq (by congr 2; ring)
      refine (Finset.sum_le_sum hstep_k).trans ?_; rw [← Finset.mul_sum]
      set k₁ : ℕ := Nat.floor ((L : ℝ) ^ (1 / 3 : ℝ))
      have hL1000_r : (1000 : ℝ) ≤ (L : ℝ) := Nat.cast_le.mpr hL1000
      have hcube10 : (10 : ℝ) ≤ (L : ℝ) ^ (1 / 3 : ℝ) := by
        rw [show (10 : ℝ) = (1000 : ℝ) ^ (1 / 3 : ℝ) by
          rw [show (1000 : ℝ) = (10 : ℝ) ^ (3 : ℕ) by norm_num, ← Real.rpow_natCast,
            ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 10)]; norm_num]
        exact Real.rpow_le_rpow (by norm_num) hL1000_r (by norm_num)
      have hk1_ge10 : 10 ≤ k₁ := Nat.le_floor (by exact_mod_cast hcube10)
      have hk1_le_r : (k₁ : ℝ) ≤ (L : ℝ) ^ (1 / 3 : ℝ) := Nat.floor_le (by positivity)
      have hr_lt_k1 : (L : ℝ) ^ (1 / 3 : ℝ) < (k₁ : ℝ) + 1 := Nat.lt_floor_add_one _
      have hk1_le_K : k₁ ≤ K := by
        have hcube : (k₁ : ℝ) ^ (3 : ℕ) ≤ (L : ℝ) :=
          (pow_le_pow_left₀ (Nat.cast_nonneg _) hk1_le_r 3).trans_eq
            (by rw [← Real.rpow_natCast, ← Real.rpow_mul hL_pos.le]; norm_num)
        have hnat_cube : k₁ ^ 3 ≤ L := by exact_mod_cast hcube
        have h6 : 6 * k₁ ≤ k₁ ^ 3 :=
          (Nat.mul_le_mul_right k₁ (by nlinarith : 6 ≤ k₁ * k₁)).trans_eq (by ring)
        omega
      have hsplit3 : Finset.Icc 3 K = insert 3 (Finset.Icc 4 k₁ ∪ Finset.Icc (k₁ + 1) K) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_union]; omega
      have hdisj3 : Disjoint (Finset.Icc 4 k₁) (Finset.Icc (k₁ + 1) K) :=
        Finset.disjoint_left.mpr fun _ h1 h2 ↦ by
          have := (Finset.mem_Icc.mp h1).2; have := (Finset.mem_Icc.mp h2).1; omega
      rw [hsplit3, Finset.sum_insert (by simp; omega), Finset.sum_union hdisj3]
      have hpow_bd : ∀ k : ℕ, 3 ≤ k → k ≤ k₁ →
          Real.exp (-(1 / 6 : ℝ) * (L : ℝ) * binaryEntropy (3 * (k : ℝ) / (L : ℝ))) ≤
            (3 * (k : ℝ) / (L : ℝ)) ^ ((k : ℝ) / 2) := fun k hk3 hkk1 ↦ by
        have hkx_pos : 0 < 3 * (k : ℝ) / (L : ℝ) := by positivity
        have hkx_le : 3 * (k : ℝ) / (L : ℝ) ≤ 1 := by
          rw [div_le_one hL_pos]; exact_mod_cast (by omega : 3 * k ≤ L)
        have hH := neg_mul_log_le_binaryEntropy hkx_pos.le hkx_le
        rw [Real.rpow_def_of_pos hkx_pos, Real.exp_le_exp]
        have hrew : -((1 / 6 : ℝ) * (L : ℝ)) *
            (-(3 * (k : ℝ) / (L : ℝ) * Real.log (3 * (k : ℝ) / (L : ℝ)))) =
            Real.log (3 * (k : ℝ) / (L : ℝ)) * ((k : ℝ) / 2) := by field_simp; ring
        linarith [mul_le_mul_of_nonneg_left hH
          (show (0 : ℝ) ≤ (1 / 6 : ℝ) * (L : ℝ) by positivity)]
      have ht3 : Real.exp (-(1 / 6 : ℝ) * (L : ℝ) *
          binaryEntropy (3 * ((3 : ℕ) : ℝ) / (L : ℝ))) ≤ 1 / (L : ℝ) := by
        refine (hpow_bd 3 le_rfl (by omega)).trans ?_
        rw [show 3 * ((3 : ℕ) : ℝ) / (L : ℝ) = 9 / (L : ℝ) by norm_num]
        have hle : (9 / (L : ℝ)) ^ ((3 : ℝ) / 2) ≤
            (9 / (L : ℝ)) * (9 / 1000 : ℝ) ^ (1 / 2 : ℝ) := by
          rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add (by positivity),
            Real.rpow_one]
          exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity)
            (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hL1000_r) (by norm_num))
            (by positivity)
        have hsq : (9 / 1000 : ℝ) ^ (1 / 2 : ℝ) ≤ 1 / 9 := by
          rw [← Real.sqrt_eq_rpow, Real.sqrt_le_left (by norm_num)]; norm_num
        exact hle.trans ((mul_le_mul_of_nonneg_left hsq (by positivity)).trans_eq (by ring))
      have ht4 : ∑ k ∈ Finset.Icc 4 k₁,
          Real.exp (-(1 / 6 : ℝ) * (L : ℝ) * binaryEntropy (3 * (k : ℝ) / (L : ℝ))) ≤
          10 / (L : ℝ) := by
        set r : ℝ := (3 * (L : ℝ) ^ (-(2 / 3 : ℝ))) ^ (1 / 2 : ℝ)
        have hL23 : (L : ℝ) ^ (-(2 / 3 : ℝ)) ≤ 1 / 100 := by
          rw [show (1 / 100 : ℝ) = (1000 : ℝ) ^ (-(2 / 3 : ℝ)) by
            rw [show (1000 : ℝ) = (10 : ℝ) ^ (3 : ℕ) by norm_num, ← Real.rpow_natCast,
              ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 10)]; norm_num [Real.rpow_neg]]
          exact Real.rpow_le_rpow_of_nonpos (by norm_num) hL1000_r (by norm_num)
        have hr_pos : 0 < r := by positivity
        have hr_sq : r ^ 2 = 3 * (L : ℝ) ^ (-(2 / 3 : ℝ)) := by
          simp only [r, ← Real.rpow_natCast,
            ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 3 * (L : ℝ) ^ (-(2 / 3 : ℝ)))]; norm_num
        have hr_le : r ≤ 1 / 2 := by
          nlinarith [show r ^ 2 ≤ (1 / 2 : ℝ) ^ 2 by rw [hr_sq]; linarith]
        have hterm4 : ∀ k ∈ Finset.Icc 4 k₁,
            Real.exp (-(1 / 6 : ℝ) * (L : ℝ) * binaryEntropy (3 * (k : ℝ) / (L : ℝ))) ≤ r ^ k :=
          fun k hk ↦ by
            obtain ⟨_, hkk1⟩ := Finset.mem_Icc.mp hk
            refine (hpow_bd k (by omega) hkk1).trans ?_
            have hk_le : (k : ℝ) ≤ (L : ℝ) ^ (1 / 3 : ℝ) :=
              (Nat.cast_le.mpr hkk1).trans hk1_le_r
            have hbase : 3 * (k : ℝ) / (L : ℝ) ≤ 3 * (L : ℝ) ^ (-(2 / 3 : ℝ)) :=
              calc 3 * (k : ℝ) / (L : ℝ)
                  ≤ 3 * (L : ℝ) ^ (1 / 3 : ℝ) / (L : ℝ) := by gcongr
                _ = 3 * ((L : ℝ) ^ (1 / 3 : ℝ) * (L : ℝ) ^ (-(1 : ℝ))) := by
                    rw [Real.rpow_neg_one, div_eq_mul_inv, mul_assoc]
                _ = 3 * (L : ℝ) ^ (-(2 / 3 : ℝ)) := by
                    rw [← Real.rpow_add hL_pos]; congr 2; norm_num
            have hrk : r ^ k = (3 * (L : ℝ) ^ (-(2 / 3 : ℝ))) ^ ((k : ℝ) / 2) := by
              simp only [r, ← Real.rpow_natCast,
                ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 3 * (L : ℝ) ^ (-(2 / 3 : ℝ)))]
              congr 1; ring
            rw [hrk]; exact Real.rpow_le_rpow (by positivity) hbase (by positivity)
        have h2r4 : 2 * r ^ 4 ≤ 10 / (L : ℝ) := by
          have hr4 : r ^ 4 = 9 * (L : ℝ) ^ (-(4 / 3 : ℝ)) := by
            rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hr_sq, mul_pow,
              ← Real.rpow_natCast ((L : ℝ) ^ (-(2 / 3 : ℝ))), ← Real.rpow_mul hL_pos.le]
            norm_num
          have hL43 : (L : ℝ) ^ (-(4 / 3 : ℝ)) ≤ (1 / 10 : ℝ) * (L : ℝ)⁻¹ := by
            rw [← Real.rpow_neg_one, show -(4 / 3 : ℝ) = -(1 / 3 : ℝ) + -(1 : ℝ) by norm_num,
              Real.rpow_add hL_pos]
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            rw [show (1 / 10 : ℝ) = (1000 : ℝ) ^ (-(1 / 3 : ℝ)) by
              rw [show (1000 : ℝ) = (10 : ℝ) ^ (3 : ℕ) by norm_num, ← Real.rpow_natCast,
                ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 10)]; norm_num [Real.rpow_neg_one]]
            exact Real.rpow_le_rpow_of_nonpos (by norm_num) hL1000_r (by norm_num)
          calc 2 * r ^ 4 = 18 * (L : ℝ) ^ (-(4 / 3 : ℝ)) := by rw [hr4]; ring
            _ ≤ 18 * ((1 / 10 : ℝ) * (L : ℝ)⁻¹) := mul_le_mul_of_nonneg_left hL43 (by norm_num)
            _ = (9 / 5 : ℝ) / (L : ℝ) := by ring
            _ ≤ 10 / (L : ℝ) := div_le_div_of_nonneg_right (by norm_num) hL_pos.le
        exact (Finset.sum_le_sum hterm4).trans
          ((sum_Icc_pow_le_two_mul hr_pos.le hr_le 4 k₁).trans h2r4)
      have ht5 : ∑ k ∈ Finset.Icc (k₁ + 1) K,
          Real.exp (-(1 / 6 : ℝ) * (L : ℝ) * binaryEntropy (3 * (k : ℝ) / (L : ℝ))) ≤
          50 / (L : ℝ) := by
        have hterm5 : ∀ k ∈ Finset.Icc (k₁ + 1) K,
            Real.exp (-(1 / 6 : ℝ) * (L : ℝ) * binaryEntropy (3 * (k : ℝ) / (L : ℝ))) ≤
              (1 / 2 : ℝ) ^ k := fun k hk ↦ by
          obtain ⟨_, hkK⟩ := Finset.mem_Icc.mp hk
          have hkx12 : 3 * (k : ℝ) / (L : ℝ) ≤ 1 / 2 := by
            rw [div_le_div_iff₀ hL_pos two_pos]; exact_mod_cast (by omega : 3 * k * 2 ≤ 1 * L)
          have hH := two_mul_log_two_mul_le_binaryEntropy (by positivity) hkx12
          rw [show (1 / 2 : ℝ) ^ k = Real.exp (-((k : ℝ) * Real.log 2)) by
            rw [one_div, inv_pow, Real.exp_neg, Real.exp_natCast_mul, Real.exp_log two_pos],
            Real.exp_le_exp]
          have hL_mul : (1 / 6 : ℝ) * (L : ℝ) * ((2 * Real.log 2) * (3 * (k : ℝ) / (L : ℝ))) =
              (k : ℝ) * Real.log 2 := by field_simp; ring
          linarith [mul_le_mul_of_nonneg_left hH
            (show (0 : ℝ) ≤ (1 / 6 : ℝ) * (L : ℝ) by positivity)]
        have h2pow : 2 * (1 / 2 : ℝ) ^ (k₁ + 1) ≤ 50 / (L : ℝ) := by
          have h2u : ∀ t : ℕ, 10 ≤ t → t ^ 3 ≤ 25 * 2 ^ t := fun t ht ↦ by
            induction t with
            | zero => omega
            | succ t ih =>
              by_cases h10 : 10 ≤ t
              · have hstep : (t + 1) ^ 3 ≤ 2 * t ^ 3 := by
                  obtain ⟨s, rfl⟩ : ∃ s, t = s + 10 := ⟨t - 10, by omega⟩
                  have : (s + 10 + 1) ^ 3 + (s ^ 3 + 27 * s ^ 2 + 237 * s + 669) =
                    2 * (s + 10) ^ 3 := by ring
                  omega
                exact hstep.trans
                  ((Nat.mul_le_mul_left 2 (ih h10)).trans_eq (by ring : 2 * (25 * 2 ^ t) = _))
              · obtain rfl : t = 9 := by omega
                decide
          have hLk1 : (L : ℝ) ≤ ((k₁ + 1 : ℕ) : ℝ) ^ (3 : ℕ) :=
            calc (L : ℝ) = ((L : ℝ) ^ (1 / 3 : ℝ)) ^ (3 : ℕ) := by
                  rw [← Real.rpow_natCast, ← Real.rpow_mul hL_pos.le]; norm_num
              _ ≤ ((k₁ + 1 : ℕ) : ℝ) ^ (3 : ℕ) :=
                  pow_le_pow_left₀ (by positivity) (by push_cast; exact hr_lt_k1.le) 3
          have hLk1_nat : L ≤ (k₁ + 1) ^ 3 := by exact_mod_cast hLk1
          have hL_le_r : (L : ℝ) ≤ 25 * (2 : ℝ) ^ (k₁ + 1) := by
            exact_mod_cast hLk1_nat.trans (h2u (k₁ + 1) (by omega))
          rw [one_div, inv_pow, le_div_iff₀ hL_pos]
          calc 2 * ((2 : ℝ) ^ (k₁ + 1))⁻¹ * (L : ℝ)
              ≤ 2 * ((2 : ℝ) ^ (k₁ + 1))⁻¹ * (25 * (2 : ℝ) ^ (k₁ + 1)) := by gcongr
            _ = 50 := by field_simp; ring
        exact (Finset.sum_le_sum hterm5).trans
          ((sum_Icc_pow_le_two_mul (by norm_num) (le_refl _) (k₁ + 1) K).trans h2pow)
      have hsq2 : Real.sqrt 2 ≤ 3 / 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
      refine (mul_le_mul hsq2 (add_le_add ht3 (add_le_add ht4 ht5))
        (by positivity) (by norm_num)).trans ?_
      rw [show (3 / 2 : ℝ) * (1 / (L : ℝ) + (10 / (L : ℝ) + 50 / (L : ℝ))) =
        (915 / 10 : ℝ) / (L : ℝ) by ring]
      exact div_le_div_of_nonneg_right (by norm_num) hL_pos.le
    refine hunion.trans ((add_le_add hk1_bd (add_le_add hk2_bd hk3_bd)).trans ?_)
    have : 0 < (L : ℝ)⁻¹ := inv_pos.mpr hL_pos
    rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, mul_inv, mul_inv]
    linarith

/-- Zero-cut connectedness bound in terms of $|V|$: $\Pr_d(\neg\, G(C).\mathrm{Connected}) \le
\frac{1000}{3 |V|}$. -/
theorem configProb_not_connected_le_div_card {d : V → ℕ} (hV : 2 ≤ Fintype.card V)
    (hd : ∀ v : V, 3 ≤ d v) (heven : Even (degreeSequenceSum d)) :
    configProb d (fun C ↦ ¬ C.toSimpleGraph.Connected) ≤ 1000 / (3 * (Fintype.card V : ℝ)) := by
  have h3n : 3 * Fintype.card V ≤ degreeSequenceSum d := by
    have hsum : ∑ _v : V, 3 ≤ ∑ v : V, d v := Finset.sum_le_sum fun v _ ↦ hd v
    simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul] at hsum
    change Fintype.card V * 3 ≤ degreeSequenceSum d at hsum; omega
  have hpos : (0 : ℝ) < 3 * (Fintype.card V : ℝ) := by
    have : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr (by omega); positivity
  exact (configProb_not_connected_le hV hd heven).trans
    (div_le_div_of_nonneg_left (by norm_num) hpos (by exact_mod_cast h3n))

/-- Uniform zero-cut connectedness convergence: for every $\varepsilon > 0$, there exists $N_0$
such that for all $n \ge N_0$ and all $d : \mathrm{Fin}\, n \to \mathbb{N}$ with $d(i) \ge 3$
and even sum, $\Pr_d(G(C).\mathrm{Connected}) \ge 1 - \varepsilon$. -/
theorem configProb_connected_tendsto_one :
    ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ (d : Fin n → ℕ),
      (∀ i, 3 ≤ d i) → Even (degreeSequenceSum d) →
        1 - ε ≤ configProb d (fun C ↦ C.toSimpleGraph.Connected) := by
  intro ε hε; obtain ⟨N, hN⟩ := exists_nat_gt (1000 / (3 * ε))
  refine ⟨max N 2, fun n hn d hd heven ↦ ?_⟩
  have h2n : 2 ≤ n := le_trans (le_max_right _ _) hn
  have hcompl := configProb_compl d (fun C ↦ C.toSimpleGraph.Connected)
    (Configuration.nonempty_of_even heven)
  have hle := configProb_not_connected_le_div_card (by rw [Fintype.card_fin]; exact h2n) hd heven
  rw [Fintype.card_fin] at hle
  have hN_le : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (le_trans (le_max_left _ _) hn)
  have hn_pos : (0 : ℝ) < 3 * (n : ℝ) := by have : (2 : ℝ) ≤ n := Nat.cast_le.mpr h2n; positivity
  have hdiv : 1000 / (3 * (n : ℝ)) ≤ ε := by
    rw [div_le_iff₀ hn_pos]; have h1 : 1000 / (3 * ε) < (n : ℝ) := lt_of_lt_of_le hN hN_le
    rw [div_lt_iff₀ (by positivity)] at h1; linarith
  linarith

end ZeroCutConnectedness

/-! ### 4. Deterministic Conductance-to-Diameter Bound and Logarithmic Diameter -/

section ConductanceToDiameter

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Deterministic conductance-to-diameter bound under weak conductance $\ge \phi > 0$:
every pair of vertices satisfies
$\mathrm{edist}_{G(C)}(u, v) \le 2 (\lfloor \frac{\log(L/2)}{\log(1 + \phi)} \rfloor + 1)$. -/
theorem edist_le_of_conductance {d : V → ℕ} {C : Configuration d} {ϕ : ℝ}
    (hV : 2 ≤ Fintype.card V) (hd : ∀ v, 1 ≤ d v) (hϕ : 0 < ϕ)
    (hC : ∀ A : Finset V, A.Nonempty → 2 * stubVolume d A ≤ degreeSequenceSum d →
      ϕ * (stubVolume d A : ℝ) ≤ (cutStubCount C A : ℝ))
    (u v : V) :
    C.toSimpleGraph.edist u v ≤
      (2 * (Nat.floor (Real.log ((degreeSequenceSum d : ℝ) / 2) / Real.log (1 + ϕ)) + 1) : ℕ) := by
  classical
  set G : SimpleGraph V := C.toSimpleGraph; set L : ℕ := degreeSequenceSum d
  set R : ℕ := Nat.floor (Real.log ((L : ℝ) / 2) / Real.log (1 + ϕ)) + 1
  have hL2 : 2 ≤ L := by
    have hsum : ∑ _w : V, 1 ≤ ∑ w : V, d w := Finset.sum_le_sum fun w _ ↦ hd w
    simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one] at hsum
    exact hV.trans hsum
  have hL_pos : (0 : ℝ) < L := Nat.cast_pos.mpr (by omega)
  have hlog1ϕ_pos : 0 < Real.log (1 + ϕ) := Real.log_pos (by linarith)
  let ball (x : V) (r : ℕ) : Finset V := Finset.univ.filter (fun w ↦ G.edist x w ≤ r)
  have hball_step : ∀ (x : V) (r : ℕ),
      cutStubCount C (ball x r) ≤ stubVolume d (ball x (r + 1)) - stubVolume d (ball x r) :=
    fun x r ↦ by
      have hsub : ball x r ⊆ ball x (r + 1) := fun w hw ↦ Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, (Finset.mem_filter.mp hw).2.trans (by exact_mod_cast Nat.le_succ r)⟩
      rw [← stubVolume_sdiff hsub, stubVolume_def, ← card_filter_stub_fst_mem, cutStubCount_def]
      refine Finset.card_le_card_of_injOn (fun s ↦ C s) ?_ (fun _ _ _ _ h ↦ C.injective h)
      intro s hs; obtain ⟨hs_in, hCs_out⟩ := (Finset.mem_filter.mp hs).2
      have hdist_s : G.edist x s.1 ≤ r := (Finset.mem_filter.mp hs_in).2
      have hadj : G.Adj s.1 (C s).1 :=
        (Configuration.toSimpleGraph_adj C s.1 (C s).1).mpr
          ⟨fun heq ↦ hCs_out (heq ▸ hs_in), s.2, rfl⟩
      have hdist_Cs : G.edist x (C s).1 ≤ (r + 1 : ℕ) :=
        calc G.edist x (C s).1 ≤ G.edist x s.1 + G.edist s.1 (C s).1 := G.edist_triangle
          _ = G.edist x s.1 + 1 := by rw [SimpleGraph.edist_eq_one_iff_adj.mpr hadj]
          _ ≤ (r : ℕ∞) + 1 := add_le_add_left hdist_s 1
          _ = ((r + 1 : ℕ) : ℕ∞) := by push_cast; rfl
      exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdist_Cs⟩, hCs_out⟩⟩)
  have hball_vol_gt : ∀ x : V, L < 2 * stubVolume d (ball x R) := fun x ↦ by
    by_contra hle; push Not at hle
    have hgrow : ∀ r : ℕ, r ≤ R → (1 + ϕ) ^ r ≤ (stubVolume d (ball x r) : ℝ) := fun r hr ↦ by
      induction r with
      | zero =>
        rw [pow_zero]
        have hx_mem : x ∈ ball x 0 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩
        exact_mod_cast (hd x).trans (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hx_mem)
      | succ r ih =>
        have hsub_r : ball x r ⊆ ball x R := fun w hw ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (Finset.mem_filter.mp hw).2.trans (by exact_mod_cast (by omega : r ≤ R))⟩
        have hvol_r : 2 * stubVolume d (ball x r) ≤ L :=
          (Nat.mul_le_mul_left 2 (stubVolume_mono hsub_r)).trans hle
        have hne_r : (ball x r).Nonempty := ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩⟩
        have hcut := hC (ball x r) hne_r hvol_r
        have hsub1 : ball x r ⊆ ball x (r + 1) := fun w hw ↦ Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, (Finset.mem_filter.mp hw).2.trans (by exact_mod_cast Nat.le_succ r)⟩
        have hstep_r : (cutStubCount C (ball x r) : ℝ) ≤
            (stubVolume d (ball x (r + 1)) : ℝ) - (stubVolume d (ball x r) : ℝ) := by
          rw [← Nat.cast_sub (stubVolume_mono hsub1)]; exact_mod_cast hball_step x r
        calc (1 + ϕ) ^ (r + 1) = (1 + ϕ) * (1 + ϕ) ^ r := by rw [pow_succ']
          _ ≤ (1 + ϕ) * (stubVolume d (ball x r) : ℝ) :=
              mul_le_mul_of_nonneg_left (ih (by omega)) (by linarith)
          _ ≤ (stubVolume d (ball x (r + 1)) : ℝ) := by linarith
    have hR_ge := hgrow R le_rfl
    have hR_gt : (L : ℝ) / 2 < (1 + ϕ) ^ R := by
      have hfl_lt : Real.log ((L : ℝ) / 2) / Real.log (1 + ϕ) < (R : ℝ) := by
        simp only [R, Nat.cast_add, Nat.cast_one]; exact Nat.lt_floor_add_one _
      have hmul : Real.log ((L : ℝ) / 2) < (R : ℝ) * Real.log (1 + ϕ) :=
        (div_lt_iff₀ hlog1ϕ_pos).mp hfl_lt
      calc (L : ℝ) / 2 = Real.exp (Real.log ((L : ℝ) / 2)) := (Real.exp_log (by positivity)).symm
        _ < Real.exp ((R : ℝ) * Real.log (1 + ϕ)) := Real.exp_lt_exp.mpr hmul
        _ = (1 + ϕ) ^ R := by rw [Real.exp_natCast_mul, Real.exp_log (by linarith)]
    linarith [show (2 : ℝ) * (stubVolume d (ball x R) : ℝ) ≤ (L : ℝ) by exact_mod_cast hle]
  have hinter : (ball u R ∩ ball v R).Nonempty := by
    by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hdisj : Disjoint (ball u R) (ball v R) := Finset.disjoint_iff_inter_eq_empty.mpr hemp
    have hvol_union : stubVolume d (ball u R ∪ ball v R) =
        stubVolume d (ball u R) + stubVolume d (ball v R) := by
      rw [stubVolume_def, stubVolume_def, stubVolume_def, Finset.sum_union hdisj]
    have := stubVolume_le_degreeSequenceSum d (ball u R ∪ ball v R)
    have := hball_vol_gt u; have := hball_vol_gt v; omega
  obtain ⟨w, hw⟩ := hinter; obtain ⟨hwu, hwv⟩ := Finset.mem_inter.mp hw
  calc G.edist u v ≤ G.edist u w + G.edist w v := G.edist_triangle
    _ = G.edist u w + G.edist v w := by rw [SimpleGraph.edist_comm (u := w) (v := v)]
    _ ≤ (R : ℕ∞) + (R : ℕ∞) := add_le_add (Finset.mem_filter.mp hwu).2 (Finset.mem_filter.mp hwv).2
    _ = ((2 * R : ℕ) : ℕ∞) := by push_cast; ring

theorem ediam_le_of_conductance {d : V → ℕ} {C : Configuration d} {ϕ : ℝ}
    (hV : 2 ≤ Fintype.card V) (hd : ∀ v, 1 ≤ d v) (hϕ : 0 < ϕ)
    (hC : ∀ A : Finset V, A.Nonempty → 2 * stubVolume d A ≤ degreeSequenceSum d →
      ϕ * (stubVolume d A : ℝ) ≤ (cutStubCount C A : ℝ)) :
    C.toSimpleGraph.ediam ≤
      (2 * (Nat.floor (Real.log ((degreeSequenceSum d : ℝ) / 2) / Real.log (1 + ϕ)) + 1) : ℕ) :=
  SimpleGraph.ediam_le_of_edist_le fun u v ↦ edist_le_of_conductance hV hd hϕ hC u v

theorem dist_le_of_conductance {d : V → ℕ} {C : Configuration d} {ϕ : ℝ}
    (hV : 2 ≤ Fintype.card V) (hd : ∀ v, 1 ≤ d v) (hϕ : 0 < ϕ)
    (hC : ∀ A : Finset V, A.Nonempty → 2 * stubVolume d A ≤ degreeSequenceSum d →
      ϕ * (stubVolume d A : ℝ) ≤ (cutStubCount C A : ℝ)) (u v : V) :
    C.toSimpleGraph.dist u v ≤
      2 * (Nat.floor (Real.log ((degreeSequenceSum d : ℝ) / 2) / Real.log (1 + ϕ)) + 1) :=
  ENat.toNat_le_of_le_natCast (edist_le_of_conductance hV hd hϕ hC u v)

theorem diam_le_of_conductance {d : V → ℕ} {C : Configuration d} {ϕ : ℝ}
    (hV : 2 ≤ Fintype.card V) (hd : ∀ v, 1 ≤ d v) (hϕ : 0 < ϕ)
    (hC : ∀ A : Finset V, A.Nonempty → 2 * stubVolume d A ≤ degreeSequenceSum d →
      ϕ * (stubVolume d A : ℝ) ≤ (cutStubCount C A : ℝ)) :
    C.toSimpleGraph.diam ≤
      2 * (Nat.floor (Real.log ((degreeSequenceSum d : ℝ) / 2) / Real.log (1 + ϕ)) + 1) :=
  ENat.toNat_le_of_le_natCast (ediam_le_of_conductance hV hd hϕ hC)

/-- Real-valued diameter bound $\mathrm{diam}(G(C)) \le \frac{2}{\log(1 + \phi)} \log L + 2$. -/
theorem diam_real_le_of_conductance {d : V → ℕ} {C : Configuration d} {ϕ : ℝ}
    (hV : 2 ≤ Fintype.card V) (hd : ∀ v, 1 ≤ d v) (hϕ : 0 < ϕ)
    (hC : ∀ A : Finset V, A.Nonempty → 2 * stubVolume d A ≤ degreeSequenceSum d →
      ϕ * (stubVolume d A : ℝ) ≤ (cutStubCount C A : ℝ)) :
    (C.toSimpleGraph.diam : ℝ) ≤
      2 / Real.log (1 + ϕ) * Real.log (degreeSequenceSum d) + 2 := by
  have hL2 : (2 : ℝ) ≤ degreeSequenceSum d := Nat.cast_le.mpr <| by
    have hsum : ∑ _w : V, 1 ≤ ∑ w : V, d w := Finset.sum_le_sum fun w _ ↦ hd w
    simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one] at hsum
    exact hV.trans hsum
  have hlog_pos : 0 < Real.log (1 + ϕ) := Real.log_pos (by linarith)
  have hfl := Nat.floor_le (div_nonneg (Real.log_nonneg (by linarith : 1 ≤
    (degreeSequenceSum d : ℝ) / 2)) hlog_pos.le)
  have hdiv := div_le_div_of_nonneg_right
    (Real.log_le_log (by linarith) (by linarith : (degreeSequenceSum d : ℝ) / 2 ≤
      degreeSequenceSum d)) hlog_pos.le
  have h1 := Nat.cast_le (α := ℝ).mpr (diam_le_of_conductance hV hd hϕ hC)
  push_cast at h1; linarith [show 2 * (Real.log (degreeSequenceSum d) / Real.log (1 + ϕ) + 1) =
    2 / Real.log (1 + ϕ) * Real.log (degreeSequenceSum d) + 2 by ring]

theorem edist_le_of_hasConductance {d : V → ℕ} {C : Configuration d} {ϕ : ℝ}
    (hV : 2 ≤ Fintype.card V) (hd : ∀ v, 1 ≤ d v) (hϕ : 0 < ϕ) (hC : HasConductance C ϕ) (u v : V) :
    C.toSimpleGraph.edist u v ≤
      (2 * (Nat.floor (Real.log ((degreeSequenceSum d : ℝ) / 2) / Real.log (1 + ϕ)) + 1) : ℕ) :=
  edist_le_of_conductance hV hd hϕ (fun A hA hv ↦ (hC A hA hv).le) u v

theorem ediam_le_of_hasConductance {d : V → ℕ} {C : Configuration d} {ϕ : ℝ}
    (hV : 2 ≤ Fintype.card V) (hd : ∀ v, 1 ≤ d v) (hϕ : 0 < ϕ) (hC : HasConductance C ϕ) :
    C.toSimpleGraph.ediam ≤
      (2 * (Nat.floor (Real.log ((degreeSequenceSum d : ℝ) / 2) / Real.log (1 + ϕ)) + 1) : ℕ) :=
  ediam_le_of_conductance hV hd hϕ (fun A hA hv ↦ (hC A hA hv).le)

theorem dist_le_of_hasConductance {d : V → ℕ} {C : Configuration d} {ϕ : ℝ}
    (hV : 2 ≤ Fintype.card V) (hd : ∀ v, 1 ≤ d v) (hϕ : 0 < ϕ) (hC : HasConductance C ϕ) (u v : V) :
    C.toSimpleGraph.dist u v ≤
      2 * (Nat.floor (Real.log ((degreeSequenceSum d : ℝ) / 2) / Real.log (1 + ϕ)) + 1) :=
  dist_le_of_conductance hV hd hϕ (fun A hA hv ↦ (hC A hA hv).le) u v

theorem diam_le_of_hasConductance {d : V → ℕ} {C : Configuration d} {ϕ : ℝ}
    (hV : 2 ≤ Fintype.card V) (hd : ∀ v, 1 ≤ d v) (hϕ : 0 < ϕ) (hC : HasConductance C ϕ) :
    C.toSimpleGraph.diam ≤
      2 * (Nat.floor (Real.log ((degreeSequenceSum d : ℝ) / 2) / Real.log (1 + ϕ)) + 1) :=
  diam_le_of_conductance hV hd hϕ (fun A hA hv ↦ (hC A hA hv).le)

theorem diam_real_le_of_hasConductance {d : V → ℕ} {C : Configuration d} {ϕ : ℝ}
    (hV : 2 ≤ Fintype.card V) (hd : ∀ v, 1 ≤ d v) (hϕ : 0 < ϕ) (hC : HasConductance C ϕ) :
    (C.toSimpleGraph.diam : ℝ) ≤ 2 / Real.log (1 + ϕ) * Real.log (degreeSequenceSum d) + 2 :=
  diam_real_le_of_conductance hV hd hϕ (fun A hA hv ↦ (hC A hA hv).le)

private lemma diam_bound_of_hasConductance_eps {n : ℕ} (hn3 : 3 ≤ n) {d : Fin n → ℕ}
    (hd : ∀ i, 3 ≤ d i) {C : Configuration d} (hC : HasConductance C conductanceEps) :
    C.toSimpleGraph.Connected ∧ 1 ≤ Real.log n ∧ (0 : ℝ) < degreeSequenceSum d ∧
      (C.toSimpleGraph.diam : ℝ) ≤
        2 / Real.log (101 / 100) * Real.log (degreeSequenceSum d) + 2 := by
  have hV : 2 ≤ Fintype.card (Fin n) := by rw [Fintype.card_fin]; omega
  have hd1 : ∀ i, 1 ≤ d i := fun i ↦ le_trans (by decide : 1 ≤ 3) (hd i)
  have hlogn : 1 ≤ Real.log n := (Real.log_exp 1).symm.trans_le <| Real.log_le_log (Real.exp_pos 1)
    (by linarith [Real.exp_one_lt_d9, show (3 : ℝ) ≤ n from Nat.cast_le.mpr hn3])
  have hL_pos : (0 : ℝ) < degreeSequenceSum d := by
    have hsum : ∑ _i : Fin n, 3 ≤ ∑ i : Fin n, d i := Finset.sum_le_sum fun i _ ↦ hd i
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hsum
    change n * 3 ≤ degreeSequenceSum d at hsum; exact Nat.cast_pos.mpr (by omega)
  have hdiam := diam_real_le_of_hasConductance hV hd1 conductanceEps_pos hC
  rw [show 1 + conductanceEps = (101 / 100 : ℝ) by rw [conductanceEps_def]; norm_num] at hdiam
  exact ⟨connected_of_hasConductance hV conductanceEps_pos.le hC, hlogn, hL_pos, hdiam⟩

/-- Uniform $O(\log n)$ diameter bound for polynomial stub volume $L(d) \le n^\kappa$. -/
theorem configProb_diam_le_of_poly_volume (κ : ℝ) :
    ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ (d : Fin n → ℕ),
      (∀ i, 3 ≤ d i) → Even (degreeSequenceSum d) → (degreeSequenceSum d : ℝ) ≤ (n : ℝ) ^ κ →
        1 - ε ≤ configProb d (fun C ↦ C.toSimpleGraph.Connected ∧
          (C.toSimpleGraph.diam : ℝ) ≤ (2 * κ / Real.log (101 / 100) + 2) * Real.log n) := by
  classical
  intro ε hε; obtain ⟨N₀, hN₀⟩ := configProb_hasConductance_tendsto_one ε hε
  refine ⟨max N₀ 3, fun n hn d hd heven hL ↦ (hN₀ n (le_trans (le_max_left _ _) hn) d hd
    heven).trans (@configProb_mono _ _ _ d (fun C ↦ HasConductance C conductanceEps) _ _ _
      fun C hC ↦ ?_)⟩
  have hn3 : 3 ≤ n := le_trans (le_max_right _ _) hn
  obtain ⟨hconn, hlogn, hL_pos, hdiam⟩ := diam_bound_of_hasConductance_eps hn3 hd hC
  have hlog101 : 0 < Real.log (101 / 100 : ℝ) := Real.log_pos (by norm_num)
  have hlogL : Real.log (degreeSequenceSum d) ≤ κ * Real.log n := by
    simpa [Real.log_rpow (Nat.cast_pos.mpr (by omega : 0 < n))] using Real.log_le_log hL_pos hL
  have hmul := mul_le_mul_of_nonneg_left hlogL (div_nonneg zero_le_two hlog101.le)
  have hrew : 2 / Real.log (101 / 100 : ℝ) * (κ * Real.log n) + 2 * Real.log n =
      (2 * κ / Real.log (101 / 100 : ℝ) + 2) * Real.log n := by ring
  exact ⟨hconn, by linarith⟩

/-- Uniform $O(\log n)$ diameter bound for linear stub volume $L(d) \le M n$. -/
theorem configProb_diam_le_of_linear_volume {M : ℝ} (hM : 3 ≤ M) :
    ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ (d : Fin n → ℕ),
      (∀ i, 3 ≤ d i) → Even (degreeSequenceSum d) → (degreeSequenceSum d : ℝ) ≤ M * (n : ℝ) →
        1 - ε ≤ configProb d (fun C ↦ C.toSimpleGraph.Connected ∧ (C.toSimpleGraph.diam : ℝ) ≤
          (2 / Real.log (101 / 100) + 4 + 2 * Real.log M / Real.log (101 / 100)) * Real.log n) := by
  classical
  intro ε hε; obtain ⟨N₀, hN₀⟩ := configProb_hasConductance_tendsto_one ε hε
  refine ⟨max N₀ 3, fun n hn d hd heven hL ↦ (hN₀ n (le_trans (le_max_left _ _) hn) d hd
    heven).trans (@configProb_mono _ _ _ d (fun C ↦ HasConductance C conductanceEps) _ _ _
      fun C hC ↦ ?_)⟩
  have hn3 : 3 ≤ n := le_trans (le_max_right _ _) hn
  obtain ⟨hconn, hlogn, hL_pos, hdiam⟩ := diam_bound_of_hasConductance_eps hn3 hd hC
  have hlog101 : 0 < Real.log (101 / 100 : ℝ) := Real.log_pos (by norm_num)
  have hlogL : Real.log (degreeSequenceSum d) ≤ Real.log M + Real.log n := by
    rw [← Real.log_mul (by linarith) (Nat.cast_ne_zero.mpr (by omega : n ≠ 0))]
    exact Real.log_le_log hL_pos hL
  have hmul1 := mul_le_mul_of_nonneg_left hlogL (div_nonneg zero_le_two hlog101.le)
  have hmul2 := mul_le_mul_of_nonneg_left hlogn
    (div_nonneg (mul_nonneg zero_le_two (Real.log_nonneg (by linarith : 1 ≤ M))) hlog101.le)
  have hrew : 2 / Real.log (101 / 100 : ℝ) * (Real.log M + Real.log n) =
      2 * Real.log M / Real.log (101 / 100 : ℝ) * 1 +
        2 / Real.log (101 / 100 : ℝ) * Real.log n := by ring
  exact ⟨hconn, by linarith⟩

/-- Uniform $O(\log n)$ diameter bound for bounded maximum degree $3 \le d(i) \le \Delta$. -/
theorem configProb_diam_le_of_bounded_degree {Δ : ℕ} (hΔ : 3 ≤ Δ) :
    ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ (d : Fin n → ℕ),
      (∀ i, 3 ≤ d i ∧ d i ≤ Δ) → Even (degreeSequenceSum d) →
        1 - ε ≤ configProb d (fun C ↦ C.toSimpleGraph.Connected ∧ (C.toSimpleGraph.diam : ℝ) ≤
          (2 / Real.log (101 / 100) + 4 + 2 * Real.log Δ / Real.log (101 / 100)) * Real.log n) := by
  intro ε hε
  obtain ⟨N₀, hN₀⟩ := configProb_diam_le_of_linear_volume (M := (Δ : ℝ)) (Nat.cast_le.mpr hΔ) ε hε
  refine ⟨N₀, fun n hn d hd heven ↦ hN₀ n hn d (fun i ↦ (hd i).1) heven ?_⟩
  have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin n))) fun i _ ↦ (hd i).2
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hsum
  have hle : degreeSequenceSum d ≤ Δ * n := by
    change degreeSequenceSum d ≤ n * Δ at hsum; rw [Nat.mul_comm]; exact hsum
  exact_mod_cast hle

end ConductanceToDiameter

/-! ### 5. Vertex Splitting and Quotient Diameter Contraction -/

section VertexSplitting

/-- Quotient bijection on configurations induced by $\psi : \mathrm{Stub}\,\hat{d} \simeq
\mathrm{Stub}\, d$. -/
def quotientConfigEquiv {V W : Type*} {dhat : W → ℕ} {d : V → ℕ}
    (ψ : Stub dhat ≃ Stub d) : Configuration dhat ≃ Configuration d where
  toFun C := FixedPointFreeInvolution.ofFun (fun x ↦ ψ (C (ψ.symm x))) (fun x ↦ by simp)
    (fun x h ↦ C.apply_ne_self (ψ.symm x) (by simpa using congrArg ψ.symm h))
  invFun C := FixedPointFreeInvolution.ofFun (fun x ↦ ψ.symm (C (ψ x))) (fun x ↦ by simp)
    (fun x h ↦ C.apply_ne_self (ψ x) (by simpa using congrArg ψ h))
  left_inv C := FixedPointFreeInvolution.ext fun x ↦ by simp
  right_inv C := FixedPointFreeInvolution.ext fun x ↦ by simp

@[simp] theorem quotientConfigEquiv_apply {V W : Type*} {dhat : W → ℕ} {d : V → ℕ}
    (ψ : Stub dhat ≃ Stub d) (C : Configuration dhat) (x : Stub d) :
    quotientConfigEquiv ψ C x = ψ (C (ψ.symm x)) := rfl

@[simp] theorem quotientConfigEquiv_symm_apply {V W : Type*} {dhat : W → ℕ} {d : V → ℕ}
    (ψ : Stub dhat ≃ Stub d) (C : Configuration d) (x : Stub dhat) :
    (quotientConfigEquiv ψ).symm C x = ψ.symm (C (ψ x)) := rfl

/-- `quotientConfigEquiv` preserves uniform configuration probabilities (`configProb`). -/
theorem configProb_quotientConfigEquiv {V W : Type*} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] {dhat : W → ℕ} {d : V → ℕ}
    (ψ : Stub dhat ≃ Stub d) (P : Configuration d → Prop) [DecidablePred P] :
    configProb dhat (fun C ↦ P (quotientConfigEquiv ψ C)) = configProb d P := by
  rw [configProb_def, configProb_def, Fintype.card_congr (quotientConfigEquiv ψ)]
  congr 2
  refine Finset.card_bij (fun C _ ↦ quotientConfigEquiv ψ C) ?_
    (fun _ _ _ _ h ↦ (quotientConfigEquiv ψ).injective h) ?_
  · intro C hC; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hC).2⟩
  · intro C hC; exact ⟨(quotientConfigEquiv ψ).symm C, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      by simpa using (Finset.mem_filter.mp hC).2⟩, (quotientConfigEquiv ψ).apply_symm_apply C⟩

/-- Quotient extended-distance contraction when $\psi$ covers $f : W \to V$. -/
theorem edist_quotientConfigEquiv_le {V W : Type*} {dhat : W → ℕ} {d : V → ℕ}
    (f : W → V) (ψ : Stub dhat ≃ Stub d) (hψ : ∀ s : Stub dhat, (ψ s).1 = f s.1)
    (C : Configuration dhat) (u v : W) :
    (quotientConfigEquiv ψ C).toSimpleGraph.edist (f u) (f v) ≤ C.toSimpleGraph.edist u v := by
  have hadj_map : ∀ {x y : W}, C.toSimpleGraph.Adj x y →
      f x = f y ∨ (quotientConfigEquiv ψ C).toSimpleGraph.Adj (f x) (f y) := fun {x y} hxy ↦ by
    by_cases hfx : f x = f y
    · exact Or.inl hfx
    · right; obtain ⟨_, s, hs⟩ := (Configuration.toSimpleGraph_adj C x y).mp hxy
      refine (Configuration.toSimpleGraph_adj _ (f x) (f y)).mpr ⟨hfx, ?_⟩
      rcases hψs : ψ ⟨x, s⟩ with ⟨v₁, t₁⟩
      have hv₁ : v₁ = f x := by have := hψ ⟨x, s⟩; rwa [hψs] at this
      subst hv₁
      refine ⟨t₁, ?_⟩
      rw [← hψs, quotientConfigEquiv_apply, Equiv.symm_apply_apply, hψ, hs]
  have hwalk : ∀ {x y : W} (p : C.toSimpleGraph.Walk x y),
      (quotientConfigEquiv ψ C).toSimpleGraph.edist (f x) (f y) ≤ p.length := fun p ↦ by
    induction p with
    | nil => simp
    | @cons x z y hxz p ih =>
      rcases hadj_map hxz with heq | hadj
      · rw [heq]; exact ih.trans (by exact_mod_cast Nat.le_succ p.length)
      · calc (quotientConfigEquiv ψ C).toSimpleGraph.edist (f x) (f y)
            ≤ (quotientConfigEquiv ψ C).toSimpleGraph.edist (f x) (f z) +
              (quotientConfigEquiv ψ C).toSimpleGraph.edist (f z) (f y) :=
              SimpleGraph.edist_triangle
          _ = 1 + (quotientConfigEquiv ψ C).toSimpleGraph.edist (f z) (f y) := by
              rw [SimpleGraph.edist_eq_one_iff_adj.mpr hadj]
          _ ≤ 1 + (p.length : ℕ∞) := add_le_add_right ih 1
          _ = ((p.length + 1 : ℕ) : ℕ∞) := by push_cast; ring
  rw [SimpleGraph.edist]; exact le_iInf fun p ↦ hwalk p

/-- Quotient extended-diameter contraction when $f : W \to V$ is surjective. -/
theorem ediam_quotientConfigEquiv_le {V W : Type*} {dhat : W → ℕ} {d : V → ℕ}
    (f : W → V) (hf : Function.Surjective f) (ψ : Stub dhat ≃ Stub d)
    (hψ : ∀ s : Stub dhat, (ψ s).1 = f s.1) (C : Configuration dhat) :
    (quotientConfigEquiv ψ C).toSimpleGraph.ediam ≤ C.toSimpleGraph.ediam := by
  refine SimpleGraph.ediam_le_of_edist_le fun u v ↦ ?_
  obtain ⟨u', rfl⟩ := hf u; obtain ⟨v', rfl⟩ := hf v
  exact (edist_quotientConfigEquiv_le f ψ hψ C u' v').trans SimpleGraph.edist_le_ediam

theorem dist_quotientConfigEquiv_le {V W : Type*} {dhat : W → ℕ} {d : V → ℕ}
    (f : W → V) (ψ : Stub dhat ≃ Stub d) (hψ : ∀ s : Stub dhat, (ψ s).1 = f s.1)
    {C : Configuration dhat} (hconn : C.toSimpleGraph.Connected) (u v : W) :
    (quotientConfigEquiv ψ C).toSimpleGraph.dist (f u) (f v) ≤ C.toSimpleGraph.dist u v :=
  ENat.toNat_le_toNat (edist_quotientConfigEquiv_le f ψ hψ C u v)
    (SimpleGraph.edist_ne_top_iff_reachable.mpr (hconn u v))

theorem diam_quotientConfigEquiv_le {V W : Type*} [Finite W] {dhat : W → ℕ} {d : V → ℕ}
    (f : W → V) (hf : Function.Surjective f) (ψ : Stub dhat ≃ Stub d)
    (hψ : ∀ s : Stub dhat, (ψ s).1 = f s.1) {C : Configuration dhat}
    (hconn : C.toSimpleGraph.Connected) :
    (quotientConfigEquiv ψ C).toSimpleGraph.diam ≤ C.toSimpleGraph.diam := by
  have : Nonempty W := hconn.nonempty
  exact ENat.toNat_le_toNat (ediam_quotientConfigEquiv_le f hf ψ hψ C)
    (SimpleGraph.connected_iff_ediam_ne_top.mp hconn)

theorem dist_quotientConfigEquiv_le_diam {V W : Type*} [Finite W] {dhat : W → ℕ} {d : V → ℕ}
    (f : W → V) (hf : Function.Surjective f) (ψ : Stub dhat ≃ Stub d)
    (hψ : ∀ s : Stub dhat, (ψ s).1 = f s.1) {C : Configuration dhat}
    (hconn : C.toSimpleGraph.Connected) (u v : V) :
    (quotientConfigEquiv ψ C).toSimpleGraph.dist u v ≤ C.toSimpleGraph.diam := by
  obtain ⟨u', rfl⟩ := hf u; obtain ⟨v', rfl⟩ := hf v; have : Nonempty W := hconn.nonempty
  exact ENat.toNat_le_toNat ((edist_quotientConfigEquiv_le f ψ hψ C u' v').trans
    SimpleGraph.edist_le_ediam) (SimpleGraph.connected_iff_ediam_ne_top.mp hconn)

/-- Split vertex type decomposing each $v \in V$ into $(d(v) - 3) / 3 + 1$ copies. -/
abbrev SplitVertex {V : Type*} (d : V → ℕ) : Type _ := Σ v : V, Fin ((d v - 3) / 3 + 1)

/-- Stub-count sequence on `SplitVertex d` with values in $\{3, 4, 5\}$. -/
def splitDegree {V : Type*} (d : V → ℕ) (x : SplitVertex d) : ℕ :=
  if x.2.val < (d x.1 - 3) / 3 then 3 else 3 + (d x.1 - 3) % 3

theorem splitDegree_def {V : Type*} (d : V → ℕ) (x : SplitVertex d) :
    splitDegree d x = if x.2.val < (d x.1 - 3) / 3 then 3 else 3 + (d x.1 - 3) % 3 := rfl

theorem splitDegree_mem_three_to_five {V : Type*} (d : V → ℕ) (x : SplitVertex d) :
    3 ≤ splitDegree d x ∧ splitDegree d x ≤ 5 := by
  have := Nat.mod_lt (d x.1 - 3) (by decide : 0 < 3)
  rw [splitDegree_def]; split_ifs <;> omega

theorem sum_splitDegree_fiber {V : Type*} {d : V → ℕ} {v : V} (hv : 3 ≤ d v) :
    ∑ i : Fin ((d v - 3) / 3 + 1), splitDegree d ⟨v, i⟩ = d v := by
  rw [Fin.sum_univ_castSucc]
  have hinit : ∀ i : Fin ((d v - 3) / 3), splitDegree d ⟨v, i.castSucc⟩ = 3 := fun i ↦ by
    rw [splitDegree_def]; dsimp only; exact ite_eq_left_iff.mpr fun h ↦ absurd i.isLt h
  have hlast : splitDegree d ⟨v, Fin.last ((d v - 3) / 3)⟩ = 3 + (d v - 3) % 3 := by
    rw [splitDegree_def]; dsimp only; exact ite_eq_right_iff.mpr fun h ↦ absurd h (lt_irrefl _)
  simp_rw [hinit, hlast, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have := Nat.div_add_mod (d v - 3) 3; omega

theorem degreeSequenceSum_splitDegree {V : Type*} [Fintype V] {d : V → ℕ} (hd : ∀ v, 3 ≤ d v) :
    degreeSequenceSum (splitDegree d) = degreeSequenceSum d := by
  rw [degreeSequenceSum_def, degreeSequenceSum_def, Fintype.sum_sigma]
  exact Finset.sum_congr rfl fun v _ ↦ sum_splitDegree_fiber (hd v)

theorem card_splitVertex_le {V : Type*} [Fintype V] {d : V → ℕ} (hd : ∀ v, 3 ≤ d v) :
    Fintype.card (SplitVertex d) ≤ degreeSequenceSum d / 3 := by
  rw [Fintype.card_sigma]
  have hmul : 3 * ∑ v : V, Fintype.card (Fin ((d v - 3) / 3 + 1)) ≤ degreeSequenceSum d := by
    rw [Finset.mul_sum, degreeSequenceSum_def]
    exact Finset.sum_le_sum fun v _ ↦ by rw [Fintype.card_fin]; have := hd v; omega
  omega

/-- Fiber-preserving bijection between stubs of `splitDegree d` and stubs of `d`. -/
def splitStubEquiv {V : Type*} {d : V → ℕ} (hd : ∀ v, 3 ≤ d v) :
    Stub (splitDegree d) ≃ Stub d :=
  (Equiv.sigmaAssoc (fun v (i : Fin ((d v - 3) / 3 + 1)) ↦ Fin (splitDegree d ⟨v, i⟩))).trans <|
    Equiv.sigmaCongrRight fun v ↦
      let f (p : Σ i : Fin ((d v - 3) / 3 + 1), Fin (splitDegree d ⟨v, i⟩)) : Fin (d v) :=
        ⟨3 * p.1.val + p.2.val, by
          rcases p with ⟨i, ⟨sv, hs⟩⟩; dsimp only
          rw [splitDegree_def] at hs; dsimp only at hs; split_ifs at hs with hlt
          · have := hd v; omega
          · have : i.val = (d v - 3) / 3 := by have := i.isLt; omega
            have := hd v; have := Nat.div_add_mod (d v - 3) 3; omega⟩
      let g (t : Fin (d v)) : Σ i : Fin ((d v - 3) / 3 + 1), Fin (splitDegree d ⟨v, i⟩) :=
        if hlt : t.val < 3 * ((d v - 3) / 3) then
          ⟨⟨t.val / 3, by omega⟩, ⟨t.val % 3, by
            rw [splitDegree_def]; dsimp only; rw [ite_eq_left_iff.mpr fun h ↦ absurd (by omega) h]
            exact Nat.mod_lt t.val (by decide : 0 < 3)⟩⟩
        else
          ⟨⟨(d v - 3) / 3, Nat.lt_succ_self _⟩, ⟨t.val - 3 * ((d v - 3) / 3), by
            rw [splitDegree_def]; dsimp only
            rw [ite_eq_right_iff.mpr fun h ↦ absurd h (lt_irrefl _)]
            have := hd v; have := t.isLt; have := Nat.div_add_mod (d v - 3) 3; omega⟩⟩
      { toFun := f, invFun := g
        left_inv := fun ⟨i, ⟨sv, hs⟩⟩ ↦ by
          dsimp only [f, g]; split_ifs with hcond
          · have hi : i.val < (d v - 3) / 3 := by omega
            have hsv : sv < 3 := by
              rw [splitDegree_def] at hs; dsimp only at hs; simpa [hi] using hs
            have hi_eq : (⟨(3 * i.val + sv) / 3, by omega⟩ : Fin ((d v - 3) / 3 + 1)) = i :=
              Fin.ext (by dsimp only; omega)
            exact Sigma.ext hi_eq ((Fin.heq_ext_iff (congrArg (fun j ↦ splitDegree d ⟨v, j⟩)
              hi_eq)).mpr (by dsimp only; omega))
          · have hia : i.val = (d v - 3) / 3 := by
              by_contra hne; have hi : i.val < (d v - 3) / 3 := by have := i.isLt; omega
              rw [splitDegree_def] at hs; dsimp only at hs
              rw [ite_eq_left_iff.mpr fun h ↦ absurd hi h] at hs; omega
            have hi_eq : (⟨(d v - 3) / 3, Nat.lt_succ_self _⟩ : Fin ((d v - 3) / 3 + 1)) = i :=
              Fin.ext hia.symm
            exact Sigma.ext hi_eq ((Fin.heq_ext_iff (congrArg (fun j ↦ splitDegree d ⟨v, j⟩)
              hi_eq)).mpr (by dsimp only; omega))
        right_inv := fun ⟨tv, ht⟩ ↦ by
          dsimp only [g]; split_ifs with hlt <;> exact Fin.ext (by dsimp only [f]; omega) }

@[simp] theorem splitStubEquiv_fst {V : Type*} {d : V → ℕ} (hd : ∀ v, 3 ≤ d v)
    (s : Stub (splitDegree d)) : (splitStubEquiv hd s).1 = s.1.1 := by
  rcases s with ⟨⟨v, i⟩, t⟩; simp [splitStubEquiv, Equiv.sigmaAssoc]

/-- Measure-preserving bijection `Configuration (splitDegree d) ≃ Configuration d`. -/
def splitConfigEquiv {V : Type*} {d : V → ℕ} (hd : ∀ v, 3 ≤ d v) :
    Configuration (splitDegree d) ≃ Configuration d := quotientConfigEquiv (splitStubEquiv hd)

@[simp] theorem splitConfigEquiv_apply {V : Type*} {d : V → ℕ} (hd : ∀ v, 3 ≤ d v)
    (C : Configuration (splitDegree d)) (x : Stub d) :
    splitConfigEquiv hd C x = splitStubEquiv hd (C ((splitStubEquiv hd).symm x)) := rfl

@[simp] theorem splitConfigEquiv_symm_apply {V : Type*} {d : V → ℕ} (hd : ∀ v, 3 ≤ d v)
    (C : Configuration d) (x : Stub (splitDegree d)) :
    (splitConfigEquiv hd).symm C x = (splitStubEquiv hd).symm (C (splitStubEquiv hd x)) := rfl

theorem configProb_splitConfigEquiv {V : Type*} [Fintype V] [DecidableEq V] {d : V → ℕ}
    (hd : ∀ v, 3 ≤ d v) (P : Configuration d → Prop) [DecidablePred P] :
    configProb (splitDegree d) (fun C ↦ P (splitConfigEquiv hd C)) = configProb d P :=
  configProb_quotientConfigEquiv (splitStubEquiv hd) P

theorem edist_splitConfigEquiv_le {V : Type*} {d : V → ℕ} (hd : ∀ v, 3 ≤ d v)
    (C : Configuration (splitDegree d)) (u v : SplitVertex d) :
    (splitConfigEquiv hd C).toSimpleGraph.edist u.1 v.1 ≤ C.toSimpleGraph.edist u v :=
  edist_quotientConfigEquiv_le Sigma.fst (splitStubEquiv hd) (splitStubEquiv_fst hd) C u v

theorem ediam_splitConfigEquiv_le {V : Type*} {d : V → ℕ} (hd : ∀ v, 3 ≤ d v)
    (C : Configuration (splitDegree d)) :
    (splitConfigEquiv hd C).toSimpleGraph.ediam ≤ C.toSimpleGraph.ediam :=
  ediam_quotientConfigEquiv_le Sigma.fst (fun v ↦ ⟨⟨v, ⟨0, Nat.succ_pos _⟩⟩, rfl⟩)
    (splitStubEquiv hd) (splitStubEquiv_fst hd) C

theorem dist_splitConfigEquiv_le_diam {V : Type*} [Finite V] {d : V → ℕ} (hd : ∀ v, 3 ≤ d v)
    {C : Configuration (splitDegree d)} (hconn : C.toSimpleGraph.Connected) (u v : V) :
    (splitConfigEquiv hd C).toSimpleGraph.dist u v ≤ C.toSimpleGraph.diam :=
  dist_quotientConfigEquiv_le_diam Sigma.fst (fun w ↦ ⟨⟨w, ⟨0, Nat.succ_pos _⟩⟩, rfl⟩)
    (splitStubEquiv hd) (splitStubEquiv_fst hd) hconn u v

theorem diam_splitConfigEquiv_le {V : Type*} [Finite V] {d : V → ℕ} (hd : ∀ v, 3 ≤ d v)
    {C : Configuration (splitDegree d)} (hconn : C.toSimpleGraph.Connected) :
    (splitConfigEquiv hd C).toSimpleGraph.diam ≤ C.toSimpleGraph.diam :=
  diam_quotientConfigEquiv_le Sigma.fst (fun w ↦ ⟨⟨w, ⟨0, Nat.succ_pos _⟩⟩, rfl⟩)
    (splitStubEquiv hd) (splitStubEquiv_fst hd) hconn

end VertexSplitting

/-! ### 6. Non-Vacuity Witnesses -/

section NonVacuity

private def fin2CrossConfig : Configuration (fun _ : Fin 2 ↦ 1) :=
  FixedPointFreeInvolution.ofFun (fun ⟨i, _⟩ ↦ ⟨1 - i, ⟨0, Nat.zero_lt_one⟩⟩)
    (fun ⟨i, s⟩ ↦ by fin_cases i <;> fin_cases s <;> rfl)
    (fun ⟨i, s⟩ ↦ by fin_cases i <;> fin_cases s <;> decide)

private def fin4DisconnConfig : Configuration (fun _ : Fin 4 ↦ 1) :=
  FixedPointFreeInvolution.ofFun (fun ⟨i, _⟩ ↦
      if i = 0 then ⟨1, ⟨0, Nat.zero_lt_one⟩⟩ else if i = 1 then ⟨0, ⟨0, Nat.zero_lt_one⟩⟩
      else if i = 2 then ⟨3, ⟨0, Nat.zero_lt_one⟩⟩ else ⟨2, ⟨0, Nat.zero_lt_one⟩⟩)
    (fun ⟨i, s⟩ ↦ by fin_cases i <;> fin_cases s <;> rfl)
    (fun ⟨i, s⟩ ↦ by fin_cases i <;> fin_cases s <;> decide)

/-- Non-vacuity witness: `fin2CrossConfig` on $\mathrm{Fin}\, 2$ has conductance $> 1 / 2$. -/
theorem exists_hasConductance_pos_fin_two :
    ∃ C : Configuration (fun _ : Fin 2 ↦ 1), HasConductance C (1 / 2) := by
  refine ⟨fin2CrossConfig, fun A hA hvol ↦ ?_⟩
  have hcard : #A = 1 := by
    have h1 : 1 ≤ #A := Finset.card_pos.mpr hA
    have hsum : stubVolume (fun _ : Fin 2 ↦ 1) A = #A := by simp [stubVolume_def]
    rw [hsum, show degreeSequenceSum (fun _ : Fin 2 ↦ 1) = 2 by decide] at hvol; omega
  obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp hcard
  have hsingle : ∀ u : Fin 2, cutStubCount fin2CrossConfig {u} = 1 ∧
      stubVolume (fun _ : Fin 2 ↦ 1) {u} = 1 := by decide
  obtain ⟨hcut, hvol1⟩ := hsingle v; rw [hcut, hvol1]; norm_num

/-- Non-tautology witness: `fin4DisconnConfig` on $\mathrm{Fin}\, 4$ fails `HasConductance C 0`. -/
theorem exists_not_hasConductance_fin_four :
    ∃ C : Configuration (fun _ : Fin 4 ↦ 1), ¬ HasConductance C 0 := by
  refine ⟨fin4DisconnConfig, fun h ↦ ?_⟩
  have hlt := h ({0, 1} : Finset (Fin 4)) (by decide) (by decide)
  rw [show cutStubCount fin4DisconnConfig ({0, 1} : Finset (Fin 4)) = 0 by decide] at hlt
  norm_num at hlt

/-- Non-vacuity witness for vertex splitting on $d = (7, 5)$. -/
theorem exists_splitVertex_fin_two :
    let d : Fin 2 → ℕ := ![7, 5]
    Fintype.card (SplitVertex d) = 3 ∧ degreeSequenceSum (splitDegree d) = 12 ∧
      ∀ x : SplitVertex d, 3 ≤ splitDegree d x ∧ splitDegree d x ≤ 5 :=
  ⟨by decide, by decide, fun x ↦ splitDegree_mem_three_to_five ![7, 5] x⟩

end NonVacuity

end ProbabilityTheory.ConfigurationModel
