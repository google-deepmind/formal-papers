module

public import PaperLib.Dynamics.OrbitEquivalence.FullGroup
public import PaperLib.GroupTheory.Amenable.Coamenable
public import PaperLib.Probability.RandomWalk.ElectricalNetwork.Infinite
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Dynamics.Minimal

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Normed.Lp.LpEquiv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.GroupTheory.Finiteness
import TauCeti.GroupTheory.Amenable.FreeGroup

/-!
# Extensive Amenability, Piecewise Actions, and Recurrent Schreier Graphs

Left-action Schreier graphs (`SimpleGraph.leftSchreier`), extensively amenable group actions
(`MulAction.IsExtensivelyAmenable`), the Reiter `ℓ¹` characterization, symmetric-difference cocycles
with amenable kernel, piecewise groups (`MulAction.piecewiseSubgroup`), full-group embeddings, the
Juschenko–Matte Bon–Monod–de la Salle Dirichlet-potential and effective-conductance criteria, and
`[Nontrivial]` witnesses on `Multiplicative ℤ` and `FreeGroup (Fin 2)`.

## References

* Nóra Gabriella Szőke, *Topological full groups of line-like minimal group actions are
  amenable*, arXiv:2101.02042 (2021) (source licensed under CC BY 4.0).
-/

public section
noncomputable section
open Set Function Filter
open scoped lp ENNReal NNReal Pointwise symmDiff Topology Finset

/-! ### 1. Left-Action Schreier Graphs -/

namespace SimpleGraph
section LeftSchreier
variable (G : Type*) [Group G] {X : Type*} [MulAction G X]

/-- Simple left-action Schreier graph of `MulAction G X` with generating set `S ⊆ G`. -/
@[expose] def leftSchreier (S : Set G) : SimpleGraph X where
  Adj x y := x ≠ y ∧ ∃ s ∈ S, y = s • x ∨ x = s • y
  symm := ⟨fun _ _ ⟨hne, s, hs, h⟩ ↦ ⟨hne.symm, s, hs, h.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩
theorem leftSchreier_def (S : Set G) : leftSchreier G (X := X) S =
    { Adj := fun x y ↦ x ≠ y ∧ ∃ s ∈ S, y = s • x ∨ x = s • y
      symm := ⟨fun _ _ ⟨hne, s, hs, h⟩ ↦ ⟨hne.symm, s, hs, h.symm⟩⟩
      loopless := ⟨fun _ h ↦ h.1 rfl⟩ } := by rfl
@[simp, grind =] theorem leftSchreier_adj {S : Set G} {x y : X} :
    (leftSchreier G S).Adj x y ↔ x ≠ y ∧ ∃ s ∈ S, y = s • x ∨ x = s • y := Iff.rfl
theorem leftSchreier_adj_of_symm {S : Set G} (hSymm : S⁻¹ = S) {x y : X} :
    (leftSchreier G S).Adj x y ↔ x ≠ y ∧ ∃ s ∈ S, y = s • x := by
  rw [leftSchreier_adj]; refine and_congr_right' ⟨?_, fun ⟨s, hs, h⟩ ↦ ⟨s, hs, Or.inl h⟩⟩
  rintro ⟨s, hs, rfl | rfl⟩; · exact ⟨s, hs, rfl⟩
  exact ⟨s⁻¹, hSymm ▸ Set.inv_mem_inv.mpr hs, (inv_smul_smul s y).symm⟩
theorem leftSchreier_mono {S T : Set G} (hST : S ⊆ T) :
    leftSchreier G (X := X) S ≤ leftSchreier G T := fun _ _ ⟨hne, s, hs, h⟩ ↦ ⟨hne, s, hST hs, h⟩
@[simp] theorem leftSchreier_inv (S : Set G) : leftSchreier G (X := X) S⁻¹ = leftSchreier G S := by
  ext x y; simp only [leftSchreier_adj, Set.mem_inv]; refine and_congr_right' ⟨?_, ?_⟩
  all_goals rintro ⟨s, hs, rfl | rfl⟩ <;>
    [exact ⟨s⁻¹, by simpa using hs, Or.inr (inv_smul_smul s _).symm⟩;
     exact ⟨s⁻¹, by simpa using hs, Or.inl (inv_smul_smul s _).symm⟩]
@[simp] theorem leftSchreier_union_inv (S : Set G) :
    leftSchreier G (X := X) (S ∪ S⁻¹) = leftSchreier G S := by
  ext x y; simp only [leftSchreier_adj, Set.mem_union, Set.mem_inv]
  refine and_congr_right' ⟨?_, fun ⟨s, hs, h⟩ ↦ ⟨s, Or.inl hs, h⟩⟩
  rintro ⟨s, hs | hs, h⟩; · exact ⟨s, hs, h⟩
  rcases h with rfl | rfl <;> [exact ⟨s⁻¹, hs, Or.inr (inv_smul_smul s _).symm⟩;
    exact ⟨s⁻¹, hs, Or.inl (inv_smul_smul s _).symm⟩]
theorem finite_neighborSet_leftSchreier {S : Set G} (hFin : S.Finite) (x : X) :
    ((leftSchreier G S).neighborSet x).Finite := by
  refine ((hFin.image (· • x)).union (hFin.image (·⁻¹ • x))).subset fun y hy ↦ ?_
  rcases (leftSchreier_adj G).mp hy with ⟨_, s, hs, rfl | rfl⟩
  · exact Or.inl ⟨s, hs, rfl⟩
  · exact Or.inr ⟨s, hs, inv_smul_smul s y⟩
/-- Locally finite graph instance for `leftSchreier G S` when `S.Finite`. -/
@[expose, instance_reducible] noncomputable def locallyFiniteLeftSchreier {S : Set G}
    (hFin : S.Finite) : (leftSchreier G (X := X) S).LocallyFinite :=
  fun x ↦ (finite_neighborSet_leftSchreier G hFin x).fintype
theorem degree_leftSchreier_le {S : Set G} (hFin : S.Finite) (x : X)
    [Fintype ((leftSchreier G S).neighborSet x)] :
    (leftSchreier G S).degree x ≤ 2 * hFin.toFinset.card := by classical
  rw [← card_neighborFinset_eq_degree]
  have hsub : (leftSchreier G S).neighborFinset x ⊆
      hFin.toFinset.image (· • x) ∪ hFin.toFinset.image (·⁻¹ • x) := fun y hy ↦ by
    rw [mem_neighborFinset, leftSchreier_adj] at hy; rcases hy with ⟨_, s, hs, rfl | rfl⟩
    · exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (hFin.mem_toFinset.mpr hs))
    · exact Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨s, hFin.mem_toFinset.mpr hs, inv_smul_smul s y⟩)
  exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
    ((Nat.add_le_add Finset.card_image_le Finset.card_image_le).trans_eq (two_mul _).symm))
theorem degree_leftSchreier_le_of_symm (S : Finset G) (hSymm : ∀ s ∈ S, s⁻¹ ∈ S) (x : X)
    [Fintype ((leftSchreier G (S : Set G)).neighborSet x)] :
    (leftSchreier G (S : Set G)).degree x ≤ S.card := by classical
  rw [← card_neighborFinset_eq_degree]
  have hsub : (leftSchreier G (S : Set G)).neighborFinset x ⊆ S.image (· • x) := fun y hy ↦ by
    rw [mem_neighborFinset, leftSchreier_adj] at hy; rcases hy with ⟨_, s, hs, rfl | rfl⟩
    · exact Finset.mem_image_of_mem _ hs
    · exact Finset.mem_image.mpr ⟨s⁻¹, hSymm s hs, inv_smul_smul s y⟩
  exact (Finset.card_le_card hsub).trans Finset.card_image_le
theorem isLocallyFiniteConductance_unitConductance_leftSchreier {S : Set G} (hFin : S.Finite) :
    ProbabilityTheory.IsLocallyFiniteConductance (leftSchreier G (X := X) S).unitConductance :=
  ProbabilityTheory.isLocallyFiniteConductance_iff.2 ⟨isConductanceNetwork_unitConductance _,
    fun x ↦ (finite_neighborSet_leftSchreier G hFin x).subset fun _ hy ↦
      Classical.byContradiction fun hnot ↦
        (Function.mem_support.1 hy) (unitConductance_of_not_adj hnot)⟩
private lemma reachable_leftSchreier_of_mem_closure {S : Set G} {g : G}
    (hg : g ∈ Subgroup.closure S) : ∀ x : X, (leftSchreier G S).Reachable x (g • x) := by classical
  exact Subgroup.closure_induction (p := fun g _ ↦ ∀ x : X, (leftSchreier G S).Reachable x (g • x))
    (fun s hs x ↦ if h : x = s • x then h ▸ Reachable.refl x
      else Adj.reachable ((leftSchreier_adj G).mpr ⟨h, s, hs, Or.inl rfl⟩))
    (fun x ↦ by simp) (fun _ _ _ _ iha ihb x ↦ (ihb x).trans (by rw [mul_smul]; exact iha _))
    (fun a _ iha x ↦ ((smul_inv_smul a x) ▸ iha (a⁻¹ • x)).symm) hg
theorem preconnected_leftSchreier {S : Set G} (hGen : Subgroup.closure S = ⊤)
    [MulAction.IsPretransitive G X] : (leftSchreier G (X := X) S).Preconnected := fun x y ↦
  let ⟨g, hg⟩ := MulAction.exists_smul_eq G x y
  hg ▸ reachable_leftSchreier_of_mem_closure G (g := g) (hGen ▸ trivial) x
theorem connected_leftSchreier {S : Set G} (hGen : Subgroup.closure S = ⊤)
    [MulAction.IsPretransitive G X] [Nonempty X] : (leftSchreier G (X := X) S).Connected :=
  ⟨preconnected_leftSchreier G hGen⟩
variable {G}
theorem closure_preimage_val_eq_top (S : Set G) :
    Subgroup.closure (Subtype.val ⁻¹' S : Set (Subgroup.closure S)) = ⊤ :=
  eq_top_iff.2 fun ⟨_, hg⟩ _ ↦ Subgroup.closure_induction
    (p := fun m hm ↦ (⟨m, hm⟩ : Subgroup.closure S) ∈
      Subgroup.closure (Subtype.val ⁻¹' S : Set (Subgroup.closure S)))
    (fun _ hs ↦ Subgroup.subset_closure hs) (Subgroup.one_mem _)
    (fun _ _ _ _ iha ihb ↦ Subgroup.mul_mem _ iha ihb) (fun _ _ iha ↦ Subgroup.inv_mem _ iha) hg
theorem connected_leftSchreier_orbit (S : Set G) (x : X) :
    (leftSchreier (Subgroup.closure S) (X := MulAction.orbit (Subgroup.closure S) x)
      (Subtype.val ⁻¹' S)).Connected :=
  let _ : Nonempty (MulAction.orbit (Subgroup.closure S) x) := ⟨⟨x, MulAction.mem_orbit_self x⟩⟩
  connected_leftSchreier (Subgroup.closure S) (closure_preimage_val_eq_top S)
theorem leftSchreier_orbit_adj_iff {S : Set G} {H : Subgroup G} (hSH : S ⊆ (H : Set G))
    {x : X} (u v : MulAction.orbit H x) :
    (leftSchreier H (Subtype.val ⁻¹' S)).Adj u v ↔ (leftSchreier G S).Adj u.val v.val := by
  simp only [leftSchreier_adj, ne_eq, Subtype.ext_iff, Set.mem_preimage]
  refine and_congr_right' ⟨?_, ?_⟩
  · rintro ⟨s, hs, h | h⟩ <;> [exact ⟨s.val, hs, Or.inl h⟩; exact ⟨s.val, hs, Or.inr h⟩]
  · rintro ⟨s, hs, h | h⟩ <;> [exact ⟨⟨s, hSH hs⟩, hs, Or.inl h⟩; exact ⟨⟨s, hSH hs⟩, hs, Or.inr h⟩]
private lemma mem_orbit_smul_iff {H : Type*} [Group H] {X : Type*} [MulAction H X]
    (s : H) (u x : X) : s • u ∈ MulAction.orbit H x ↔ u ∈ MulAction.orbit H x :=
  ⟨fun ⟨h, hh⟩ ↦ ⟨s⁻¹ * h, by dsimp only at hh ⊢; rw [mul_smul, hh, inv_smul_smul]⟩,
    fun ⟨h, hh⟩ ↦ ⟨s * h, by dsimp only at hh ⊢; rw [mul_smul, hh]⟩⟩
theorem mem_orbit_iff_of_leftSchreier_adj {S : Set G} {H : Subgroup G} (hSH : S ⊆ (H : Set G))
    {x u v : X} (hadj : (leftSchreier G S).Adj u v) :
    u ∈ MulAction.orbit H x ↔ v ∈ MulAction.orbit H x := by
  rcases (leftSchreier_adj G).mp hadj with ⟨_, s, hs, rfl | rfl⟩
  · exact (mem_orbit_smul_iff (⟨s, hSH hs⟩ : H) u x).symm
  · exact mem_orbit_smul_iff (⟨s, hSH hs⟩ : H) v x
end LeftSchreier
end SimpleGraph

/-! ### 2. Finite-Subset Translation and Extensive Amenability -/

namespace MulAction
section SmulFinset
variable {G X : Type*} [Group G] [MulAction G X]
/-- Left translation of `F : Finset X` by `g : G` via `Finset.map` (no `[DecidableEq X]`). -/
def smulFinset (g : G) (F : Finset X) : Finset X := F.map ⟨(g • ·), MulAction.injective g⟩
theorem smulFinset_def (g : G) (F : Finset X) :
    smulFinset g F = F.map ⟨(g • ·), MulAction.injective g⟩ := by rfl
@[simp, grind =] theorem mem_smulFinset {g : G} {F : Finset X} {x : X} :
    x ∈ smulFinset g F ↔ ∃ y ∈ F, g • y = x := by simp [smulFinset]
theorem mem_smulFinset_iff_inv_smul_mem {g : G} {F : Finset X} {x : X} :
    x ∈ smulFinset g F ↔ g⁻¹ • x ∈ F := mem_smulFinset.trans
  ⟨fun ⟨y, hy, hyx⟩ ↦ by rwa [← hyx, inv_smul_smul], fun hx ↦ ⟨g⁻¹ • x, hx, smul_inv_smul g x⟩⟩
@[simp] theorem smulFinset_empty (g : G) : smulFinset g (∅ : Finset X) = ∅ := by simp [smulFinset]
@[simp] theorem smulFinset_one (F : Finset X) : smulFinset (1 : G) F = F := by ext; simp
@[simp] theorem smulFinset_mul (g h : G) (F : Finset X) :
    smulFinset (g * h) F = smulFinset g (smulFinset h F) := by ext; simp [mul_smul]
@[simp] theorem smulFinset_inv_smulFinset (g : G) (F : Finset X) :
    smulFinset g (smulFinset g⁻¹ F) = F := by rw [← smulFinset_mul, mul_inv_cancel, smulFinset_one]
@[simp] theorem smulFinset_smulFinset_inv (g : G) (F : Finset X) :
    smulFinset g⁻¹ (smulFinset g F) = F := by rw [← smulFinset_mul, inv_mul_cancel, smulFinset_one]
@[simp] theorem card_smulFinset (g : G) (F : Finset X) : #(smulFinset g F) = #F := Finset.card_map _
theorem smulFinset_subset_smulFinset {g : G} {E F : Finset X} (hEF : E ⊆ F) :
    smulFinset g E ⊆ smulFinset g F :=
  fun _ hx ↦ let ⟨y, hy, hyx⟩ := mem_smulFinset.1 hx; mem_smulFinset.2 ⟨y, hEF hy, hyx⟩
theorem coe_smulFinset (g : G) (F : Finset X) : (smulFinset g F : Set X) = g • (F : Set X) := by
  ext; simp [Set.mem_smul_set]
@[simp] theorem smulFinset_eq_smul [DecidableEq X] (g : G) (F : Finset X) :
    smulFinset g F = g • F := by ext; simp [Finset.mem_smul_finset]
theorem smulFinset_injective (g : G) : Function.Injective (smulFinset g : Finset X → Finset X) :=
  fun _ _ h ↦ by simpa using congrArg (smulFinset g⁻¹) h
theorem smulFinset_symmDiff [DecidableEq X] (g : G) (A B : Finset X) :
    smulFinset g (A ∆ B) = smulFinset g A ∆ smulFinset g B := by
  simp only [smulFinset_eq_smul]; ext x; simp only [Finset.mem_symmDiff, Finset.mem_smul_finset]
  constructor
  · rintro ⟨y, hy, rfl⟩; simp [(MulAction.injective g).eq_iff, hy]
  · rintro (⟨⟨y, hyA, rfl⟩, h⟩ | ⟨⟨y, hyB, rfl⟩, h⟩) <;>
      exact ⟨y, by simp_all [(MulAction.injective g).eq_iff], rfl⟩
end SmulFinset

section ExtensivelyAmenableDefs
/-- Bounded indicator of `{F : Finset X | E ⊆ F}` in `ℓ^∞(Finset X, ℝ)`. -/
def supersetFinsetIndicator {X : Type*} (E : Finset X) : ℓ^∞(Finset X, ℝ) :=
  lp.ofForallNormLe (fun F : Finset X ↦ @ite ℝ (E ⊆ F) (Classical.propDecidable (E ⊆ F)) 1 0) 1
    fun F ↦ by by_cases h : E ⊆ F <;> simp [h]
theorem supersetFinsetIndicator_def {X : Type*} (E F : Finset X) :
    supersetFinsetIndicator E F = @ite ℝ (E ⊆ F) (Classical.propDecidable (E ⊆ F)) 1 0 := by
  rw [supersetFinsetIndicator, lp.ofForallNormLe_apply]
@[simp, grind =] theorem supersetFinsetIndicator_apply_of_subset {X : Type*} {E F : Finset X}
    (h : E ⊆ F) : supersetFinsetIndicator E F = 1 := (supersetFinsetIndicator_def E F).trans
  (@ite_eq_left_iff _ _ (Classical.propDecidable (E ⊆ F)) 1 0 |>.mpr fun hn ↦ absurd h hn)
@[simp, grind =] theorem supersetFinsetIndicator_apply_of_not_subset {X : Type*} {E F : Finset X}
    (h : ¬ E ⊆ F) : supersetFinsetIndicator E F = 0 := (supersetFinsetIndicator_def E F).trans
  (@ite_eq_right_iff _ _ (Classical.propDecidable (E ⊆ F)) 1 0 |>.mpr fun hy ↦ absurd hy h)
theorem zero_le_supersetFinsetIndicator {X : Type*} (E : Finset X) :
    0 ≤ supersetFinsetIndicator E := fun F ↦ by by_cases h : E ⊆ F <;> simp [h]
theorem supersetFinsetIndicator_le_one {X : Type*} (E : Finset X) :
    supersetFinsetIndicator E ≤ 1 := fun F ↦ by by_cases h : E ⊆ F <;> simp [h]
variable (G X : Type*) [Group G] [MulAction G X]
/-- A left action of `G` on `X` is **extensively amenable** if there exists a `G`-invariant
normalized positive linear functional on `ℓ^∞(Finset X, ℝ)` giving weight `1` to `{F | E ⊆ F}`. -/
def IsExtensivelyAmenable : Prop :=
  ∃ m : ℓ^∞(Finset X, ℝ) →ₚ[ℝ] ℝ, m 1 = 1 ∧
    (∀ (g : G) (f : ℓ^∞(Finset X, ℝ)), m (lp.compRightInfty (smulFinset g⁻¹) f) = m f) ∧
    ∀ E : Finset X, m (supersetFinsetIndicator E) = 1
theorem isExtensivelyAmenable_def : IsExtensivelyAmenable G X =
    (∃ m : ℓ^∞(Finset X, ℝ) →ₚ[ℝ] ℝ, m 1 = 1 ∧
      (∀ (g : G) (f : ℓ^∞(Finset X, ℝ)), m (lp.compRightInfty (smulFinset g⁻¹) f) = m f) ∧
      ∀ E : Finset X, m (supersetFinsetIndicator E) = 1) := by rfl
variable {G X}
@[simp, grind =] theorem isExtensivelyAmenable_iff :
    IsExtensivelyAmenable G X ↔ ∃ m : ℓ^∞(Finset X, ℝ) →ₚ[ℝ] ℝ, m 1 = 1 ∧
      (∀ (g : G) (f : ℓ^∞(Finset X, ℝ)), m (lp.compRightInfty (smulFinset g⁻¹) f) = m f) ∧
      ∀ E : Finset X, m (supersetFinsetIndicator E) = 1 := Iff.rfl
end ExtensivelyAmenableDefs

section ReiterCharacterization
private lemma finsum_shift_norm_bound {G X : Type*} [Group G] [MulAction G X]
    (p : Finset X →₀ ℝ) (g : G) (f : ℓ^∞(Finset X, ℝ)) :
    |p.sum (fun F w ↦ w * f (smulFinset g⁻¹ F)) - p.sum (fun F w ↦ w * f F)| ≤
      ‖f‖ * ∑ᶠ F : Finset X, |p (smulFinset g⁻¹ F) - p F| := by classical
  let e : Finset X ≃ Finset X :=
    ⟨smulFinset g⁻¹, smulFinset g, smulFinset_inv_smulFinset g, smulFinset_smulFinset_inv g⟩
  let S : Finset (Finset X) := p.support ∪ p.support.map ⟨smulFinset g⁻¹, smulFinset_injective g⁻¹⟩
  have h1 : p.sum (fun F w ↦ w * f (smulFinset g⁻¹ F)) = ∑ F ∈ S, p (smulFinset g F) * f F := by
    rw [← Finset.sum_subset Finset.subset_union_right fun F _ hF ↦ by
      simp only [Finset.mem_map, Function.Embedding.coeFn_mk, not_exists, not_and] at hF
      have h0 : smulFinset g F ∉ p.support := fun hm ↦
        hF (smulFinset g F) hm (smulFinset_smulFinset_inv g F)
      rw [Finsupp.notMem_support_iff.1 h0, zero_mul]]
    simp [Finsupp.sum, Finset.sum_map]
  have h2 : p.sum (fun F w ↦ w * f F) = ∑ F ∈ S, p F * f F := Finset.sum_subset
    Finset.subset_union_left fun _ _ hF ↦ by simp [Finsupp.notMem_support_iff.1 hF]
  have h3 : ∑ᶠ F : Finset X, |p (smulFinset g⁻¹ F) - p F| = ∑ F ∈ S, |p (smulFinset g F) - p F| :=
    ((finsum_congr fun F ↦ by simp only [e, Equiv.coe_fn_mk, smulFinset_inv_smulFinset,
      abs_sub_comm]).trans (finsum_comp_equiv e (f := fun F ↦ |p (smulFinset g F) - p F|))).trans <|
      finsum_eq_sum_of_support_subset _ fun F hF ↦ by
        rw [Function.mem_support, ne_eq, abs_eq_zero, sub_eq_zero] at hF; by_cases h0 : p F = 0
        · exact Finset.mem_coe.2 <| Finset.mem_union_right _ <| Finset.mem_map.2 ⟨smulFinset g F,
            Finsupp.mem_support_iff.2 fun h1 ↦ hF (h1.trans h0.symm), smulFinset_smulFinset_inv g F⟩
        · exact Finset.mem_coe.2 <| Finset.mem_union_left _ <| Finsupp.mem_support_iff.2 h0
  rw [h1, h2, h3, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun F _ ↦ ?_)
  rw [← sub_mul, abs_mul, mul_comm ‖f‖]; exact mul_le_mul_of_nonneg_left
    (by simpa [Real.norm_eq_abs] using lp.norm_apply_le_norm ENNReal.top_ne_zero f F) (abs_nonneg _)

/-- **Reiter sufficient criterion for extensive amenability**. -/
theorem isExtensivelyAmenable_of_reiter {G X : Type*} [Group G] [MulAction G X]
    (h : ∀ (K : Finset G) (E : Finset X) {ε : ℝ}, 0 < ε →
      ∃ p : Finset X →₀ ℝ, (∀ F, 0 ≤ p F) ∧ p.sum (fun _ v ↦ v) = 1 ∧
        (∀ F ∈ p.support, E ⊆ F) ∧ ∀ g ∈ K, ∑ᶠ F : Finset X, |p (smulFinset g⁻¹ F) - p F| < ε) :
    IsExtensivelyAmenable G X := by classical
  let ι := Finset G × Finset X × ℕ
  choose p hp0 hp1 hpsupp hpdiff using fun i : ι ↦
    h i.1 i.2.1 (by positivity : (0 : ℝ) < 1 / (i.2.2 + 1))
  have _ : (atTop : Filter ι).NeBot := atTop_neBot
  let 𝒰 : Ultrafilter ι := Ultrafilter.of atTop
  have hu : (𝒰 : Filter ι) ≤ atTop := Ultrafilter.of_le atTop
  let eval (f : ℓ^∞(Finset X, ℝ)) (i : ι) : ℝ := (p i).sum fun F w ↦ w * f F
  have heval_mem (f : ℓ^∞(Finset X, ℝ)) (i : ι) : eval f i ∈ Set.Icc (-‖f‖) ‖f‖ :=
    have hterm (F : Finset X) : |p i F * f F| ≤ p i F * ‖f‖ := by
      rw [abs_mul, abs_of_nonneg (hp0 i F)]; exact mul_le_mul_of_nonneg_left
        (by simpa [Real.norm_eq_abs] using lp.norm_apply_le_norm ENNReal.top_ne_zero f F) (hp0 i F)
    Set.mem_Icc.2 <| abs_le.1 <| (Finset.abs_sum_le_sum_abs _ _).trans <|
      (Finset.sum_le_sum fun F _ ↦ hterm F).trans_eq
        (by rw [← Finset.sum_mul, show ∑ F ∈ (p i).support, p i F = 1 from hp1 i, one_mul])
  choose mFun hmFun using fun f : ℓ^∞(Finset X, ℝ) ↦ isCompact_Icc.ultrafilter_le_nhds'
    (𝒰.map (eval f)) (Filter.mem_map.2 (Eventually.of_forall (heval_mem f)))
  have hm (f : ℓ^∞(Finset X, ℝ)) : Tendsto (eval f) 𝒰 (𝓝 (mFun f)) := (hmFun f).2
  let m : ℓ^∞(Finset X, ℝ) →ₚ[ℝ] ℝ :=
    { toFun := mFun
      map_add' := fun f₁ f₂ ↦ tendsto_nhds_unique (hm (f₁ + f₂)) <| (show eval (f₁ + f₂) =
        fun i ↦ eval f₁ i + eval f₂ i from funext fun i ↦ by
          simp only [eval, Finsupp.sum, FunLike.coe_add, Pi.add_apply, mul_add,
            Finset.sum_add_distrib]) ▸ (hm f₁).add (hm f₂)
      map_smul' := fun c f ↦ tendsto_nhds_unique (hm (c • f)) <| (show eval (c • f) =
        fun i ↦ c * eval f i from funext fun i ↦ by
          simp only [eval, Finsupp.sum, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
            Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring) ▸ (hm f).const_mul c
      monotone' := fun f₁ f₂ h12 ↦ le_of_tendsto_of_tendsto (hm f₁) (hm f₂) <| Eventually.of_forall
        fun i ↦ Finset.sum_le_sum fun F _ ↦ mul_le_mul_of_nonneg_left (h12 F) (hp0 i F) }
  refine ⟨m, tendsto_nhds_unique (hm 1) ((funext fun i ↦ by
      simpa only [eval, Finsupp.sum, FunLike.coe_one, Pi.one_apply, mul_one] using hp1 i :
        eval 1 = fun _ ↦ 1) ▸ tendsto_const_nhds), fun g f ↦ ?_, fun E ↦ ?_⟩
  · have hdiff : Tendsto (fun i ↦ eval (lp.compRightInfty (smulFinset g⁻¹) f) i - eval f i)
        𝒰 (𝓝 0) := by
      rw [Metric.tendsto_nhds]; intro δ hδ; obtain ⟨N, hN⟩ := exists_nat_gt (‖f‖ / δ)
      refine hu (eventually_atTop.2 ⟨({g}, ∅, N), fun i hi ↦ ?_⟩); rw [Real.dist_eq, sub_zero]
      have hlt : ‖f‖ * (1 / (i.2.2 + 1 : ℝ)) < δ := by
        have hNle : (N : ℝ) ≤ i.2.2 := Nat.cast_le.mpr hi.2.2
        rw [mul_one_div, div_lt_iff₀ (by positivity : (0 : ℝ) < i.2.2 + 1)]
        exact ((div_lt_iff₀ hδ).mp (lt_of_lt_of_le hN (by linarith))).trans_eq (mul_comm _ _)
      rw [show eval (lp.compRightInfty (smulFinset g⁻¹) f) i =
          (p i).sum (fun F w ↦ w * f (smulFinset g⁻¹ F)) from
        Finset.sum_congr rfl fun F _ ↦ congrArg (p i F * ·) (lp.compRightInfty_apply _ _ _)]
      exact (finsum_shift_norm_bound (p i) g f).trans_lt ((mul_le_mul_of_nonneg_left
        (hpdiff i g (hi.1 (Finset.mem_singleton_self g))).le (norm_nonneg f)).trans_lt hlt)
    exact sub_eq_zero.mp (tendsto_nhds_unique ((hm _).sub (hm f)) hdiff)
  · have hconst : ∀ᶠ i in 𝒰, eval (supersetFinsetIndicator E) i = 1 :=
      hu (eventually_atTop.2 ⟨(∅, E, 0), fun i hi ↦ by
        simp only [eval, Finsupp.sum]; rw [Finset.sum_congr rfl fun F hF ↦ by
          rw [supersetFinsetIndicator_apply_of_subset ((hpsupp i F hF).trans' hi.2.1), mul_one]]
        exact hp1 i⟩)
    exact tendsto_nhds_unique (hm (supersetFinsetIndicator E))
      (tendsto_const_nhds.congr' (hconst.mono fun _ h ↦ h.symm))
/-- **Reiter `ℓ¹` characterization of extensive amenability**. -/
theorem isExtensivelyAmenable_iff_reiter {G X : Type*} [Group G] [MulAction G X] :
    IsExtensivelyAmenable G X ↔ ∀ (K : Finset G) (E : Finset X) {ε : ℝ}, 0 < ε →
      ∃ p : Finset X →₀ ℝ, (∀ F, 0 ≤ p F) ∧ p.sum (fun _ v ↦ v) = 1 ∧
        (∀ F ∈ p.support, E ⊆ F) ∧ ∀ g ∈ K, ∑ᶠ F : Finset X, |p (smulFinset g⁻¹ F) - p F| < ε := by
  refine ⟨fun hm K E ε hε ↦ ?_, isExtensivelyAmenable_of_reiter⟩
  classical
  obtain ⟨m, hm1, hminv, hmE⟩ := hm
  let v : {F : Finset X // E ⊆ F} → K → lp (fun _ : Finset X ↦ ℝ) 1 :=
    fun F g ↦ lp.single 1 (smulFinset (g : G) F.val) 1 - lp.single 1 F.val 1
  have hcl : (0 : K → lp (fun _ : Finset X ↦ ℝ) 1) ∈ closure (convexHull ℝ (Set.range v)) := by
    by_contra hnot
    obtain ⟨Λ, u, hΛ0, hΛ⟩ :=
      geometric_hahn_banach_point_closed (convex_convexHull ℝ _).closure isClosed_closure hnot
    rw [map_zero] at hΛ0; let f : K → Finset X → ℝ := fun g F ↦ Λ (Pi.single g (lp.single 1 F 1))
    have hv (F : {F : Finset X // E ⊆ F}) :
        Λ (v F) = ∑ g : K, (f g (smulFinset (g : G) F.val) - f g F.val) := by
      conv_lhs => rw [← Finset.univ_sum_single (v F)]
      simp only [v, map_sum, Pi.single_sub, map_sub, Finset.sum_sub_distrib, f]
    let Φ (g : K) : ℓ^∞(Finset X, ℝ) := lp.ofForallNormLe (f g) ‖Λ‖ fun F ↦ by
      simpa [f, Pi.norm_single] using Λ.le_opNorm (Pi.single g (lp.single 1 F 1))
    let H : ℓ^∞(Finset X, ℝ) := ∑ g : K, (lp.compRightInfty (smulFinset (g : G)) (Φ g) - Φ g)
    have hH0 : m H = 0 := by
      simp only [H, map_sum, map_sub, fun g : K ↦ show m (lp.compRightInfty (smulFinset (g : G))
        (Φ g)) = m (Φ g) by simpa only [inv_inv] using hminv (g : G)⁻¹ (Φ g), sub_self,
        Finset.sum_const_zero]
    have hpt : u • (1 : ℓ^∞(Finset X, ℝ)) -
        (u + ‖H‖) • ((1 : ℓ^∞(Finset X, ℝ)) - supersetFinsetIndicator E) ≤ H := fun F ↦ by
      simp only [FunLike.coe_sub, FunLike.coe_smul, FunLike.coe_one, Pi.sub_apply, Pi.smul_apply,
        Pi.one_apply, smul_eq_mul, mul_one]
      by_cases hEF : E ⊆ F
      · rw [supersetFinsetIndicator_apply_of_subset hEF, sub_self, mul_zero, sub_zero]
        have hx := (hΛ _ (subset_closure (subset_convexHull ℝ _ ⟨⟨F, hEF⟩, rfl⟩))).le
        rw [hv] at hx; simpa only [H, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_sub,
          Pi.sub_apply, lp.compRightInfty_apply, Φ, lp.ofForallNormLe_apply] using hx
      · rw [supersetFinsetIndicator_apply_of_not_subset hEF, sub_zero, mul_one]
        linarith [neg_le.1 ((neg_le_abs (H F)).trans
          (lp.norm_apply_le_norm ENNReal.top_ne_zero H F))]
    have hle := OrderHomClass.mono m hpt
    rw [map_sub, map_smul, map_smul, map_sub, hm1, hmE E, sub_self, smul_eq_mul, smul_eq_mul,
      mul_one, mul_zero, sub_zero, hH0] at hle; linarith
  obtain ⟨c, hc, hcε⟩ := Metric.mem_closure_iff.1 hcl (ε / (#K + 1)) (by positivity)
  rw [dist_zero_left] at hcε; rw [convexHull_range_eq_exists_affineCombination] at hc
  obtain ⟨s, w, hw0, hw1, rfl⟩ := hc
  rw [Finset.affineCombination_eq_linear_combination _ _ _ hw1] at hcε
  let pFun : Finset X → ℝ := fun F ↦ ∑ x ∈ s, if x.val = F then w x else 0
  let p : Finset X →₀ ℝ := Finsupp.onFinset (s.image Subtype.val) pFun fun F hF ↦
    Classical.byContradiction fun hnot ↦ hF (Finset.sum_eq_zero fun x hx ↦
      ite_eq_right_iff.mpr fun h ↦ absurd (Finset.mem_image.2 ⟨x, hx, h⟩) hnot)
  have hp1 : p.sum (fun _ v ↦ v) = 1 := by
    rw [Finsupp.sum_of_support_subset p Finsupp.support_onFinset_subset _ (by simp), ← hw1]
    exact Finset.sum_comm.trans (Finset.sum_congr rfl fun x hx ↦ by
      simp [Finset.mem_image_of_mem _ hx])
  have hcomp (g : K) : ⇑((∑ x ∈ s, w x • v x) g) = fun F ↦ p (smulFinset (g : G)⁻¹ F) - p F := by
    ext F; rw [Finset.sum_apply, FunLike.coe_sum, Finset.sum_apply]
    simp only [v, Pi.smul_apply, FunLike.coe_smul, FunLike.coe_sub, Pi.sub_apply, smul_eq_mul,
      mul_sub, Finset.sum_sub_distrib, p, Finsupp.onFinset_apply, pFun]; congr 1
    · refine Finset.sum_congr rfl fun x _ ↦ ?_; simp only [lp.coeFn_single, Pi.single_apply]
      have hiff : F = smulFinset (g : G) x.val ↔ x.val = smulFinset (g : G)⁻¹ F :=
        ⟨fun h ↦ h ▸ (smulFinset_smulFinset_inv (g : G) x.val).symm,
         fun h ↦ h ▸ (smulFinset_inv_smulFinset (g : G) F).symm⟩
      simp only [hiff]; split_ifs <;> ring
    · refine Finset.sum_congr rfl fun x _ ↦ ?_
      simp only [lp.coeFn_single, Pi.single_apply, eq_comm]; split_ifs <;> ring
  refine ⟨p, fun F ↦ Finset.sum_nonneg fun x hx ↦ by split_ifs <;> [exact hw0 x hx; exact le_rfl],
    hp1, (fun F hF ↦ let ⟨x, _, hx⟩ := Finset.mem_image.1 (Finsupp.support_onFinset_subset hF)
      hx ▸ x.property), fun g hg ↦ ?_⟩
  let gK : K := ⟨g, hg⟩
  let supp : Finset (Finset X) := p.support ∪ p.support.map ⟨smulFinset g, smulFinset_injective g⟩
  have hsupp : Function.support (fun F : Finset X ↦ |p (smulFinset g⁻¹ F) - p F|) ⊆
      (supp : Set _) := fun F hF ↦ by
    rw [Function.mem_support, ne_eq, abs_eq_zero, sub_eq_zero] at hF; by_cases h0 : p F = 0
    · exact Finset.mem_coe.2 <| Finset.mem_union_right _ <| Finset.mem_map.2 ⟨smulFinset g⁻¹ F,
        Finsupp.mem_support_iff.2 fun h1 ↦ hF (h1.trans h0.symm), smulFinset_inv_smulFinset g F⟩
    · exact Finset.mem_coe.2 <| Finset.mem_union_left _ <| Finsupp.mem_support_iff.2 h0
  have hsum_le : ∑ F ∈ supp, |p (smulFinset g⁻¹ F) - p F| ≤ ‖∑ x ∈ s, w x • v x‖ := by
    refine le_of_eq_of_le ?_ (norm_le_pi_norm _ gK)
    rw [lp.norm_eq_tsum_rpow (by simp), hcomp gK]
    simp only [ENNReal.toReal_one, Real.rpow_one, Real.norm_eq_abs, div_one, gK]
    exact (tsum_eq_sum fun F hF ↦ Classical.byContradiction fun hne ↦
      hF (Finset.mem_coe.1 (hsupp (Function.mem_support.2 hne)))).symm
  have hKpos : (0 : ℝ) ≤ #K := Nat.cast_nonneg _
  exact (finsum_eq_sum_of_support_subset _ hsupp).trans_lt
    (hsum_le.trans_lt (hcε.trans_le ((div_le_iff₀ (by positivity)).2 (by nlinarith))))
end ReiterCharacterization

section Permanence
theorem isExtensivelyAmenable_of_finite {G X : Type*} [Group G] [MulAction G X] [Finite X] :
    IsExtensivelyAmenable G X := by classical
  have := Fintype.ofFinite X
  let m : ℓ^∞(Finset X, ℝ) →ₚ[ℝ] ℝ :=
    { toFun := fun f ↦ f Finset.univ, map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl, monotone' := fun _ _ h ↦ h Finset.univ }
  refine ⟨m, rfl, fun g f ↦ ?_,
    fun E ↦ supersetFinsetIndicator_apply_of_subset (Finset.subset_univ E)⟩
  change (lp.compRightInfty (smulFinset g⁻¹) f) Finset.univ = f Finset.univ
  have huniv : smulFinset g⁻¹ (Finset.univ : Finset X) = Finset.univ := by ext; simp
  rw [lp.compRightInfty_apply, huniv]

theorem IsExtensivelyAmenable.of_hom {G H X : Type*} [Group G] [Group H] [MulAction G X]
    [MulAction H X] (ρ : H →* G) (hact : ∀ (h : H) (x : X), h • x = ρ h • x)
    (hG : IsExtensivelyAmenable G X) : IsExtensivelyAmenable H X := by
  obtain ⟨m, hm1, hm, hmE⟩ := hG; refine ⟨m, hm1, fun h f ↦ ?_, hmE⟩
  have hsmul : (smulFinset h⁻¹ : Finset X → Finset X) = smulFinset (ρ h)⁻¹ := by
    ext F x; simp only [mem_smulFinset_iff_inv_smul_mem, inv_inv, hact]
  exact hsmul ▸ hm (ρ h) f
theorem IsExtensivelyAmenable.of_compHom {G H X : Type*} [Group G] [Group H] [MulAction G X]
    (ρ : H →* G) (hG : IsExtensivelyAmenable G X) :
    @IsExtensivelyAmenable H X _ (MulAction.compHom X ρ) :=
  let _ : MulAction H X := MulAction.compHom X ρ; hG.of_hom ρ (fun _ _ ↦ rfl)
theorem IsExtensivelyAmenable.of_subgroup {G X : Type*} [Group G] [MulAction G X]
    (H : Subgroup G) (hG : IsExtensivelyAmenable G X) : IsExtensivelyAmenable H X :=
  hG.of_hom H.subtype (fun _ _ ↦ rfl)
theorem IsExtensivelyAmenable.of_surjective_equivariant {G H X Y : Type*} [Group G] [Group H]
    [MulAction G X] [MulAction H Y] {σ : G →* H} (hσ : Surjective σ)
    {f : X → Y} (hf_surj : Surjective f) (hf : ∀ (g : G) (x : X), f (g • x) = σ g • f x)
    (hX : IsExtensivelyAmenable G X) : IsExtensivelyAmenable H Y := by classical
  obtain ⟨m, hm1, hminv, hmE⟩ := hX
  let push (φ : ℓ^∞(Finset Y, ℝ)) : ℓ^∞(Finset X, ℝ) := lp.compRightInfty (Finset.image f) φ
  let M : ℓ^∞(Finset Y, ℝ) →ₚ[ℝ] ℝ :=
    { toFun := fun φ ↦ m (push φ), map_add' := fun _ _ ↦ by simp [push, lp.compRightInfty_add]
      map_smul' := fun _ _ ↦ by simp [push, lp.compRightInfty_smul]
      monotone' := fun _ _ h12 ↦ OrderHomClass.mono m (lp.compRightInfty_mono _ h12) }
  refine ⟨M, show m (push 1) = 1 by dsimp only [push]; rw [lp.compRightInfty_one, hm1],
    fun k φ ↦ ?_, fun E_Y ↦ ?_⟩
  · obtain ⟨g, rfl⟩ := hσ k
    have hset (F : Finset X) : smulFinset (σ g)⁻¹ (Finset.image f F) =
        Finset.image f (smulFinset g⁻¹ F) := by
      ext y; simp only [Finset.mem_image, mem_smulFinset]
      exact ⟨fun ⟨_, ⟨x, hx, h1⟩, h2⟩ ↦ ⟨g⁻¹ • x, ⟨x, hx, rfl⟩, by rw [← h2, ← h1, hf, map_inv]⟩,
        fun ⟨x, ⟨y, hy, h1⟩, h2⟩ ↦ ⟨f y, ⟨y, hy, rfl⟩, by rw [← h2, ← h1, hf, map_inv]⟩⟩
    exact (congrArg m (lp.ext <| funext fun F ↦ by
      change (lp.compRightInfty (Finset.image f) (lp.compRightInfty (smulFinset (σ g)⁻¹) φ)) F =
        (lp.compRightInfty (smulFinset g⁻¹) (lp.compRightInfty (Finset.image f) φ)) F
      simp only [lp.compRightInfty_apply, hset])).trans (hminv g (push φ))
  · choose s hs using hf_surj; let E_X : Finset X := E_Y.image s
    have hpt : supersetFinsetIndicator E_X ≤ push (supersetFinsetIndicator E_Y) := fun F ↦ by
      change supersetFinsetIndicator E_X F ≤
        (lp.compRightInfty (Finset.image f) (supersetFinsetIndicator E_Y)) F
      rw [lp.compRightInfty_apply]; by_cases hF : E_X ⊆ F
      · rw [supersetFinsetIndicator_apply_of_subset hF, supersetFinsetIndicator_apply_of_subset
          fun y hy ↦ Finset.mem_image.2 ⟨s y, hF (Finset.mem_image_of_mem s hy), hs y⟩]
      · rw [supersetFinsetIndicator_apply_of_not_subset hF]
        exact zero_le_supersetFinsetIndicator E_Y (F.image f)
    have hge : m (push (supersetFinsetIndicator E_Y)) ≤ m 1 := OrderHomClass.mono m fun F ↦ by
      simpa [push, lp.compRightInfty_apply] using supersetFinsetIndicator_le_one E_Y (F.image f)
    exact le_antisymm (hm1 ▸ hge) (hmE E_X ▸ OrderHomClass.mono m hpt)
theorem isExtensivelyAmenable_iff_of_equiv_surjective {G H X Y : Type*} [Group G] [Group H]
    [MulAction G X] [MulAction H Y] {σ : G →* H} (hσ : Surjective σ)
    (e : X ≃ Y) (he : ∀ (g : G) (x : X), e (g • x) = σ g • e x) :
    IsExtensivelyAmenable G X ↔ IsExtensivelyAmenable H Y := by
  refine ⟨fun hX ↦ hX.of_surjective_equivariant hσ e.surjective he, fun hY ↦ ?_⟩
  let _ : MulAction G Y := MulAction.compHom Y σ
  exact (hY.of_compHom σ).of_surjective_equivariant (σ := MonoidHom.id G) surjective_id
    e.symm.surjective fun g y ↦ by
      apply e.injective; rw [e.apply_symm_apply, he, e.apply_symm_apply]; rfl
theorem isExtensivelyAmenable_iff_of_equiv {G X Y : Type*} [Group G] [MulAction G X]
    [MulAction G Y] (e : X ≃ Y) (he : ∀ (g : G) (x : X), e (g • x) = g • e x) :
    IsExtensivelyAmenable G X ↔ IsExtensivelyAmenable G Y :=
  isExtensivelyAmenable_iff_of_equiv_surjective (σ := MonoidHom.id G) surjective_id e he

private lemma isAmenable_of_isExtensivelyAmenable_push
    {G X Y : Type*} [Group G] [MulAction G X] [MulAction G Y]
    (hX : IsExtensivelyAmenable G X) (Q : Finset X → Finset Y)
    (hQ_ne : ∃ E₀ : Finset X, ∀ F, E₀ ⊆ F → (Q F).Nonempty)
    (hQ_eq : ∀ k : G, ∃ E_k : Finset X, ∀ F, E_k ⊆ F →
      Q (smulFinset k⁻¹ F) = smulFinset k⁻¹ (Q F)) : IsAmenable G Y := by classical
  obtain ⟨m, hm1, hminv, hmE⟩ := hX; obtain ⟨E₀, hE₀⟩ := hQ_ne
  let pushFun (φ : ℓ^∞(Y, ℝ)) (F : Finset X) : ℝ :=
    if (Q F).Nonempty then (#(Q F) : ℝ)⁻¹ * ∑ y ∈ Q F, φ y else 0
  have hpushBound (φ : ℓ^∞(Y, ℝ)) (F : Finset X) : ‖pushFun φ F‖ ≤ ‖φ‖ := by
    rw [Real.norm_eq_abs]; dsimp only [pushFun]; by_cases hF : (Q F).Nonempty
    · rw [ite_eq_left hF, abs_mul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
      have hcard_pos : (0 : ℝ) < #(Q F) := Nat.cast_pos.mpr hF.card_pos
      have hsum : |∑ y ∈ Q F, φ y| ≤ (#(Q F) : ℝ) * ‖φ‖ := (Finset.abs_sum_le_sum_abs _ _).trans <|
        (Finset.sum_le_sum fun y _ ↦ by
          simpa [Real.norm_eq_abs] using lp.norm_apply_le_norm ENNReal.top_ne_zero φ y).trans_eq
          (by simp)
      exact (mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hcard_pos.le)).trans_eq
        (by rw [← mul_assoc, inv_mul_cancel₀ hcard_pos.ne', one_mul])
    · rw [ite_eq_right hF, abs_zero]; exact norm_nonneg φ
  let Ψ (φ : ℓ^∞(Y, ℝ)) : ℓ^∞(Finset X, ℝ) := lp.ofForallNormLe (pushFun φ) ‖φ‖ (hpushBound φ)
  let M : ℓ^∞(Y, ℝ) →ₚ[ℝ] ℝ :=
    { toFun := fun φ ↦ m (Ψ φ)
      map_add' := fun φ₁ φ₂ ↦ (congrArg m <| lp.ext <| funext fun F ↦ by
        by_cases hF : (Q F).Nonempty
        · simp only [Ψ, lp.ofForallNormLe_apply, FunLike.coe_add, Pi.add_apply, pushFun,
            ite_eq_left hF, Finset.sum_add_distrib, mul_add]
        · simp [Ψ, pushFun, hF]).trans (map_add m _ _)
      map_smul' := fun c φ ↦ (congrArg m <| lp.ext <| funext fun F ↦ by
        by_cases hF : (Q F).Nonempty
        · simp only [Ψ, lp.ofForallNormLe_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
            pushFun, ite_eq_left hF, ← Finset.mul_sum, mul_left_comm]
        · simp [Ψ, pushFun, hF]).trans (map_smul m c (Ψ φ))
      monotone' := fun φ₁ φ₂ h12 ↦ OrderHomClass.mono m fun F ↦ by
        by_cases hF : (Q F).Nonempty
        · simp only [Ψ, lp.ofForallNormLe_apply, pushFun, ite_eq_left hF]
          exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y _ ↦ h12 y)
            (inv_nonneg.mpr (Nat.cast_nonneg _))
        · simp [Ψ, pushFun, hF] }
  refine isAmenable_iff_exists_positiveLinearMap.2 ⟨M, ?_, fun k φ ↦ ?_⟩
  · have hlow : supersetFinsetIndicator E₀ ≤ Ψ 1 := fun F ↦ by
      change supersetFinsetIndicator E₀ F ≤ Ψ 1 F; by_cases hF : E₀ ⊆ F
      · have hne := hE₀ F hF; rw [supersetFinsetIndicator_apply_of_subset hF]
        simp [Ψ, pushFun, hne, (Nat.cast_pos.mpr hne.card_pos).ne']
      · rw [supersetFinsetIndicator_apply_of_not_subset hF]
        by_cases hne : (Q F).Nonempty <;> simp [Ψ, pushFun, hne]
    exact le_antisymm ((OrderHomClass.mono m fun F ↦ by
        by_cases hne : (Q F).Nonempty <;> [simp [Ψ, pushFun, hne];
          simp [Ψ, pushFun, hne]]).trans_eq hm1)
      ((hmE E₀).symm.trans_le (OrderHomClass.mono m hlow))
  · obtain ⟨E_k, hEk⟩ := hQ_eq k
    let lhs := lp.compRightInfty (smulFinset k⁻¹) (Ψ φ)
    let rhs := Ψ (lp.compRightInfty (k⁻¹ • ·) φ)
    have hbound (F : Finset X) :
        |lhs F - rhs F| ≤ (2 * ‖φ‖) * (1 - supersetFinsetIndicator E_k F) := by
      by_cases hEF : E_k ⊆ F
      · have hne_iff : (smulFinset k⁻¹ (Q F)).Nonempty ↔ (Q F).Nonempty := by
          simp only [Finset.Nonempty, mem_smulFinset]
          exact ⟨fun ⟨_, ⟨y, hy, rfl⟩⟩ ↦ ⟨y, hy⟩, fun ⟨y, hy⟩ ↦ ⟨_, ⟨y, hy, rfl⟩⟩⟩
        have heq : lhs F = rhs F := by
          simp only [lhs, rhs, lp.compRightInfty_apply, Ψ, lp.ofForallNormLe_apply, pushFun,
            hEk F hEF]
          by_cases hF : (Q F).Nonempty
          · rw [ite_eq_left (hne_iff.2 hF), ite_eq_left hF, card_smulFinset, smulFinset_def,
              Finset.sum_map]; rfl
          · rw [ite_eq_right (mt hne_iff.1 hF), ite_eq_right hF]
        rw [heq, sub_self, abs_zero, supersetFinsetIndicator_apply_of_subset hEF, sub_self,
          mul_zero]
      · rw [supersetFinsetIndicator_apply_of_not_subset hEF, sub_zero, mul_one]
        have hl : |lhs F| ≤ ‖φ‖ := by
          simpa [Real.norm_eq_abs, lhs, Ψ] using hpushBound φ (smulFinset k⁻¹ F)
        have hr1 : |rhs F| ≤ ‖lp.compRightInfty (k⁻¹ • ·) φ‖ := by
          simpa [Real.norm_eq_abs, rhs, Ψ] using hpushBound (lp.compRightInfty (k⁻¹ • ·) φ) F
        exact (abs_sub _ _).trans (by linarith [hr1.trans (lp.norm_compRightInfty_le _ φ)])
    have hm_zero : m ((2 * ‖φ‖) • (1 - supersetFinsetIndicator E_k)) = 0 := by
      rw [map_smul, map_sub, hm1, hmE E_k, sub_self, smul_eq_mul, mul_zero]
    have h1 : 0 ≤ m (lhs - rhs) := by
      have := OrderHomClass.mono m (show -((2 * ‖φ‖) • (1 - supersetFinsetIndicator E_k)) ≤
        lhs - rhs from fun F ↦ by
          simpa only [FunLike.coe_neg, FunLike.coe_smul, FunLike.coe_sub, FunLike.coe_one,
            Pi.neg_apply, Pi.smul_apply, Pi.sub_apply, Pi.one_apply, smul_eq_mul] using
            (abs_le.1 (hbound F)).1)
      rwa [map_neg, hm_zero, neg_zero] at this
    have h2 : m (lhs - rhs) ≤ 0 := hm_zero ▸ OrderHomClass.mono m (show lhs - rhs ≤
      (2 * ‖φ‖) • (1 - supersetFinsetIndicator E_k) from fun F ↦ by
        simpa only [FunLike.coe_smul, FunLike.coe_sub, FunLike.coe_one, Pi.smul_apply, Pi.sub_apply,
          Pi.one_apply, smul_eq_mul] using (abs_le.1 (hbound F)).2)
    exact (sub_eq_zero.mp (map_sub m lhs rhs ▸ le_antisymm h2 h1)).symm.trans (hminv k (Ψ φ))
theorem IsExtensivelyAmenable.isAmenable {G X : Type*} [Group G] [MulAction G X] [Nonempty X]
    (h : IsExtensivelyAmenable G X) : IsAmenable G X :=
  isAmenable_of_isExtensivelyAmenable_push h id ⟨{Classical.arbitrary X}, fun _ hF ↦
    ⟨_, hF (Finset.mem_singleton_self _)⟩⟩ fun _ ↦ ⟨∅, fun _ _ ↦ rfl⟩
end Permanence
end MulAction

/-! ### 3. Symmetric-Difference Cocycles with Amenable Kernel -/

namespace MulAction
section SymmDiffCocycle
variable {G X : Type*} [Group G] [MulAction G X]
/-- Finite symmetric-difference `1`-cocycle `c : G → Set X`. -/
def IsFiniteSymmDiffCocycle (c : G → Set X) : Prop :=
  (∀ g : G, (c g).Finite) ∧ c 1 = ∅ ∧ ∀ g h : G, c (g * h) = (c g) ∆ (g • c h)
theorem isFiniteSymmDiffCocycle_def (c : G → Set X) : IsFiniteSymmDiffCocycle c =
    ((∀ g : G, (c g).Finite) ∧ c 1 = ∅ ∧ ∀ g h : G, c (g * h) = (c g) ∆ (g • c h)) := by rfl
@[simp, grind =] theorem isFiniteSymmDiffCocycle_iff {c : G → Set X} :
    IsFiniteSymmDiffCocycle c ↔
      (∀ g : G, (c g).Finite) ∧ c 1 = ∅ ∧ ∀ g h : G, c (g * h) = (c g) ∆ (g • c h) := Iff.rfl
private theorem smul_set_symmDiff_set (g : G) (A B : Set X) : g • (A ∆ B) = (g • A) ∆ (g • B) := by
  ext x; simp only [mem_smul_set_iff_inv_smul_mem, Set.mem_symmDiff]
theorem IsFiniteSymmDiffCocycle.finite {c : G → Set X} (hc : IsFiniteSymmDiffCocycle c) (g : G) :
    (c g).Finite := hc.1 g
theorem IsFiniteSymmDiffCocycle.map_one {c : G → Set X} (hc : IsFiniteSymmDiffCocycle c) :
    c 1 = ∅ := hc.2.1
theorem IsFiniteSymmDiffCocycle.map_mul {c : G → Set X} (hc : IsFiniteSymmDiffCocycle c)
    (g h : G) : c (g * h) = (c g) ∆ (g • c h) := hc.2.2 g h
theorem IsFiniteSymmDiffCocycle.inv_eq {c : G → Set X} (hc : IsFiniteSymmDiffCocycle c) (g : G) :
    c g⁻¹ = g⁻¹ • c g := by
  have h1 : c (g⁻¹ * g) = c g⁻¹ ∆ (g⁻¹ • c g) := hc.map_mul g⁻¹ g
  rw [inv_mul_cancel, hc.map_one] at h1; exact symmDiff_eq_bot.mp h1.symm
theorem IsFiniteSymmDiffCocycle.inv_mul {c : G → Set X} (hc : IsFiniteSymmDiffCocycle c)
    (k g : G) : c (k⁻¹ * g) = k⁻¹ • (c k ∆ c g) := by
  rw [hc.map_mul, hc.inv_eq, smul_set_symmDiff_set]
/-- Kernel subgroup `{g : G | c g = ∅}` of a finite symmetric-difference cocycle `c`. -/
def IsFiniteSymmDiffCocycle.kerSubgroup {c : G → Set X} (hc : IsFiniteSymmDiffCocycle c) :
    Subgroup G where
  carrier := {g : G | c g = ∅}
  one_mem' := hc.map_one
  mul_mem' {g h} hg hh := by
    change c (g * h) = ∅; change c g = ∅ at hg; change c h = ∅ at hh; simp [hc.map_mul, hg, hh]
  inv_mem' {g} hg := by
    change c g⁻¹ = ∅; change c g = ∅ at hg; rw [hc.inv_eq, hg, Set.smul_set_empty]
@[simp, grind =] theorem IsFiniteSymmDiffCocycle.mem_kerSubgroup_iff {c : G → Set X}
    (hc : IsFiniteSymmDiffCocycle c) {g : G} : g ∈ hc.kerSubgroup ↔ c g = ∅ := Iff.rfl
theorem isFiniteSymmDiffCocycle_symmDiff_smul (Y : Set X) (hY : ∀ g : G, (Y ∆ (g • Y)).Finite) :
    IsFiniteSymmDiffCocycle (fun g : G ↦ Y ∆ (g • Y)) := by
  refine ⟨hY, by simp [symmDiff_self], fun g h ↦ ?_⟩
  dsimp only; rw [mul_smul, smul_set_symmDiff_set]; ext x; simp only [Set.mem_symmDiff]; tauto
theorem kerSubgroup_symmDiff_smul_eq_stabilizer (Y : Set X) (hY : ∀ g : G, (Y ∆ (g • Y)).Finite) :
    (isFiniteSymmDiffCocycle_symmDiff_smul Y hY).kerSubgroup = stabilizer G Y := by
  ext g; simp only [IsFiniteSymmDiffCocycle.mem_kerSubgroup_iff, mem_stabilizer_iff]
  rw [← Set.bot_eq_empty, symmDiff_eq_bot, eq_comm]
/-- Finite-subset symmetric-difference `1`-cocycle `c : G → Finset X`. -/
def IsFinsetCocycle [DecidableEq X] (c : G → Finset X) : Prop :=
  c 1 = ∅ ∧ ∀ g h : G, c (g * h) = c g ∆ (g • c h)
theorem isFinsetCocycle_def [DecidableEq X] (c : G → Finset X) :
    IsFinsetCocycle c = (c 1 = ∅ ∧ ∀ g h : G, c (g * h) = c g ∆ (g • c h)) := by rfl
@[simp, grind =] theorem isFinsetCocycle_iff [DecidableEq X] {c : G → Finset X} :
    IsFinsetCocycle c ↔ c 1 = ∅ ∧ ∀ g h : G, c (g * h) = c g ∆ (g • c h) := Iff.rfl
theorem isFinsetCocycle_iff_coe [DecidableEq X] (c : G → Finset X) :
    IsFinsetCocycle c ↔ IsFiniteSymmDiffCocycle (fun g ↦ (c g : Set X)) := by
  simp only [isFinsetCocycle_iff, isFiniteSymmDiffCocycle_iff, Finset.finite_toSet, implies_true,
    true_and, Finset.coe_eq_empty, ← Finset.coe_smul_finset, ← Finset.coe_symmDiff, Finset.coe_inj]
/-- Under an extensively amenable action of `G` on `X`, `hc.kerSubgroup` is co-amenable in `G`. -/
theorem IsExtensivelyAmenable.coamenable_kerSubgroup_of_cocycle
    (hX : IsExtensivelyAmenable G X) {c : G → Set X} (hc : IsFiniteSymmDiffCocycle c) :
    hc.kerSubgroup.IsCoamenable := by classical
  let H := hc.kerSubgroup; rw [Subgroup.isCoamenable_iff]
  have hcoset : ∀ g₁ g₂ : G, QuotientGroup.leftRel H g₁ g₂ ↔ c g₁ = c g₂ := fun g₁ g₂ ↦ by
    rw [QuotientGroup.leftRel_apply, hc.mem_kerSubgroup_iff, hc.inv_mul]
    refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, symmDiff_self, Set.bot_eq_empty, Set.smul_set_empty]⟩
    have hsm := congrArg (g₁ • ·) h
    rw [smul_inv_smul, Set.smul_set_empty, ← Set.bot_eq_empty, symmDiff_eq_bot] at hsm; exact hsm
  let cBar : G ⧸ H → Set X := Quotient.lift c fun _ _ h ↦ (hcoset _ _).1 h
  have hcBar_inj : Function.Injective cBar := fun q₁ q₂ ↦
    Quotient.inductionOn₂ q₁ q₂ fun g₁ g₂ h ↦ Quotient.sound ((hcoset g₁ g₂).2 h)
  have hcBar_fin (q : G ⧸ H) : (cBar q).Finite := Quotient.inductionOn q hc.finite
  let Q (F : Finset X) : Set (G ⧸ H) := {q : G ⧸ H | cBar q ⊆ (F : Set X)}
  have hQ_fin (F : Finset X) : (Q F).Finite := by
    have : Finite (Q F) := Finite.of_injective
      (fun q : Q F ↦ (⟨(hcBar_fin q.val).toFinset, Finset.mem_powerset.2 fun _ hx ↦
        Finset.mem_coe.1 (q.property ((Set.Finite.mem_toFinset _).1 hx))⟩ : F.powerset))
      fun _ _ h ↦ Subtype.ext <| hcBar_inj <| by
        simpa using congrArg (fun s : Finset X ↦ (s : Set X)) (congrArg Subtype.val h)
    exact Set.toFinite (Q F)
  let Qfin (F : Finset X) : Finset (G ⧸ H) := (hQ_fin F).toFinset
  have hsymm_sub : ∀ (A B F : Set X), A ⊆ F → (A ∆ B ⊆ F ↔ B ⊆ F) := fun A B F hAF ↦
    ⟨fun hAB x hx ↦ if hxA : x ∈ A then hAF hxA else hAB (Or.inr ⟨hx, hxA⟩),
      fun hBF _ hx ↦ hx.elim (fun h ↦ hAF h.1) (fun h ↦ hBF h.1)⟩
  refine isAmenable_of_isExtensivelyAmenable_push hX Qfin
    ⟨∅, fun F _ ↦ ⟨QuotientGroup.mk 1, (hQ_fin F).mem_toFinset.2 <| by
      change cBar (QuotientGroup.mk 1) ⊆ _; simp [cBar, hc.map_one]⟩⟩
    fun k ↦ ⟨(hc.finite k).toFinset, fun F hkF ↦ ?_⟩
  ext q; rw [mem_smulFinset_iff_inv_smul_mem, inv_inv]
  simp only [Qfin, Set.Finite.mem_toFinset, Q, Set.mem_ofPred_eq]
  refine Quotient.inductionOn q fun g ↦ ?_
  change c g ⊆ (smulFinset k⁻¹ F : Set X) ↔ c (k * g) ⊆ (F : Set X)
  rw [coe_smulFinset, hc.map_mul, hsymm_sub (c k) (k • c g) (F : Set X)
    (fun x hx ↦ Finset.mem_coe.2 (hkF ((hc.finite k).mem_toFinset.2 hx)))]
  refine ⟨fun h x hx ↦ ?_, fun h x hx ↦ ?_⟩
  · obtain ⟨y, hy, rfl⟩ := Set.mem_smul_set.1 hx
    have hy' := h hy; rw [mem_smul_set_iff_inv_smul_mem, inv_inv] at hy'; exact hy'
  · rw [mem_smul_set_iff_inv_smul_mem, inv_inv]; exact h (Set.smul_mem_smul_set hx)
theorem IsExtensivelyAmenable.hasFoelnerSets_of_cocycle
    (hX : IsExtensivelyAmenable G X) {c : G → Set X} (hc : IsFiniteSymmDiffCocycle c)
    (hker : TauCeti.HasFoelnerSets hc.kerSubgroup) : TauCeti.HasFoelnerSets G :=
  (hX.coamenable_kerSubgroup_of_cocycle hc).hasFoelnerSets_iff.mpr hker
theorem IsExtensivelyAmenable.amenable_of_cocycle [TopologicalSpace G] [IsTopologicalGroup G]
    (hX : IsExtensivelyAmenable G X) {c : G → Set X} (hc : IsFiniteSymmDiffCocycle c)
    (hker : TauCeti.HasFoelnerSets hc.kerSubgroup) : TauCeti.Amenable G :=
  TauCeti.Amenable.of_hasFoelnerSets (hX.hasFoelnerSets_of_cocycle hc hker)
theorem IsExtensivelyAmenable.hasFoelnerSets_of_finsetCocycle [DecidableEq X]
    (hX : IsExtensivelyAmenable G X) {c : G → Finset X} (hc : IsFinsetCocycle c)
    (hker : TauCeti.HasFoelnerSets ((isFinsetCocycle_iff_coe c).1 hc).kerSubgroup) :
    TauCeti.HasFoelnerSets G :=
  hX.hasFoelnerSets_of_cocycle ((isFinsetCocycle_iff_coe c).1 hc) hker
theorem IsExtensivelyAmenable.hasFoelnerSets_of_stabilizer_set
    (hX : IsExtensivelyAmenable G X) (Y : Set X) (hY : ∀ g : G, (Y ∆ (g • Y)).Finite)
    (hstab : TauCeti.HasFoelnerSets (stabilizer G Y)) : TauCeti.HasFoelnerSets G :=
  hX.hasFoelnerSets_of_cocycle (isFiniteSymmDiffCocycle_symmDiff_smul Y hY)
    (kerSubgroup_symmDiff_smul_eq_stabilizer Y hY ▸ hstab)
theorem IsExtensivelyAmenable.amenable_of_stabilizer_set [TopologicalSpace G] [IsTopologicalGroup G]
    (hX : IsExtensivelyAmenable G X) (Y : Set X) (hY : ∀ g : G, (Y ∆ (g • Y)).Finite)
    (hstab : TauCeti.HasFoelnerSets (stabilizer G Y)) : TauCeti.Amenable G :=
  TauCeti.Amenable.of_hasFoelnerSets (hX.hasFoelnerSets_of_stabilizer_set Y hY hstab)
end SymmDiffCocycle
end MulAction

/-! ### 4. Piecewise Group, Full-Group Embedding, and Dirichlet-Potential Theorem -/

namespace MulAction
section PiecewiseSubgroup
variable (G X : Type*) [Group G] [MulAction G X]
/-- The **piecewise group** of a group action of `G` on `X`. -/
@[expose] def piecewiseSubgroup : Subgroup (Equiv.Perm X) where
  carrier := {φ : Equiv.Perm X | ∃ S : Set G, S.Finite ∧ ∀ x : X, ∃ s ∈ S, φ x = s • x}
  one_mem' := ⟨{1}, Set.finite_singleton 1, fun x ↦ ⟨1, Set.mem_singleton 1, (one_smul G x).symm⟩⟩
  mul_mem' := by
    rintro φ ψ ⟨S₁, hS₁, hφ⟩ ⟨S₂, hS₂, hψ⟩; refine ⟨S₁ * S₂, hS₁.mul hS₂, fun x ↦ ?_⟩
    obtain ⟨s₂, hs₂, hψx⟩ := hψ x; obtain ⟨s₁, hs₁, hφx⟩ := hφ (ψ x)
    exact ⟨s₁ * s₂, Set.mul_mem_mul hs₁ hs₂, by rw [Equiv.Perm.mul_apply, hφx, hψx, mul_smul]⟩
  inv_mem' := by
    rintro φ ⟨S, hS, hφ⟩; refine ⟨S⁻¹, hS.inv, fun x ↦ ?_⟩
    obtain ⟨s, hs, hφx⟩ := hφ (φ⁻¹ x)
    exact ⟨s⁻¹, Set.inv_mem_inv.mpr hs,
      (inv_smul_eq_iff.mpr ((φ.apply_symm_apply x).symm.trans hφx)).symm⟩
theorem piecewiseSubgroup_def : (piecewiseSubgroup G X : Set (Equiv.Perm X)) =
    {φ : Equiv.Perm X | ∃ S : Set G, S.Finite ∧ ∀ x : X, ∃ s ∈ S, φ x = s • x} := by rfl
variable {G X}
@[simp, grind =] theorem mem_piecewiseSubgroup_iff {φ : Equiv.Perm X} :
    φ ∈ piecewiseSubgroup G X ↔ ∃ S : Set G, S.Finite ∧ ∀ x : X, ∃ s ∈ S, φ x = s • x := Iff.rfl
theorem mem_piecewiseSubgroup_iff_finset {φ : Equiv.Perm X} :
    φ ∈ piecewiseSubgroup G X ↔ ∃ S : Finset G, ∀ x : X, ∃ s ∈ S, φ x = s • x :=
  ⟨fun ⟨_, hFin, hS⟩ ↦ ⟨hFin.toFinset, fun x ↦
    let ⟨s, hs, h⟩ := hS x; ⟨s, hFin.mem_toFinset.mpr hs, h⟩⟩,
    fun ⟨S, hS⟩ ↦ ⟨(S : Set G), S.finite_toSet, hS⟩⟩
variable (G X)
/-- Canonical homomorphism from `G` into the piecewise group `piecewiseSubgroup G X`. -/
@[expose] def toPiecewiseSubgroup : G →* piecewiseSubgroup G X where
  toFun g := ⟨MulAction.toPerm g, {g}, Set.finite_singleton g,
    fun _ ↦ ⟨g, Set.mem_singleton g, rfl⟩⟩
  map_one' := Subtype.ext (Equiv.ext fun x ↦ one_smul G x)
  map_mul' g h := Subtype.ext (Equiv.ext fun x ↦ mul_smul g h x)
@[simp, grind =] theorem coe_toPiecewiseSubgroup_apply (g : G) (x : X) :
    ((toPiecewiseSubgroup G X g : Equiv.Perm X) x) = g • x := by rfl
variable {G X}
theorem mem_orbit_iff_of_mem_piecewiseSubgroup {φ : Equiv.Perm X}
    (hφ : φ ∈ piecewiseSubgroup G X) (x₀ x : X) :
    φ x ∈ MulAction.orbit G x₀ ↔ x ∈ MulAction.orbit G x₀ := by
  have hfwd : ∀ ψ : Equiv.Perm X, ψ ∈ piecewiseSubgroup G X →
      ∀ y : X, y ∈ MulAction.orbit G x₀ → ψ y ∈ MulAction.orbit G x₀ := by
    rintro ψ ⟨_, -, hψ⟩ y hy; rw [MulAction.mem_orbit_iff] at hy ⊢
    obtain ⟨g, rfl⟩ := hy; obtain ⟨s, -, hψy⟩ := hψ (g • x₀)
    exact ⟨s * g, by rw [hψy, mul_smul]⟩
  exact ⟨fun h ↦ by simpa using hfwd φ⁻¹ ((piecewiseSubgroup G X).inv_mem hφ) (φ x) h, hfwd φ hφ x⟩
variable (G)
/-- Restriction homomorphism from `piecewiseSubgroup G X` to an orbit `MulAction.orbit G x₀`. -/
@[expose] def piecewiseOrbitRestrictionHom (x₀ : X) :
    piecewiseSubgroup G X →* piecewiseSubgroup G (MulAction.orbit G x₀) where
  toFun φ :=
    ⟨{ toFun := fun y ↦ ⟨(φ : Equiv.Perm X) y.val,
        (mem_orbit_iff_of_mem_piecewiseSubgroup φ.property x₀ y.val).2 y.property⟩
       invFun := fun y ↦ ⟨(φ⁻¹ : Equiv.Perm X) y.val,
        (mem_orbit_iff_of_mem_piecewiseSubgroup
            ((piecewiseSubgroup G X).inv_mem φ.property) x₀ y.val).2 y.property⟩
       left_inv := fun y ↦ Subtype.ext ((φ : Equiv.Perm X).symm_apply_apply y.val)
       right_inv := fun y ↦ Subtype.ext ((φ : Equiv.Perm X).apply_symm_apply y.val) },
      by rcases mem_piecewiseSubgroup_iff.1 φ.property with ⟨S, hFin, hS⟩
         exact ⟨S, hFin, fun y ↦ let ⟨s, hs, h⟩ := hS y.val; ⟨s, hs, Subtype.ext h⟩⟩⟩
  map_one' := Subtype.ext (Equiv.ext fun _ ↦ Subtype.ext rfl)
  map_mul' _ _ := Subtype.ext (Equiv.ext fun _ ↦ Subtype.ext rfl)
variable {G}
@[simp, grind =] theorem coe_piecewiseOrbitRestrictionHom_apply (x₀ : X)
    (φ : piecewiseSubgroup G X) (y : MulAction.orbit G x₀) :
    (((piecewiseOrbitRestrictionHom G x₀ φ : Equiv.Perm (MulAction.orbit G x₀)) y :
      MulAction.orbit G x₀) : X) = (φ : Equiv.Perm X) y.val := by rfl
end PiecewiseSubgroup

section TopologicalFullGroupBridge
variable {G Ω : Type*} [Group G] [TopologicalSpace Ω] [MulAction G Ω]
/-- Canonical embedding of `topologicalFullGroup G Ω` into `piecewiseSubgroup G Ω`. -/
@[expose] def topologicalFullGroupToPiecewiseHom [CompactSpace Ω] :
    topologicalFullGroup G Ω →* piecewiseSubgroup G Ω where
  toFun φ := ⟨(φ : Ω ≃ₜ Ω).toEquiv, mem_piecewiseSubgroup_iff.2 <| by
    obtain ⟨c, hc⟩ := (mem_topologicalFullGroup_iff).1 φ.property
    exact ⟨Set.range c, c.range_finite, fun x ↦ ⟨c x, ⟨x, rfl⟩, isOrbitCocycle_iff.1 hc x⟩⟩⟩
  map_one' := Subtype.ext (Equiv.ext fun _ ↦ rfl)
  map_mul' _ _ := Subtype.ext (Equiv.ext fun _ ↦ rfl)
@[simp, grind =] theorem coe_topologicalFullGroupToPiecewiseHom_apply [CompactSpace Ω]
    (φ : topologicalFullGroup G Ω) (x : Ω) :
    ((topologicalFullGroupToPiecewiseHom φ : Equiv.Perm Ω) x) = (φ : Ω ≃ₜ Ω) x := by rfl
theorem topologicalFullGroupToPiecewiseHom_injective [CompactSpace Ω] :
    Function.Injective (topologicalFullGroupToPiecewiseHom (G := G) (Ω := Ω)) := fun _ _ h ↦
  Subtype.ext (Homeomorph.ext fun x ↦
    congrArg (fun α : piecewiseSubgroup G Ω ↦ (α : Equiv.Perm Ω) x) h)
/-- Restriction of `topologicalFullGroup G Ω` to an orbit `MulAction.orbit G x₀`. -/
@[expose] def topologicalFullGroupOrbitPiecewiseHom [CompactSpace Ω] (x₀ : Ω) :
    topologicalFullGroup G Ω →* piecewiseSubgroup G (MulAction.orbit G x₀) :=
  (piecewiseOrbitRestrictionHom G x₀).comp topologicalFullGroupToPiecewiseHom
@[simp, grind =] theorem coe_topologicalFullGroupOrbitPiecewiseHom_apply [CompactSpace Ω]
    (x₀ : Ω) (φ : topologicalFullGroup G Ω) (y : MulAction.orbit G x₀) :
    (((topologicalFullGroupOrbitPiecewiseHom x₀ φ :
      Equiv.Perm (MulAction.orbit G x₀)) y : MulAction.orbit G x₀) : Ω) = (φ : Ω ≃ₜ Ω) y.val := rfl
theorem topologicalFullGroupOrbitPiecewiseHom_injective [CompactSpace Ω] [T2Space Ω]
    {x₀ : Ω} (hd : Dense (MulAction.orbit G x₀)) :
    Function.Injective (topologicalFullGroupOrbitPiecewiseHom x₀ (G := G)) := fun φ ψ h ↦
  Subtype.ext <| Homeomorph.ext <| congrFun <| Continuous.ext_on hd
    (φ : Ω ≃ₜ Ω).continuous (ψ : Ω ≃ₜ Ω).continuous fun x hx ↦ congrArg (fun
      α : piecewiseSubgroup G (MulAction.orbit G x₀) ↦
        ((α : Equiv.Perm (MulAction.orbit G x₀)) ⟨x, hx⟩ : Ω)) h
theorem topologicalFullGroupOrbitPiecewiseHom_injective_of_isMinimal [CompactSpace Ω] [T2Space Ω]
    [MulAction.IsMinimal G Ω] (x₀ : Ω) :
    Function.Injective (topologicalFullGroupOrbitPiecewiseHom x₀ (G := G)) :=
  topologicalFullGroupOrbitPiecewiseHom_injective (MulAction.dense_orbit G x₀)
end TopologicalFullGroupBridge

section PiecewisePotentials
private def trigAmplitude {X : Type*} [DecidableEq X] (f : X → ℝ) (L F : Finset X) : ℝ :=
  if F ⊆ L then
    (∏ x ∈ F, Real.sin ((Real.pi / 2) * f x)) * (∏ x ∈ L \ F, Real.cos ((Real.pi / 2) * f x))
  else 0
private lemma trigAmplitude_eq_of_subset {X : Type*} [DecidableEq X] {f : X → ℝ}
    {L₁ L₂ : Finset X} (hsub : L₁ ⊆ L₂) (hzero : ∀ x ∈ L₂ \ L₁, f x = 0) (F : Finset X) :
    trigAmplitude f L₁ F = trigAmplitude f L₂ F := by
  by_cases h1 : F ⊆ L₁
  · have hsplit : L₂ \ F = (L₁ \ F) ∪ (L₂ \ L₁) := by
      ext x; simp only [Finset.mem_sdiff, Finset.mem_union]
      exact ⟨fun ⟨hx2, hnxF⟩ ↦ if hx1 : x ∈ L₁ then Or.inl ⟨hx1, hnxF⟩ else Or.inr ⟨hx2, hx1⟩,
        fun h ↦ h.elim (fun ⟨hx1, hnxF⟩ ↦ ⟨hsub hx1, hnxF⟩)
          fun ⟨hx2, hnx1⟩ ↦ ⟨hx2, fun hxF ↦ hnx1 (h1 hxF)⟩⟩
    have hdisj : Disjoint (L₁ \ F) (L₂ \ L₁) :=
      Finset.disjoint_left.2 fun _ hx1 hx2 ↦ (Finset.mem_sdiff.1 hx2).2 (Finset.mem_sdiff.1 hx1).1
    have hone : ∏ x ∈ L₂ \ L₁, Real.cos ((Real.pi / 2) * f x) = 1 :=
      Finset.prod_eq_one fun x hx ↦ by rw [hzero x hx, mul_zero, Real.cos_zero]
    rw [trigAmplitude, ite_eq_left h1, trigAmplitude, ite_eq_left (h1.trans hsub),
      hsplit, Finset.prod_union hdisj, hone, mul_one]
  · rw [trigAmplitude, ite_eq_right h1]; by_cases h2 : F ⊆ L₂
    · obtain ⟨x₀, hx₀F, hx₀L₁⟩ := Finset.not_subset.1 h1
      rw [trigAmplitude, ite_eq_left h2, Finset.prod_eq_zero hx₀F
        (by rw [hzero x₀ (Finset.mem_sdiff.2 ⟨h2 hx₀F, hx₀L₁⟩), mul_zero, Real.sin_zero]), zero_mul]
    · rw [trigAmplitude, ite_eq_right h2]
private lemma trigAmplitude_comp_perm {X : Type*} [DecidableEq X] (f : X → ℝ)
    (σ : Equiv.Perm X) (L F : Finset X) :
    trigAmplitude f L (F.map σ.toEmbedding) =
      trigAmplitude (fun x ↦ f (σ x)) (L.map σ.symm.toEmbedding) F := by
  have hsub_iff : F.map σ.toEmbedding ⊆ L ↔ F ⊆ L.map σ.symm.toEmbedding :=
    ⟨fun h x hx ↦ Finset.mem_map.2 ⟨σ x, h (Finset.mem_map_of_mem _ hx), σ.symm_apply_apply x⟩,
      fun h y hy ↦ let ⟨x, hxF, hxy⟩ := Finset.mem_map.1 hy
        let ⟨z, hzL, hzx⟩ := Finset.mem_map.1 (h hxF)
        hxy ▸ (Equiv.symm_apply_eq σ |>.1 hzx).symm ▸ hzL⟩
  by_cases hF : F ⊆ L.map σ.symm.toEmbedding
  · have hdiff : L \ F.map σ.toEmbedding = (L.map σ.symm.toEmbedding \ F).map σ.toEmbedding := by
      ext y; simp only [Finset.mem_sdiff, Finset.mem_map, Equiv.toEmbedding_apply]; constructor
      · rintro ⟨hyL, hny⟩; exact ⟨σ.symm y, ⟨⟨y, hyL, rfl⟩,
          fun hm ↦ hny ⟨σ.symm y, hm, σ.apply_symm_apply y⟩⟩, σ.apply_symm_apply y⟩
      · rintro ⟨x, ⟨⟨z, hzL, hzx⟩, hnxF⟩, rfl⟩
        exact ⟨(Equiv.symm_apply_eq σ |>.1 hzx).symm ▸ hzL,
          fun ⟨_, hx', h⟩ ↦ hnxF (σ.injective h ▸ hx')⟩
    rw [trigAmplitude, ite_eq_left (hsub_iff.2 hF), trigAmplitude, ite_eq_left hF,
      Finset.prod_map, hdiff, Finset.prod_map]; rfl
  · rw [trigAmplitude, ite_eq_right (mt hsub_iff.1 hF), trigAmplitude, ite_eq_right hF]
private lemma sum_powerset_trigAmplitude_mul {X : Type*} [DecidableEq X] (a b : X → ℝ)
    (L : Finset X) : ∑ F ∈ L.powerset, trigAmplitude a L F * trigAmplitude b L F =
      ∏ x ∈ L, Real.cos ((Real.pi / 2) * (a x - b x)) := by
  induction L using Finset.induction_on with
  | empty => simp [trigAmplitude]
  | @insert x₀ L' hx₀ ih =>
    have hdisj : Disjoint L'.powerset (L'.powerset.image (insert x₀)) :=
      Finset.disjoint_left.2 fun _ hFL hFim ↦ let ⟨_, _, heq⟩ := Finset.mem_image.1 hFim
        hx₀ (Finset.mem_powerset.1 hFL (heq ▸ Finset.mem_insert_self x₀ _))
    have hinj : ∀ G₁ ∈ L'.powerset, ∀ G₂ ∈ L'.powerset, insert x₀ G₁ = insert x₀ G₂ → G₁ = G₂ :=
      fun _ h₁ _ h₂ heq ↦ (Finset.erase_insert fun h ↦ hx₀ ((Finset.mem_powerset.1 h₁) h)) ▸
        (Finset.erase_insert fun h ↦ hx₀ ((Finset.mem_powerset.1 h₂) h)) ▸ congrArg (·.erase x₀) heq
    have h0 (c : X → ℝ) {F : Finset X} (hF : F ∈ L'.powerset) :
        trigAmplitude c (insert x₀ L') F =
          Real.cos ((Real.pi / 2) * c x₀) * trigAmplitude c L' F := by
      have hFL := Finset.mem_powerset.1 hF
      have hdiff : insert x₀ L' \ F = insert x₀ (L' \ F) := by
        have hnxF : x₀ ∉ F := fun h ↦ hx₀ (hFL h)
        ext y; simp only [Finset.mem_sdiff, Finset.mem_insert]
        by_cases hy : y = x₀ <;> simp [hy, hnxF]
      rw [trigAmplitude, ite_eq_left (hFL.trans (Finset.subset_insert _ _)), trigAmplitude,
        ite_eq_left hFL, hdiff, Finset.prod_insert fun h ↦ hx₀ (Finset.mem_sdiff.1 h).1]; ring
    have h1 (c : X → ℝ) {F : Finset X} (hF : F ∈ L'.powerset) :
        trigAmplitude c (insert x₀ L') (insert x₀ F) =
          Real.sin ((Real.pi / 2) * c x₀) * trigAmplitude c L' F := by
      have hFL := Finset.mem_powerset.1 hF
      have hdiff : insert x₀ L' \ insert x₀ F = L' \ F := by
        ext y; simp only [Finset.mem_sdiff, Finset.mem_insert]
        by_cases hy : y = x₀ <;> simp [hy, hx₀]
      rw [trigAmplitude, ite_eq_left (Finset.insert_subset_insert x₀ hFL), trigAmplitude,
        ite_eq_left hFL, hdiff, Finset.prod_insert fun h ↦ hx₀ (hFL h)]; ring
    rw [Finset.powerset_insert, Finset.sum_union hdisj, Finset.sum_image hinj,
      Finset.sum_congr rfl fun F hF ↦ show trigAmplitude a _ F * trigAmplitude b _ F =
        (Real.cos ((Real.pi / 2) * a x₀) * Real.cos ((Real.pi / 2) * b x₀)) *
          (trigAmplitude a L' F * trigAmplitude b L' F) by rw [h0 a hF, h0 b hF]; ring,
      Finset.sum_congr rfl fun F hF ↦ show trigAmplitude a _ (insert x₀ F) *
          trigAmplitude b _ (insert x₀ F) =
        (Real.sin ((Real.pi / 2) * a x₀) * Real.sin ((Real.pi / 2) * b x₀)) *
          (trigAmplitude a L' F * trigAmplitude b L' F) by rw [h1 a hF, h1 b hF]; ring,
      ← Finset.mul_sum, ← Finset.mul_sum, ih, ← add_mul, Finset.prod_insert hx₀, mul_sub,
      ← Real.cos_sub]
private lemma one_sub_prod_le_sum_one_sub {ι : Type*} (s : Finset ι) (c : ι → ℝ)
    (hc : ∀ i ∈ s, 0 ≤ c i ∧ c i ≤ 1) : 1 - ∏ i ∈ s, c i ≤ ∑ i ∈ s, (1 - c i) := by classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t hat ih =>
    have ha := hc a (Finset.mem_insert_self a t)
    have ht : ∀ i ∈ t, 0 ≤ c i ∧ c i ≤ 1 := fun i hi ↦ hc i (Finset.mem_insert_of_mem hi)
    have hprod_mem : 0 ≤ ∏ i ∈ t, c i ∧ ∏ i ∈ t, c i ≤ 1 := Finset.prod_induction c
      (fun x ↦ 0 ≤ x ∧ x ≤ 1) (fun _ _ hx hy ↦ ⟨mul_nonneg hx.1 hy.1,
        (mul_le_mul_of_nonneg_left hy.2 hx.1).trans (by linarith [hx.2])⟩) ⟨zero_le_one, le_rfl⟩ ht
    rw [Finset.prod_insert hat, Finset.sum_insert hat]; nlinarith [ih ht]
private lemma infNetworkEnergy_eq_half_sum_nb {V : Type*} {c : V → V → ℝ≥0}
    (hc : ProbabilityTheory.IsLocallyFiniteConductance c) {f : V → ℝ} {M T : Finset V}
    (hM : Function.support f ⊆ (M : Set V))
    (hnb : ∀ x ∈ M, ∀ y, c x y ≠ 0 → y ∈ T) (hMT : M ⊆ T) :
    ProbabilityTheory.infNetworkEnergy c f =
      (1 / 2 : ℝ) * ∑ x ∈ T, ∑ y ∈ T, (c x y : ℝ) * (f x - f y) ^ 2 :=
  ProbabilityTheory.infNetworkEnergy_eq_half_sum_of_support_subset hc
    (hM.trans (Finset.coe_subset.2 hMT)) fun x hx y hy ↦
      Finset.mem_coe.2 (hnb x (Finset.mem_coe.1 (hM hx)) y
        (by simpa [Function.mem_support] using hy))
private lemma sum_shift_sq_le_two_infNetworkEnergy {G X : Type*} [Group G] [MulAction G X]
    {S : Set G} (hFin : S.Finite) {σ : Equiv.Perm X}
    (hσ : ∀ x, x ≠ σ x → (SimpleGraph.leftSchreier G (X := X) S).Adj x (σ x))
    (N : Finset X) {f : X → ℝ} (hf_fin : (Function.support f).Finite) :
    ∑ x ∈ N, (f x - f (σ x)) ^ 2 ≤ 2 * ProbabilityTheory.infNetworkEnergy
      (SimpleGraph.leftSchreier G (X := X) S).unitConductance f := by classical
  let Γ := SimpleGraph.leftSchreier G (X := X) S
  let _ := SimpleGraph.locallyFiniteLeftSchreier (X := X) G hFin
  let M := hf_fin.toFinset; let T := N ∪ M ∪ M.biUnion fun x ↦ Γ.neighborFinset x
  have hT_nb2 (x : X) (_ : x ∈ T) :
      (f x - f (σ x)) ^ 2 ≤ ∑ y ∈ T, (Γ.unitConductance x y : ℝ) * (f x - f y) ^ 2 := by
    by_cases hfx : f x = f (σ x)
    · rw [hfx, sub_self, zero_pow two_ne_zero]
      exact Finset.sum_nonneg fun _ _ ↦ mul_nonneg (NNReal.coe_nonneg _) (sq_nonneg _)
    · have hadj : Γ.Adj x (σ x) := hσ x fun h ↦ hfx (congrArg f h)
      have hσT : σ x ∈ T := by
        by_cases hfy : f (σ x) = 0
        · exact Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨x, hf_fin.mem_toFinset.2
            (Function.mem_support.2 fun h ↦ hfx (h.trans hfy.symm)),
            (SimpleGraph.mem_neighborFinset Γ x (σ x)).2 hadj⟩)
        · exact Finset.mem_union_left _ (Finset.mem_union_right _
            (hf_fin.mem_toFinset.2 (Function.mem_support.2 hfy)))
      simpa [SimpleGraph.unitConductance_of_adj hadj] using Finset.single_le_sum
        (f := fun y ↦ (Γ.unitConductance x y : ℝ) * (f x - f y) ^ 2)
        (fun _ _ ↦ mul_nonneg (NNReal.coe_nonneg _) (sq_nonneg _)) hσT
  rw [infNetworkEnergy_eq_half_sum_nb
    (SimpleGraph.isLocallyFiniteConductance_unitConductance_leftSchreier G hFin)
    (fun _ h ↦ Finset.mem_coe.2 (hf_fin.mem_toFinset.2 h))
    (fun x hx y hy ↦ Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨x, hx,
      (SimpleGraph.mem_neighborFinset Γ x y).2 (Classical.byContradiction fun hn ↦
        hy (SimpleGraph.unitConductance_of_not_adj hn))⟩))
    (Finset.subset_union_right.trans Finset.subset_union_left)]
  calc ∑ x ∈ N, (f x - f (σ x)) ^ 2
      ≤ ∑ x ∈ T, (f x - f (σ x)) ^ 2 := Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.subset_union_left.trans Finset.subset_union_left) fun _ _ _ ↦ sq_nonneg _
    _ ≤ ∑ x ∈ T, ∑ y ∈ T, (Γ.unitConductance x y : ℝ) * (f x - f y) ^ 2 := Finset.sum_le_sum hT_nb2
    _ = 2 * ((1 / 2 : ℝ) * ∑ x ∈ T, ∑ y ∈ T, (Γ.unitConductance x y : ℝ) * (f x - f y) ^ 2) := by
          ring
/-- **Global Dirichlet-potential criterion for extensive amenability of piecewise actions**. -/
theorem isExtensivelyAmenable_piecewiseSubgroup_of_global_potentials
    (G X : Type*) [Group G] [MulAction G X]
    (hpot : ∀ (S : Set G), S.Finite → S⁻¹ = S →
      ∀ (E : Finset X) {δ : ℝ}, 0 < δ →
        ∃ f : X → ℝ, (Function.support f).Finite ∧ (∀ x, 0 ≤ f x ∧ f x ≤ 1) ∧
          (∀ x ∈ E, f x = 1) ∧ ProbabilityTheory.infNetworkEnergy
            (SimpleGraph.leftSchreier G (X := X) S).unitConductance f < δ) :
    IsExtensivelyAmenable (piecewiseSubgroup G X) X := by classical
  choose wit hwit using fun φ : piecewiseSubgroup G X ↦ φ.property
  refine isExtensivelyAmenable_of_reiter fun K E ε hε ↦ ?_
  let S₀ : Finset G := K.biUnion fun φ ↦ (hwit φ).1.toFinset
  let S : Set G := (S₀ : Set G) ∪ (S₀ : Set G)⁻¹
  have hS_fin : S.Finite := S₀.finite_toSet.union S₀.finite_toSet.inv
  have hS_symm : S⁻¹ = S := by ext x; simp only [S, Set.mem_inv, Set.mem_union, inv_inv, or_comm]
  let δ : ℝ := ε ^ 2 / (2 * Real.pi ^ 2 + 1); have hδ : 0 < δ := by positivity
  obtain ⟨f, hf_fin, hf_range, hf_E, hf_en⟩ := hpot S hS_fin hS_symm E hδ
  let M : Finset X := hf_fin.toFinset
  have hf_zero : ∀ x ∉ M, f x = 0 := fun x hx ↦
    Classical.byContradiction fun h0 ↦ hx (hf_fin.mem_toFinset.2 h0)
  have hEM : E ⊆ M := fun x hx ↦
    hf_fin.mem_toFinset.2 (Function.mem_support.2 (by rw [hf_E x hx]; exact one_ne_zero))
  let p : Finset X →₀ ℝ := Finsupp.onFinset M.powerset (fun F ↦ (trigAmplitude f M F) ^ 2)
    fun F hF ↦ Finset.mem_powerset.2 <| Classical.byContradiction fun hnot ↦
      hF (by simp [trigAmplitude, hnot])
  have hp1 : p.sum (fun _ v ↦ v) = 1 := by
    rw [Finsupp.sum_of_support_subset p Finsupp.support_onFinset_subset _ (by simp)]
    simp_rw [show ∀ F, p F = (trigAmplitude f M F) ^ 2 from fun _ ↦ rfl, sq]
    rw [sum_powerset_trigAmplitude_mul f f M]; exact Finset.prod_eq_one fun _ _ ↦ by simp
  have hpsupp : ∀ F ∈ p.support, E ⊆ F := fun F hF ↦ by
    have hFM := Finset.mem_powerset.1 (Finsupp.support_onFinset_subset hF)
    have hne : trigAmplitude f M F ≠ 0 := fun h0 ↦ (Finsupp.mem_support_iff.1 hF) (by simp [p, h0])
    rw [trigAmplitude, ite_eq_left hFM, mul_ne_zero_iff] at hne; intro x hxE; by_contra hxF
    exact hne.2 (Finset.prod_eq_zero (Finset.mem_sdiff.2 ⟨hEM hxE, hxF⟩)
      (by rw [hf_E x hxE, mul_one, Real.cos_pi_div_two]))
  refine ⟨p, fun _ ↦ sq_nonneg _, hp1, hpsupp, fun g hgK ↦ ?_⟩
  let N : Finset X := M ∪ M.map g.val.toEmbedding
  let a : Finset X → ℝ := trigAmplitude f N
  let b : Finset X → ℝ := trigAmplitude (fun x ↦ f (g.val.symm x)) N
  have ha_eq (F : Finset X) : trigAmplitude f M F = a F :=
    trigAmplitude_eq_of_subset Finset.subset_union_left
      (fun x hx ↦ hf_zero x (Finset.mem_sdiff.1 hx).2) F
  have hb_eq (F : Finset X) : trigAmplitude f M (smulFinset g⁻¹ F) = b F := by
    rw [show smulFinset g⁻¹ F = F.map g.val.symm.toEmbedding from rfl,
      trigAmplitude_comp_perm f g.val.symm M F]
    exact trigAmplitude_eq_of_subset Finset.subset_union_right (fun x hx ↦ hf_zero _ fun hxM ↦
      (Finset.mem_sdiff.1 hx).2 (Finset.mem_map.2 ⟨g.val.symm x, hxM, g.val.apply_symm_apply x⟩)) F
  have ha_sq : ∑ F ∈ N.powerset, a F ^ 2 = 1 := by
    simp_rw [sq]; rw [sum_powerset_trigAmplitude_mul]; exact Finset.prod_eq_one fun _ _ ↦ by simp
  have hb_sq : ∑ F ∈ N.powerset, b F ^ 2 = 1 := by
    simp_rw [sq]; rw [sum_powerset_trigAmplitude_mul]; exact Finset.prod_eq_one fun _ _ ↦ by simp
  have hsupp_diff : Function.support (fun F : Finset X ↦ |p (smulFinset g⁻¹ F) - p F|) ⊆
      (N.powerset : Set (Finset X)) := fun F hF ↦ by
    rw [Function.mem_support, ne_eq, abs_eq_zero] at hF
    rw [Finset.mem_coe, Finset.mem_powerset]; by_contra hFN
    have hFM : ¬ F ⊆ M := fun h ↦ hFN (h.trans Finset.subset_union_left)
    have hFgM : ¬ smulFinset g⁻¹ F ⊆ M := fun h ↦ hFN fun x hx ↦ Finset.subset_union_right
      (Finset.mem_map.2 ⟨g.val.symm x, h (mem_smulFinset.2 ⟨x, hx, rfl⟩), g.val.apply_symm_apply x⟩)
    rw [smulFinset_eq_smul] at hFgM; exact hF (by simp [p, trigAmplitude, hFM, hFgM])
  have hsum_eq :
      ∑ᶠ F : Finset X, |p (smulFinset g⁻¹ F) - p F| = ∑ F ∈ N.powerset, |a F ^ 2 - b F ^ 2| :=
    (finsum_eq_sum_of_support_subset _ hsupp_diff).trans (Finset.sum_congr rfl fun F _ ↦ by
      change |trigAmplitude f M (smulFinset g⁻¹ F) ^ 2 - trigAmplitude f M F ^ 2| =
        |a F ^ 2 - b F ^ 2|
      rw [ha_eq F, hb_eq F, abs_sub_comm])
  have hcs : (∑ F ∈ N.powerset, |a F ^ 2 - b F ^ 2|) ^ 2 ≤
      (∑ F ∈ N.powerset, (a F - b F) ^ 2) * (∑ F ∈ N.powerset, (a F + b F) ^ 2) := by
    rw [Finset.sum_congr rfl fun F _ ↦ by rw [sq_sub_sq, abs_mul, mul_comm]]
    simpa only [sq_abs] using
      Finset.sum_mul_sq_le_sq_mul_sq N.powerset (fun F ↦ |a F - b F|) (fun F ↦ |a F + b F|)
  have hdiff_sq : ∑ F ∈ N.powerset, (a F - b F) ^ 2 =
      2 * (1 - ∏ x ∈ N, Real.cos ((Real.pi / 2) * (f x - f (g.val.symm x)))) := by
    simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]
    rw [ha_sq, hb_sq, sum_powerset_trigAmplitude_mul]; ring
  have hadd_sq : ∑ F ∈ N.powerset, (a F + b F) ^ 2 ≤ 4 :=
    (Finset.sum_le_sum fun F _ ↦ by nlinarith [sq_nonneg (a F - b F)] :
      ∑ F ∈ N.powerset, (a F + b F) ^ 2 ≤ ∑ F ∈ N.powerset, 2 * (a F ^ 2 + b F ^ 2)).trans_eq
      (by rw [← Finset.mul_sum, Finset.sum_add_distrib, ha_sq, hb_sq]; norm_num)
  have hprod_bound : 1 - ∏ x ∈ N, Real.cos ((Real.pi / 2) * (f x - f (g.val.symm x))) ≤
      (Real.pi ^ 2 / 8) * ∑ x ∈ N, (f x - f (g.val.symm x)) ^ 2 :=
    (one_sub_prod_le_sum_one_sub N _ fun x _ ↦ ⟨Real.cos_nonneg_of_mem_Icc (abs_le.1 (by
        have hfx := hf_range x; have hfgx := hf_range (g.val.symm x)
        rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ Real.pi / 2)]
        exact mul_le_of_le_one_right (by positivity) (abs_le.2 ⟨by linarith, by linarith⟩))),
        Real.cos_le_one _⟩).trans <|
      (Finset.sum_le_sum fun x _ ↦ show 1 - Real.cos ((Real.pi / 2) * (f x - f (g.val.symm x))) ≤
        (Real.pi ^ 2 / 8) * (f x - f (g.val.symm x)) ^ 2 by
        linarith [Real.one_sub_sq_div_two_le_cos (x := (Real.pi / 2) * (f x - f (g.val.symm x)))])
        |>.trans_eq (Finset.mul_sum _ _ _).symm
  have hsum_le_en := sum_shift_sq_le_two_infNetworkEnergy hS_fin (fun x hne ↦ by
    obtain ⟨s, hs, hgs⟩ := (hwit g).2 (g.val.symm x)
    have hxy : g.val (g.val.symm x) = s • g.val.symm x := hgs; rw [g.val.apply_symm_apply] at hxy
    exact (SimpleGraph.leftSchreier_adj G).2 ⟨hne, s, Set.mem_union_left _
      (Finset.mem_coe.2 (Finset.mem_biUnion.2 ⟨g, hgK, (hwit g).1.mem_toFinset.2 hs⟩)),
      Or.inr hxy⟩) N hf_fin
  refine (sq_lt_sq₀ (finsum_nonneg fun _ ↦ abs_nonneg _) hε.le).1 ?_
  rw [hsum_eq]
  calc (∑ F ∈ N.powerset, |a F ^ 2 - b F ^ 2|) ^ 2
      ≤ (∑ F ∈ N.powerset, (a F - b F) ^ 2) * 4 :=
          hcs.trans (mul_le_mul_of_nonneg_left hadd_sq (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
    _ = 8 * (1 - ∏ x ∈ N, Real.cos ((Real.pi / 2) * (f x - f (g.val.symm x)))) := by
          rw [hdiff_sq]; ring
    _ ≤ Real.pi ^ 2 * ∑ x ∈ N, (f x - f (g.val.symm x)) ^ 2 :=
          (mul_le_mul_of_nonneg_left hprod_bound (by norm_num)).trans_eq (by ring)
    _ ≤ 2 * Real.pi ^ 2 * ProbabilityTheory.infNetworkEnergy
          (SimpleGraph.leftSchreier G (X := X) S).unitConductance f :=
          (mul_le_mul_of_nonneg_left hsum_le_en (by positivity)).trans_eq (by ring)
    _ < (2 * Real.pi ^ 2 + 1) * δ := by nlinarith [hf_en, show (0 : ℝ) ≤ Real.pi ^ 2 by positivity]
    _ = ε ^ 2 := by dsimp only [δ]; field_simp
private lemma mem_orbit_quotient_out_iff {H X : Type*} [Group H] [MulAction H X]
    (q : MulAction.orbitRel.Quotient H X) (x : X) :
    x ∈ MulAction.orbit H q.out ↔ Quotient.mk (MulAction.orbitRel H X) x = q := by
  have hqout : Quotient.mk (MulAction.orbitRel H X) q.out = q := Quotient.out_eq q
  exact MulAction.mem_orbit_iff.trans
    ⟨fun ⟨h, hh⟩ ↦ (Quotient.sound (MulAction.orbitRel_apply.2 ⟨h, hh⟩)).trans hqout,
      fun h ↦ MulAction.orbitRel_apply.1 (Quotient.exact (h.trans hqout.symm))⟩
/-- **From orbit-wise Dirichlet potentials to global Dirichlet potentials**. -/
theorem exists_global_potential_of_orbit_potentials {G X : Type*} [Group G] [MulAction G X]
    {S : Set G} (hFin : S.Finite)
    (hpot : ∀ (x : X) (E : Finset (MulAction.orbit (Subgroup.closure S) x)) {δ : ℝ}, 0 < δ →
      ∃ f : MulAction.orbit (Subgroup.closure S) x → ℝ,
        (Function.support f).Finite ∧ (∀ y, 0 ≤ f y ∧ f y ≤ 1) ∧ (∀ y ∈ E, f y = 1) ∧
        ProbabilityTheory.infNetworkEnergy
          (SimpleGraph.leftSchreier (Subgroup.closure S) (Subtype.val ⁻¹' S)).unitConductance f < δ)
    (E : Finset X) {δ : ℝ} (hδ : 0 < δ) :
    ∃ f : X → ℝ, (Function.support f).Finite ∧ (∀ x, 0 ≤ f x ∧ f x ≤ 1) ∧
      (∀ x ∈ E, f x = 1) ∧ ProbabilityTheory.infNetworkEnergy
        (SimpleGraph.leftSchreier G (X := X) S).unitConductance f < δ := by classical
  let H := Subgroup.closure S; let Γ := SimpleGraph.leftSchreier G (X := X) S
  let _ := SimpleGraph.locallyFiniteLeftSchreier (X := X) G hFin
  let Q : Finset (MulAction.orbitRel.Quotient H X) := E.image (Quotient.mk (MulAction.orbitRel H X))
  by_cases hQne : Q.Nonempty
  · have hQpos : (0 : ℝ) < Q.card := Nat.cast_pos.mpr hQne.card_pos
    choose fOrb hfOrb_fin hfOrb_rng hfOrb_E hfOrb_en using
      fun q : MulAction.orbitRel.Quotient H X ↦
        hpot q.out (E.subtype fun x ↦ x ∈ MulAction.orbit H q.out) (div_pos hδ hQpos)
    let fExt (q : MulAction.orbitRel.Quotient H X) (x : X) : ℝ :=
      if hx : x ∈ MulAction.orbit H q.out then fOrb q ⟨x, hx⟩ else 0
    let f : X → ℝ := fun x ↦ ∑ q ∈ Q, fExt q x
    let M : Finset X := Q.biUnion fun q ↦ (hfOrb_fin q).toFinset.image Subtype.val
    let T : Finset X := M ∪ M.biUnion fun x ↦ Γ.neighborFinset x
    have hf_M : Function.support f ⊆ (M : Set X) := fun x hx ↦ by
      obtain ⟨q, hqQ, hqx⟩ := Finset.exists_ne_zero_of_sum_ne_zero (Function.mem_support.1 hx)
      by_cases hxo : x ∈ MulAction.orbit H q.out
      · dsimp only [fExt] at hqx; rw [dite_eq_left hxo] at hqx
        exact Finset.mem_coe.2 (Finset.mem_biUnion.2 ⟨q, hqQ,
          Finset.mem_image.2 ⟨⟨x, hxo⟩, (hfOrb_fin q).mem_toFinset.2 hqx, rfl⟩⟩)
      · exact absurd (dite_eq_right hxo) hqx
    have hsum_single (qx : MulAction.orbitRel.Quotient H X)
        {g : MulAction.orbitRel.Quotient H X → ℝ} (hg : ∀ q' ≠ qx, g q' = 0) :
        ∑ q ∈ Q, g q = if qx ∈ Q then g qx else 0 := by
      split_ifs with hqQ
      · exact Finset.sum_eq_single qx (fun q' _ hq' ↦ hg q' hq') (fun h ↦ absurd hqQ h)
      · exact Finset.sum_eq_zero fun q' hq' ↦ hg q' fun h ↦ hqQ (h ▸ hq')
    have hf_at (x : X) : f x = if Quotient.mk (MulAction.orbitRel H X) x ∈ Q then
        fExt (Quotient.mk (MulAction.orbitRel H X) x) x else 0 :=
      hsum_single _ fun q' hq' ↦ dite_eq_right fun hx' ↦
        hq' ((mem_orbit_quotient_out_iff q' x).1 hx').symm
    have hpt (x y : X) : (Γ.unitConductance x y : ℝ) * (f x - f y) ^ 2 =
        ∑ q ∈ Q, (Γ.unitConductance x y : ℝ) * (fExt q x - fExt q y) ^ 2 := by
      by_cases hadj : Γ.Adj x y
      · let qx := Quotient.mk (MulAction.orbitRel H X) x
        have hqy : Quotient.mk (MulAction.orbitRel H X) y = qx :=
          (mem_orbit_quotient_out_iff qx y).1
            ((SimpleGraph.mem_orbit_iff_of_leftSchreier_adj Subgroup.subset_closure hadj).1
              ((mem_orbit_quotient_out_iff qx x).2 rfl))
        have hout {q' : MulAction.orbitRel.Quotient H X} (hq' : q' ≠ qx) :
            fExt q' x = 0 ∧ fExt q' y = 0 :=
          ⟨dite_eq_right fun hx ↦ hq' ((mem_orbit_quotient_out_iff q' x).1 hx).symm,
           dite_eq_right fun hy ↦ hq' (((mem_orbit_quotient_out_iff q' y).1 hy).symm.trans hqy)⟩
        have hfx := hf_at x
        have hfy : f y = if qx ∈ Q then fExt qx y else 0 := by rw [hf_at y, hqy]
        have hsum := hsum_single qx (g := fun q ↦
          (Γ.unitConductance x y : ℝ) * (fExt q x - fExt q y) ^ 2) fun q' hq' ↦ by
            rw [(hout hq').1, (hout hq').2, sub_self, zero_pow two_ne_zero, mul_zero]
        rw [hfx, hfy, hsum]; by_cases hqQ : qx ∈ Q <;> simp [qx, hqQ]
      · simp [SimpleGraph.unitConductance_of_not_adj (show ¬ Γ.Adj x y from hadj)]
    have hS_H : (Subtype.val ⁻¹' S : Set H).Finite := hFin.preimage Subtype.val_injective.injOn
    have horb_sum (q : MulAction.orbitRel.Quotient H X) (hqQ : q ∈ Q) :
        (1 / 2 : ℝ) * ∑ x ∈ T, ∑ y ∈ T, (Γ.unitConductance x y : ℝ) * (fExt q x - fExt q y) ^ 2 =
          ProbabilityTheory.infNetworkEnergy (SimpleGraph.leftSchreier H
            (X := MulAction.orbit H q.out) (Subtype.val ⁻¹' S)).unitConductance (fOrb q) := by
      let Tq := T.subtype fun x ↦ x ∈ MulAction.orbit H q.out
      let Γq := SimpleGraph.leftSchreier H (X := MulAction.orbit H q.out) (Subtype.val ⁻¹' S)
      have hTqf : Function.support (fOrb q) ⊆ (Tq : Set _) := fun u hu ↦ Finset.mem_coe.2
        (Finset.mem_subtype.2 (Finset.mem_union_left _ (Finset.mem_biUnion.2 ⟨q, hqQ,
          Finset.mem_image.2 ⟨u, (hfOrb_fin q).mem_toFinset.2 hu, rfl⟩⟩)))
      have hTqnb : ∀ u ∈ Function.support (fOrb q),
          Function.support (Γq.unitConductance u) ⊆ (Tq : Set _) := fun u hu v hv ↦
        Finset.mem_coe.2 (Finset.mem_subtype.2 (Finset.mem_union_right _ (Finset.mem_biUnion.2
          ⟨u.val, Finset.mem_biUnion.2 ⟨q, hqQ, Finset.mem_image.2
            ⟨u, (hfOrb_fin q).mem_toFinset.2 hu, rfl⟩⟩,
                (SimpleGraph.mem_neighborFinset Γ u.val v.val).2
            ((SimpleGraph.leftSchreier_orbit_adj_iff Subgroup.subset_closure u v).1
              (Classical.byContradiction fun hn ↦ hv (SimpleGraph.unitConductance_of_not_adj
                (show ¬ Γq.Adj u v from hn))))⟩)))
      have hsum_filt (g : X → ℝ) (hg : ∀ x ∈ T, x ∉ MulAction.orbit H q.out → g x = 0) :
          ∑ x ∈ T, g x = ∑ u ∈ Tq, g u.val := by
        have hmap : Tq.map (Function.Embedding.subtype _) =
            T.filter (· ∈ MulAction.orbit H q.out) := by ext; simp [Tq]
        rw [← Finset.sum_filter_add_sum_filter_not T (fun x ↦ x ∈ MulAction.orbit H q.out),
          Finset.sum_eq_zero fun x hx ↦ hg x (Finset.mem_filter.1 hx).1 (Finset.mem_filter.1 hx).2,
          add_zero, ← hmap, Finset.sum_map]; rfl
      have hcross {x y : X} (hx : x ∉ MulAction.orbit H q.out ∨ y ∉ MulAction.orbit H q.out) :
          (Γ.unitConductance x y : ℝ) * (fExt q x - fExt q y) ^ 2 = 0 := by
        by_cases hadj : Γ.Adj x y
        · have hiff := SimpleGraph.mem_orbit_iff_of_leftSchreier_adj
            Subgroup.subset_closure hadj (H := H) (x := q.out)
          rcases hx with h | h
          · simp [fExt, h, mt hiff.2 h]
          · simp [fExt, h, mt hiff.1 h]
        · simp [SimpleGraph.unitConductance_of_not_adj hadj]
      rw [ProbabilityTheory.infNetworkEnergy_eq_half_sum_of_support_subset
        (SimpleGraph.isLocallyFiniteConductance_unitConductance_leftSchreier H hS_H) hTqf hTqnb,
        hsum_filt _ fun _ _ hx ↦ Finset.sum_eq_zero fun _ _ ↦ hcross (Or.inl hx)]
      congr 1; refine Finset.sum_congr rfl fun u _ ↦
        (hsum_filt _ fun _ _ hy ↦ hcross (Or.inr hy)).trans (Finset.sum_congr rfl fun v _ ↦ ?_)
      have heq_adj : Γ.Adj u.val v.val ↔ Γq.Adj u v :=
        (SimpleGraph.leftSchreier_orbit_adj_iff Subgroup.subset_closure u v).symm
      by_cases hadj : Γq.Adj u v
      · dsimp only [fExt]; rw [dite_eq_left u.property, dite_eq_left v.property,
          SimpleGraph.unitConductance_of_adj (heq_adj.2 hadj),
          show Γq.unitConductance u v = 1 from SimpleGraph.unitConductance_of_adj hadj]
      · rw [SimpleGraph.unitConductance_of_not_adj (mt heq_adj.1 hadj),
          show Γq.unitConductance u v = 0 from SimpleGraph.unitConductance_of_not_adj hadj]; simp
    have hf_en : ProbabilityTheory.infNetworkEnergy Γ.unitConductance f < δ := by
      rw [infNetworkEnergy_eq_half_sum_nb
        (SimpleGraph.isLocallyFiniteConductance_unitConductance_leftSchreier G hFin) hf_M
        (fun x hx y hy ↦ Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨x, hx,
          (SimpleGraph.mem_neighborFinset Γ x y).2
            (Classical.byContradiction fun hn ↦ hy (SimpleGraph.unitConductance_of_not_adj hn))⟩))
        Finset.subset_union_left,
        Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ hpt x y,
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm, Finset.sum_comm, Finset.mul_sum,
        Finset.sum_congr rfl fun q hqQ ↦ horb_sum q hqQ]
      exact (Finset.sum_lt_sum_of_nonempty hQne fun q _ ↦ hfOrb_en q).trans_eq
        (by simp [mul_div_cancel₀ δ hQpos.ne'])
    refine ⟨f, M.finite_toSet.subset hf_M, fun x ↦ ?_, fun x hxE ↦ ?_, hf_en⟩
    · rw [hf_at x]; by_cases hqQ : Quotient.mk (MulAction.orbitRel H X) x ∈ Q
      · rw [ite_eq_left hqQ]; dsimp only [fExt]
        rw [dite_eq_left ((mem_orbit_quotient_out_iff _ x).2 rfl)]; exact hfOrb_rng _ _
      · rw [ite_eq_right hqQ]; exact ⟨le_rfl, zero_le_one⟩
    · rw [hf_at x, ite_eq_left (Finset.mem_image_of_mem _ hxE)]; dsimp only [fExt]
      rw [dite_eq_left ((mem_orbit_quotient_out_iff _ x).2 rfl)]
      exact hfOrb_E _ _ (Finset.mem_subtype.2 hxE)
  · have hE_emp : E = ∅ := Finset.not_nonempty_iff_eq_empty.1 fun hne ↦
      hQne (hne.image (Quotient.mk (MulAction.orbitRel H X)))
    refine ⟨0, by simp, fun _ ↦ ⟨le_rfl, zero_le_one⟩, fun x hx ↦ absurd hx (hE_emp ▸ by simp), ?_⟩
    rw [ProbabilityTheory.infNetworkEnergy_def]; simpa using hδ

/-- **Juschenko–Matte Bon–Monod–de la Salle orbit-potential criterion**. -/
theorem isExtensivelyAmenable_piecewiseSubgroup_of_orbit_potentials
    (G X : Type*) [Group G] [MulAction G X]
    (hpot : ∀ (S : Set G), S.Finite → S⁻¹ = S →
      ∀ (x : X) (E : Finset (MulAction.orbit (Subgroup.closure S) x)) {δ : ℝ}, 0 < δ →
        ∃ f : MulAction.orbit (Subgroup.closure S) x → ℝ,
          (Function.support f).Finite ∧ (∀ y, 0 ≤ f y ∧ f y ≤ 1) ∧ (∀ y ∈ E, f y = 1) ∧
          ProbabilityTheory.infNetworkEnergy (SimpleGraph.leftSchreier (Subgroup.closure S)
            (Subtype.val ⁻¹' S)).unitConductance f < δ) :
    IsExtensivelyAmenable (piecewiseSubgroup G X) X :=
  isExtensivelyAmenable_piecewiseSubgroup_of_global_potentials G X fun S hFin hSymm E _ hδ ↦
    exists_global_potential_of_orbit_potentials hFin (hpot S hFin hSymm) E hδ
private lemma abs_clamp01_sub_le (a b : ℝ) : |max 0 (min 1 a) - max 0 (min 1 b)| ≤ |a - b| :=
  ((abs_max_sub_max_le_max 0 (min 1 a) 0 (min 1 b)).trans_eq (by simp)).trans
    ((abs_min_sub_min_le_max 1 a 1 b).trans_eq (by simp))
private lemma exists_finset_potential_of_effectiveConductanceInf_eq_zero {V : Type*}
    {c : V → V → ℝ≥0} (hc : ProbabilityTheory.IsLocallyFiniteConductance c)
    (hcond : ∀ a : V, ProbabilityTheory.effectiveConductanceInf c a = 0)
    (E : Finset V) {δ : ℝ} (hδ : 0 < δ) :
    ∃ f : V → ℝ, (Function.support f).Finite ∧ (∀ y, 0 ≤ f y ∧ f y ≤ 1) ∧
      (∀ y ∈ E, f y = 1) ∧ ProbabilityTheory.infNetworkEnergy c f < δ := by classical
  by_cases hEne : E.Nonempty
  · have hEpos : (0 : ℝ) < E.card := Nat.cast_pos.mpr hEne.card_pos
    let δy : ℝ := δ / E.card; have hδy : 0 < δy := div_pos hδ hEpos
    have hex_single (a : V) : ∃ g : V → ℝ, (Function.support g).Finite ∧
        (∀ y, 0 ≤ g y ∧ g y ≤ 1) ∧ g a = 1 ∧ ProbabilityTheory.infNetworkEnergy c g < δy := by
      have hsInf : sInf {e : ℝ | ∃ f : V → ℝ, f a = 1 ∧ (Function.support f).Finite ∧
          e = ProbabilityTheory.infNetworkEnergy c f} < δy := by
        rw [← ProbabilityTheory.effectiveConductanceInf_def, hcond a]; exact hδy
      have hne : {e : ℝ | ∃ f : V → ℝ, f a = 1 ∧ (Function.support f).Finite ∧
          e = ProbabilityTheory.infNetworkEnergy c f}.Nonempty :=
        ⟨_, fun x ↦ if x = a then 1 else 0, by simp, (Set.finite_singleton a).subset fun x hx ↦ by
          simpa [Function.mem_support] using hx, rfl⟩
      obtain ⟨_, ⟨f₀, hfa, hf₀_fin, rfl⟩, he_lt⟩ := (csInf_lt_iff
        ⟨0, by rintro _ ⟨f, -, -, rfl⟩; exact ProbabilityTheory.infNetworkEnergy_nonneg c f⟩ hne).1
        hsInf
      let g : V → ℝ := fun y ↦ max 0 (min 1 (f₀ y))
      let M₀ := hf₀_fin.toFinset; let S₀ := M₀ ∪ M₀.biUnion fun x ↦ (hc.finite_support x).toFinset
      have hS₀_nb : ∀ x ∈ M₀, ∀ y, c x y ≠ 0 → y ∈ S₀ := fun x hx y hy ↦ Finset.mem_union_right _
        (Finset.mem_biUnion.2 ⟨x, hx, (hc.finite_support x).mem_toFinset.2
          (Function.mem_support.2 hy)⟩)
      have hg_en : ProbabilityTheory.infNetworkEnergy c g ≤
          ProbabilityTheory.infNetworkEnergy c f₀ := by
        rw [infNetworkEnergy_eq_half_sum_nb hc (fun _ h ↦ Finset.mem_coe.2
            (hf₀_fin.mem_toFinset.2 h)) hS₀_nb Finset.subset_union_left,
          infNetworkEnergy_eq_half_sum_nb hc (fun x hx ↦ Finset.mem_coe.2
            (hf₀_fin.mem_toFinset.2 fun h0 ↦ hx (by simp [g, h0]))) hS₀_nb
            Finset.subset_union_left]
        exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun y _ ↦
          mul_le_mul_of_nonneg_left (sq_le_sq.2 (abs_clamp01_sub_le (f₀ x) (f₀ y)))
            (NNReal.coe_nonneg _)) (by positivity)
      exact ⟨g, hf₀_fin.subset fun y hy ↦ mt (fun h0 ↦ by simp [g, h0]) hy,
        fun y ↦ ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩, by simp [g, hfa],
        hg_en.trans_lt he_lt⟩
    choose g hg_fin hg_rng hg_a hg_en using hex_single
    let f : V → ℝ := fun x ↦ E.sup' hEne fun a ↦ g a x
    have hf_rng (x : V) : 0 ≤ f x ∧ f x ≤ 1 :=
      ⟨let ⟨a₀, ha₀⟩ := hEne; (hg_rng a₀ x).1.trans (Finset.le_sup' (fun a ↦ g a x) ha₀),
        Finset.sup'_le hEne _ fun a _ ↦ (hg_rng a x).2⟩
    let A := E.biUnion fun a ↦ (hg_fin a).toFinset
    let S := A ∪ A.biUnion fun x ↦ (hc.finite_support x).toFinset
    have hS_nb : ∀ x ∈ A, ∀ y, c x y ≠ 0 → y ∈ S := fun x hx y hy ↦ Finset.mem_union_right _
      (Finset.mem_biUnion.2 ⟨x, hx, (hc.finite_support x).mem_toFinset.2
        (Function.mem_support.2 hy)⟩)
    have hsq_pt (x y : V) : (f x - f y) ^ 2 ≤ ∑ a ∈ E, (g a x - g a y) ^ 2 := by
      have hle_half (u v : V) (_ : f v ≤ f u) :
          (f u - f v) ^ 2 ≤ ∑ a ∈ E, (g a u - g a v) ^ 2 := by
        obtain ⟨au, hau, hfu⟩ := Finset.exists_mem_eq_sup' hEne fun a ↦ g a u
        have h2 : f u - f v ≤ g au u - g au v :=
          hfu ▸ sub_le_sub_left (Finset.le_sup' (fun a ↦ g a v) hau) _
        exact (by nlinarith : (f u - f v) ^ 2 ≤ (g au u - g au v) ^ 2).trans
          (Finset.single_le_sum (fun a _ ↦ sq_nonneg (g a u - g a v)) hau)
      rcases le_total (f x) (f y) with hle | hle
      · exact ((hle_half y x hle).trans_eq' (by ring)).trans_eq
          (Finset.sum_congr rfl fun _ _ ↦ by ring)
      · exact hle_half x y hle
    have hf_A : Function.support f ⊆ (A : Set V) := fun x hx ↦ by
      by_contra hxA; apply Function.mem_support.1 hx; apply le_antisymm
      · exact Finset.sup'_le hEne _ fun a ha ↦ (Classical.byContradiction fun hne ↦
          hxA (Finset.mem_coe.2 (Finset.mem_biUnion.2 ⟨a, ha, (hg_fin a).mem_toFinset.2 hne⟩))).le
      · obtain ⟨a₀, ha₀⟩ := hEne; exact (Classical.byContradiction fun hne ↦ hxA (Finset.mem_coe.2
          (Finset.mem_biUnion.2 ⟨a₀, ha₀, (hg_fin a₀).mem_toFinset.2 hne⟩))).symm.le.trans
          (Finset.le_sup' (fun a ↦ g a x) ha₀)
    have hf_en : ProbabilityTheory.infNetworkEnergy c f < δ := by
      rw [infNetworkEnergy_eq_half_sum_nb hc hf_A hS_nb Finset.subset_union_left]
      have hsum_en : ∑ a ∈ E, ProbabilityTheory.infNetworkEnergy c (g a) =
          (1 / 2 : ℝ) * ∑ x ∈ S, ∑ y ∈ S, ∑ a ∈ E, (c x y : ℝ) * (g a x - g a y) ^ 2 := by
        rw [Finset.sum_congr rfl fun a ha ↦ infNetworkEnergy_eq_half_sum_nb hc
          (fun x hx ↦ Finset.mem_coe.2 (Finset.mem_biUnion.2
            ⟨a, ha, (hg_fin a).mem_toFinset.2 hx⟩)) hS_nb Finset.subset_union_left,
          ← Finset.mul_sum, Finset.sum_comm]
        congr 1; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      calc (1 / 2 : ℝ) * ∑ x ∈ S, ∑ y ∈ S, (c x y : ℝ) * (f x - f y) ^ 2
            ≤ ∑ a ∈ E, ProbabilityTheory.infNetworkEnergy c (g a) := by
              rw [hsum_en]; gcongr with x _ y _; rw [← Finset.mul_sum]
              exact mul_le_mul_of_nonneg_left (hsq_pt x y) (NNReal.coe_nonneg _)
        _ < ∑ _a ∈ E, δy := Finset.sum_lt_sum_of_nonempty hEne fun a _ ↦ hg_en a
        _ = δ := by simp [δy, mul_div_cancel₀ δ hEpos.ne']
    exact ⟨f, A.finite_toSet.subset hf_A, hf_rng, fun a ha ↦
      le_antisymm (hf_rng a).2 ((hg_a a).symm.le.trans (Finset.le_sup' (fun b ↦ g b a) ha)), hf_en⟩
  · have hE_emp : E = ∅ := Finset.not_nonempty_iff_eq_empty.1 hEne
    refine ⟨0, by simp, fun _ ↦ ⟨le_rfl, zero_le_one⟩, fun x hx ↦ absurd hx (hE_emp ▸ by simp), ?_⟩
    rw [ProbabilityTheory.infNetworkEnergy_def]; simpa using hδ
/-- **Effective-conductance recurrence criterion (orbit form)**. -/
theorem isExtensivelyAmenable_piecewiseSubgroup_of_effectiveConductanceInf_eq_zero
    (G X : Type*) [Group G] [MulAction G X]
    (hrec : ∀ (S : Set G), S.Finite → S⁻¹ = S →
      ∀ (x : X) (a : MulAction.orbit (Subgroup.closure S) x),
        ProbabilityTheory.effectiveConductanceInf
          (SimpleGraph.leftSchreier (Subgroup.closure S)
            (Subtype.val ⁻¹' S)).unitConductance a = 0) :
    IsExtensivelyAmenable (piecewiseSubgroup G X) X :=
  isExtensivelyAmenable_piecewiseSubgroup_of_orbit_potentials G X fun S hFin hSymm x E _ hδ ↦
    exists_finset_potential_of_effectiveConductanceInf_eq_zero
      (SimpleGraph.isLocallyFiniteConductance_unitConductance_leftSchreier
        (X := MulAction.orbit (Subgroup.closure S) x) (Subgroup.closure S)
        (hFin.preimage Subtype.val_injective.injOn)) (hrec S hFin hSymm x) E hδ
/-- **Effective-conductance recurrence criterion (global form)**. -/
theorem isExtensivelyAmenable_piecewiseSubgroup_of_global_effectiveConductanceInf_eq_zero
    (G X : Type*) [Group G] [MulAction G X]
    (hrec : ∀ (S : Set G), S.Finite → S⁻¹ = S →
      ∀ x : X, ProbabilityTheory.effectiveConductanceInf
        (SimpleGraph.leftSchreier G (X := X) S).unitConductance x = 0) :
    IsExtensivelyAmenable (piecewiseSubgroup G X) X :=
  isExtensivelyAmenable_piecewiseSubgroup_of_global_potentials G X fun S hFin hSymm E _ hδ ↦
    exists_finset_potential_of_effectiveConductanceInf_eq_zero
      (SimpleGraph.isLocallyFiniteConductance_unitConductance_leftSchreier G hFin)
      (hrec S hFin hSymm) E hδ
end PiecewisePotentials
end MulAction

/-! ### 5. Concrete `[Nontrivial]` Witnesses -/
section Witnesses
namespace SimpleGraph
theorem leftSchreier_multiplicative_int_adj_zero_one :
    (leftSchreier (Multiplicative ℤ) (X := ℤ) {Multiplicative.ofAdd (1 : ℤ)}).Adj 0 1 :=
  (leftSchreier_adj (Multiplicative ℤ)).2 ⟨by decide, Multiplicative.ofAdd 1, rfl,
    Or.inl (by change (1 : ℤ) = (1 : ℤ) + 0; omega)⟩
theorem connected_leftSchreier_multiplicative_int :
    (leftSchreier (Multiplicative ℤ) (X := ℤ) {Multiplicative.ofAdd (1 : ℤ)}).Connected := by
  have hGen : Subgroup.closure ({Multiplicative.ofAdd (1 : ℤ)} : Set (Multiplicative ℤ)) = ⊤ :=
    eq_top_iff.2 fun g _ ↦ (show Multiplicative.ofAdd (1 : ℤ) ^ (Multiplicative.toAdd g) = g from
      Multiplicative.toAdd.injective (by simp)) ▸
      Subgroup.zpow_mem _ (Subgroup.subset_closure (Set.mem_singleton _)) _
  have _ : MulAction.IsPretransitive (Multiplicative ℤ) ℤ :=
    ⟨fun x y ↦ ⟨Multiplicative.ofAdd (y - x), by change y - x + x = y; omega⟩⟩
  exact connected_leftSchreier (Multiplicative ℤ) hGen
theorem not_leftSchreier_empty_adj {G X : Type*} [Group G] [MulAction G X] (x y : X) :
    ¬ (leftSchreier G (∅ : Set G)).Adj x y := by simp
end SimpleGraph
namespace MulAction
theorem isExtensivelyAmenable_piecewiseSubgroup_of_finite (G X : Type*) [Group G] [MulAction G X]
    [Finite X] : IsExtensivelyAmenable (piecewiseSubgroup G X) X := isExtensivelyAmenable_of_finite
/-- Positive infinite `[Nontrivial]` witness: `piecewiseSubgroup (Multiplicative ℤ) ℤ` acts
extensively amenably on `ℤ`. -/
theorem isExtensivelyAmenable_piecewiseSubgroup_multiplicative_int :
    IsExtensivelyAmenable (piecewiseSubgroup (Multiplicative ℤ) ℤ) ℤ := by classical
  refine isExtensivelyAmenable_piecewiseSubgroup_of_global_potentials
    (Multiplicative ℤ) ℤ fun S hFin _ E δ hδ ↦ ?_
  let B : ℕ := hFin.toFinset.sup fun s ↦ (Multiplicative.toAdd s).natAbs
  let R : ℕ := (E.sup Int.natAbs) + 1
  let C : ℝ := (2 * (R + B : ℝ) + 3) * (hFin.toFinset.card : ℝ) * (B : ℝ) ^ 2 + 1
  obtain ⟨L, hL⟩ := exists_nat_gt (C / δ + 1)
  have hLpos : (0 : ℝ) < L := by linarith [show (0 : ℝ) ≤ C / δ by positivity]
  let f : ℤ → ℝ := fun x ↦ max 0 (min 1 (1 - ((x.natAbs : ℝ) - R) / L))
  have hf_zero_far (x : ℤ) (hx : R + L ≤ x.natAbs) : f x = 0 := max_eq_left
    ((min_le_right _ _).trans (by
      have : ((R + L : ℕ) : ℝ) ≤ x.natAbs := by exact_mod_cast hx
      push_cast at this; linarith [(one_le_div hLpos).2 (by linarith : (L : ℝ) ≤ x.natAbs - R)]))
  have hf_one_near (x : ℤ) (hx : x.natAbs ≤ R) : f x = 1 := by
    have : (x.natAbs : ℝ) ≤ R := by exact_mod_cast hx
    have h0 : ((x.natAbs : ℝ) - R) / L ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hLpos.le
    dsimp only [f]; rw [min_eq_left (by linarith), max_eq_right zero_le_one]
  let Γ := SimpleGraph.leftSchreier (Multiplicative ℤ) (X := ℤ) S
  let _ := SimpleGraph.locallyFiniteLeftSchreier (Multiplicative ℤ) (X := ℤ) hFin
  let M : Finset ℤ := Finset.Icc (-(R + L : ℤ)) (R + L : ℤ)
  let W : Finset ℤ := Finset.Icc (-(R + L + B : ℤ)) (R + L + B : ℤ)
  have hf_supp : Function.support f ⊆ (M : Set ℤ) := fun x hx ↦ by
    rw [Finset.mem_coe, Finset.mem_Icc]; by_contra hnot
    exact (Function.mem_support.1 hx) (hf_zero_far x (by omega))
  have hstep (x y : ℤ) (hadj : Γ.Adj x y) : (x - y).natAbs ≤ B := by
    rcases (SimpleGraph.leftSchreier_adj (Multiplicative ℤ)).1 hadj with ⟨_, s, hs, h | h⟩ <;>
      [have h1 : y = Multiplicative.toAdd s + x := h;
       have h1 : x = Multiplicative.toAdd s + y := h] <;>
      exact (show (x - y).natAbs = (Multiplicative.toAdd s).natAbs by omega) ▸
        Finset.le_sup (f := fun z : Multiplicative ℤ ↦ (Multiplicative.toAdd z).natAbs)
          (hFin.mem_toFinset.2 hs)
  have hdiff_le (x y : ℤ) (hadj : Γ.Adj x y) : |f x - f y| ≤ (B : ℝ) / L := by
    have hxy := hstep x y hadj; refine (abs_clamp01_sub_le _ _).trans ?_
    rw [show (1 - ((x.natAbs : ℝ) - R) / L) - (1 - ((y.natAbs : ℝ) - R) / L) =
        ((y.natAbs : ℝ) - x.natAbs) / L by ring, abs_div, abs_of_pos hLpos]
    exact div_le_div_of_nonneg_right (abs_le.2
      ⟨by exact_mod_cast (by omega : -(B : ℤ) ≤ y.natAbs - x.natAbs),
       by exact_mod_cast (by omega : (y.natAbs : ℤ) - x.natAbs ≤ B)⟩) hLpos.le
  have hEn_le : ProbabilityTheory.infNetworkEnergy Γ.unitConductance f ≤
      (1 / 2 : ℝ) * (W.card * (2 * hFin.toFinset.card) * ((B : ℝ) / L) ^ 2) := by
    rw [infNetworkEnergy_eq_half_sum_nb
      (SimpleGraph.isLocallyFiniteConductance_unitConductance_leftSchreier (Multiplicative ℤ) hFin)
      (T := W) hf_supp (fun x hx y hy ↦ by
        have hadj : Γ.Adj x y := Classical.byContradiction fun hn ↦
          hy (SimpleGraph.unitConductance_of_not_adj hn)
        have hxM := Finset.mem_Icc.1 hx; have hxy := hstep x y hadj
        exact Finset.mem_Icc.2 (by omega))
      (Finset.Icc_subset_Icc (by omega) (by omega))]
    have hrow (x : ℤ) : ∑ y ∈ W, (Γ.unitConductance x y : ℝ) * (f x - f y) ^ 2 ≤
        (2 * hFin.toFinset.card : ℝ) * ((B : ℝ) / L) ^ 2 := by
      have hsub : ∑ y ∈ W, (Γ.unitConductance x y : ℝ) * (f x - f y) ^ 2 =
          ∑ y ∈ W ∩ Γ.neighborFinset x, (Γ.unitConductance x y : ℝ) * (f x - f y) ^ 2 :=
        (Finset.sum_subset Finset.inter_subset_left fun y _ hy ↦ by
          have hn : ¬ Γ.Adj x y := fun h ↦
            hy (Finset.mem_inter.2 ⟨‹_›, (SimpleGraph.mem_neighborFinset Γ x y).2 h⟩)
          rw [SimpleGraph.unitConductance_of_not_adj hn, NNReal.coe_zero, zero_mul]).symm
      rw [hsub]; refine ((Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
        fun _ _ _ ↦ mul_nonneg (NNReal.coe_nonneg _) (sq_nonneg _)).trans
        (Finset.sum_le_sum (g := fun _ ↦ ((B : ℝ) / L) ^ 2) fun y hy ↦ ?_)).trans ?_
      · have hadj := (SimpleGraph.mem_neighborFinset Γ x y).1 hy
        rw [SimpleGraph.unitConductance_of_adj hadj, NNReal.coe_one, one_mul, ← sq_abs]
        exact sq_le_sq' (by linarith [abs_nonneg (f x - f y), hdiff_le x y hadj])
          (hdiff_le x y hadj)
      · rw [Finset.sum_const, SimpleGraph.card_neighborFinset_eq_degree, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right
          (by exact_mod_cast SimpleGraph.degree_leftSchreier_le (Multiplicative ℤ) hFin x)
          (sq_nonneg _)
    refine mul_le_mul_of_nonneg_left ((Finset.sum_le_sum fun x _ ↦ hrow x).trans_eq
      (by rw [Finset.sum_const, nsmul_eq_mul]; ring)) (by positivity)
  have hW_card : (W.card : ℝ) ≤ (2 * (R + B : ℝ) + 3) * L := by
    have : (W.card : ℝ) ≤ 2 * ((R : ℝ) + L + B) + 1 := by
      exact_mod_cast (by simp [W]; omega : W.card ≤ 2 * (R + L + B) + 1)
    nlinarith [show (0 : ℝ) ≤ 2 * (R + B : ℝ) + 1 by positivity,
      show (1 : ℝ) ≤ L by linarith [show (0 : ℝ) ≤ C / δ by positivity]]
  have hfinal : (1 / 2 : ℝ) * (W.card * (2 * hFin.toFinset.card) * ((B : ℝ) / L) ^ 2) < δ :=
    (calc (1 / 2 : ℝ) * (W.card * (2 * hFin.toFinset.card) * ((B : ℝ) / L) ^ 2)
        ≤ (1 / 2 : ℝ) * (((2 * (R + B : ℝ) + 3) * L) * (2 * hFin.toFinset.card) *
            ((B : ℝ) / L) ^ 2) := by gcongr
      _ = (C - 1) / L := by dsimp only [C]; field_simp [hLpos.ne']; ring
      _ ≤ C / L := div_le_div_of_nonneg_right (by linarith) hLpos.le).trans_lt
      ((div_lt_iff₀ hLpos).2 (((div_lt_iff₀ hδ).1 (by linarith)).trans_eq (mul_comm _ _)))
  exact ⟨f, M.finite_toSet.subset hf_supp,
    fun x ↦ ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩,
    fun x hx ↦ hf_one_near x ((Finset.le_sup (f := Int.natAbs) hx).trans (Nat.le_succ _)),
    hEn_le.trans_lt hfinal⟩
theorem isExtensivelyAmenable_multiplicative_int : IsExtensivelyAmenable (Multiplicative ℤ) ℤ :=
  isExtensivelyAmenable_piecewiseSubgroup_multiplicative_int.of_hom
    (toPiecewiseSubgroup (Multiplicative ℤ) ℤ) (fun _ _ ↦ rfl)
theorem hasFoelnerSets_multiplicative_int_of_extensive :
    TauCeti.HasFoelnerSets (Multiplicative ℤ) := by
  let Y : Set ℤ := {n : ℤ | 0 ≤ n}
  have hY (g : Multiplicative ℤ) : (Y ∆ (g • Y)).Finite := by
    let k : ℤ := Multiplicative.toAdd g
    refine ((Finset.Icc (-k.natAbs : ℤ) k.natAbs).finite_toSet).subset fun n hn ↦ ?_
    rw [Finset.mem_coe, Finset.mem_Icc]
    have hsmul : n ∈ g • Y ↔ 0 ≤ n - k := by
      rw [mem_smul_set_iff_inv_smul_mem]; change 0 ≤ (-Multiplicative.toAdd g) + n ↔ _; omega
    rcases hn with ⟨hnY, hnGY⟩ | ⟨hnGY, hnY⟩ <;>
      [have : 0 ≤ n := hnY; have : ¬ 0 ≤ n := hnY] <;>
      [have : ¬ 0 ≤ n - k := fun h ↦ hnGY (hsmul.2 h); have : 0 ≤ n - k := hsmul.1 hnGY] <;> omega
  have hstab : stabilizer (Multiplicative ℤ) Y = ⊥ := eq_bot_iff.2 fun g hg ↦ by
    let k : ℤ := Multiplicative.toAdd g
    have hmem (n : ℤ) : 0 ≤ n - k ↔ 0 ≤ n := by
      have h1 : n ∈ g • Y ↔ n ∈ Y := by rw [mem_stabilizer_iff.1 hg]
      rw [mem_smul_set_iff_inv_smul_mem] at h1; change 0 ≤ -k + n ↔ 0 ≤ n at h1; omega
    have h0 := (hmem 0).2 (by omega); have hneg := mt (hmem (-1)).1 (by omega)
    exact Subgroup.mem_bot.2 (Multiplicative.toAdd.injective (by omega : k = 0))
  exact isExtensivelyAmenable_multiplicative_int.hasFoelnerSets_of_stabilizer_set Y hY
    (hstab ▸ MulAction.isAmenable_self_iff_hasFoelnerSets.1 MulAction.isAmenable_of_finite)
theorem not_isExtensivelyAmenable_freeGroup_self {α : Type*} [Nontrivial α] :
    ¬ IsExtensivelyAmenable (FreeGroup α) (FreeGroup α) :=
  fun h ↦ not_isAmenable_freeGroup_self h.isAmenable
theorem not_isExtensivelyAmenable_piecewiseSubgroup_freeGroup_self {α : Type*} [Nontrivial α] :
    ¬ IsExtensivelyAmenable (piecewiseSubgroup (FreeGroup α) (FreeGroup α)) (FreeGroup α) :=
  fun h ↦ not_isExtensivelyAmenable_freeGroup_self
    (h.of_hom (toPiecewiseSubgroup (FreeGroup α) (FreeGroup α)) fun _ _ ↦ rfl)
theorem exists_nontrivial_isExtensivelyAmenable :
    ∃ (G X : Type) (_ : Group G) (_ : Nontrivial G) (_ : Nontrivial X) (_ : Infinite X)
      (act : MulAction G X), @IsExtensivelyAmenable G X _ act :=
  ⟨Multiplicative ℤ, ℤ, inferInstance, ⟨Multiplicative.ofAdd 1, 1, by decide⟩,
    inferInstance, inferInstance, inferInstance, isExtensivelyAmenable_multiplicative_int⟩
theorem exists_nontrivial_not_isExtensivelyAmenable :
    ∃ (G X : Type) (_ : Group G) (_ : Nontrivial G) (_ : Nontrivial X) (act : MulAction G X),
      ¬ @IsExtensivelyAmenable G X _ act :=
  ⟨FreeGroup (Fin 2), FreeGroup (Fin 2), inferInstance,
    ⟨FreeGroup.of 0, 1, FreeGroup.of_ne_one 0⟩, ⟨FreeGroup.of 0, 1, FreeGroup.of_ne_one 0⟩,
    inferInstance, not_isExtensivelyAmenable_freeGroup_self⟩
end MulAction
end Witnesses
end
