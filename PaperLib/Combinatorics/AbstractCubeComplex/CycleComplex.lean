module

public import PaperLib.AlgebraicTopology.Cohomology.Reduced
public import PaperLib.Combinatorics.AbstractCubeComplex.Links
public import Mathlib.Data.ZMod.Basic
public import TauCeti.Geometry.Euclidean.Circle

import TauCeti.AlgebraicTopology.Cohomology.Sphere.Basic
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Coordinates
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Finite
import TauCeti.AlgebraicTopology.Singular.Sphere
import TauCeti.AlgebraicTopology.UniversalCover.Circle.NotSimplyConnected

/-!
# Cycle Cube Complexes and Circle Topology

This module defines the $1$-dimensional cycle cube complexes `cycleCubeComplex k` on `ZMod k`
and establishes their local `5`-largeness, separation properties (`NoIsolatedCorners`,
`NoDisconnectingCubes`), homeomorphism of their geometric realization to `AddCircle (k : ℝ)` and
`TopCat.sphere.{0} 1`, and singular cohomology (`H¹ ≠ 0`, `Hⁱ = 0` for `i ≥ 2`).

## Main declarations

- `AbstractCubeComplex.cycleCubeComplex`: the $1$-dimensional cycle cube complex $C_k$ on `ZMod k`.
- `AbstractCubeComplex.cycleCubeComplex.isLocallyFiveLarge`: $C_k$ is locally `5`-large for all `k`.
- `AbstractCubeComplex.cycleCubeComplex.noIsolatedCorners`: $C_k$ has no isolated corners (`k ≥ 3`).
- `AbstractCubeComplex.cycleCubeComplex.noDisconnectingCubes`: $C_k$ has no disconnecting cubes
  (`k ≥ 3`).
- `AbstractCubeComplex.cycleCubeComplex_realization_homeo_addCircle`,
  `AbstractCubeComplex.cycleCubeComplex_realization_homeo_sphere_one`: $|C_k| \simeq_t S^1$.
- `AbstractCubeComplex.cycleCubeComplex.nontrivial_singularCohomology_one_rat`,
  `AbstractCubeComplex.cycleCubeComplex.subsingleton_singularCohomology_of_ge_two_int`:
  cohomology of $|C_k|$.

## References

* Jean-Francois Lafont, Barry Minemyer, Gangotryi Sorcar, Matthew Stover, Joseph Wells, *High
  dimensional hyperbolic Coxeter groups that virtually fiber*, arXiv:2502.12906 (2025) (source
  licensed under CC BY 4.0).
-/

public section

noncomputable section

open Finset Set AbstractSimplicialComplex TauCeti.AbstractSimplicialComplex

namespace AbstractCubeComplex

section CycleCubeComplex

private lemma zmod_one_ne_zero {k : ℕ} (hk : 2 ≤ k) : (1 : ZMod k) ≠ 0 := fun h ↦ by
  have hv := congrArg ZMod.val h
  rw [ZMod.val_one'' (by omega : k ≠ 1), ZMod.val_zero] at hv; omega

private lemma zmod_two_ne_zero {k : ℕ} (hk : 3 ≤ k) : (2 : ZMod k) ≠ 0 := fun h ↦ by
  have hv := congrArg ZMod.val h
  have hv2 : (2 : ZMod k).val = 2 := by
    simpa using (ZMod.val_natCast_of_lt (by omega : 2 < k) : ((2 : ℕ) : ZMod k).val = 2)
  rw [hv2, ZMod.val_zero] at hv; omega

/-- The $1$-dimensional cycle cube complex $C_k$ on `ZMod k`, with $0$-cubes `{i}` and $1$-cubes
`{i, i + 1}`. -/
@[expose] def cycleCubeComplex (k : ℕ) : AbstractCubeComplex (ZMod k) where
  cubes := { σ : Finset (ZMod k) | (∃ i, σ = {i}) ∨ (∃ i, σ = {i, i + 1}) }
  nonempty_of_mem _ h := by rcases h with ⟨i, rfl⟩ | ⟨i, rfl⟩ <;> simp
  singleton_mem i := .inl ⟨i, rfl⟩
  inter_mem := by
    intro inst σ τ hσ hτ hne
    cases Subsingleton.elim inst (ZMod.decidableEq k)
    by_cases heq : σ = τ
    · simpa [heq] using hσ
    · have hs2 : σ.card ≤ 2 := by
        rcases hσ with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> [simp; exact Finset.card_le_two]
      have ht2 : τ.card ≤ 2 := by
        rcases hτ with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> [simp; exact Finset.card_le_two]
      have hcard : (σ ∩ τ).card ≤ 1 := by
        by_contra hgt
        have h1 : σ.card ≤ (σ ∩ τ).card := by omega
        have h2 : τ.card ≤ (σ ∩ τ).card := by omega
        exact heq ((Finset.eq_of_subset_of_card_le Finset.inter_subset_left h1).symm.trans
          (Finset.eq_of_subset_of_card_le Finset.inter_subset_right h2))
      have hpos : 0 < (σ ∩ τ).card := Finset.card_pos.mpr hne
      obtain ⟨x, hx⟩ := Finset.card_eq_one.mp (by omega : (σ ∩ τ).card = 1)
      exact .inl ⟨x, hx⟩
  hypercube_faces := by
    intro σ hσ
    by_cases h1 : ∃ i, σ = {i}
    · obtain ⟨i, rfl⟩ := h1
      let e0 : ({i} : Finset (ZMod k)) ≃ (Fin 0 → Bool) :=
        { toFun := fun _ ↦ Fin.elim0
          invFun := fun _ ↦ ⟨i, by simp⟩
          left_inv := fun ⟨x, hx⟩ ↦ Subtype.ext ((by simpa using hx : x = i).symm)
          right_inv := fun g ↦ funext fun j ↦ j.elim0 }
      refine ⟨0, e0, fun τ hτ ↦ ⟨fun hmem ↦ ⟨Fin.elim0, ?_⟩, ?_⟩⟩
      · obtain ⟨x, hx⟩ : τ.Nonempty := by rcases hmem with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp
        have hτeq : τ = {i} := Finset.eq_singleton_iff_unique_mem.mpr
          ⟨(by simpa using hτ hx : x = i) ▸ hx, fun y hy ↦ by simpa using hτ hy⟩
        subst hτeq; ext y; simp
      · rintro ⟨f, hf⟩
        have hi : i ∈ (τ : Set (ZMod k)) := by
          rw [hf]; exact ⟨Finset.mem_singleton_self i, fun j _ _ ↦ j.elim0⟩
        exact .inl ⟨i, Finset.eq_singleton_iff_unique_mem.mpr ⟨hi, fun y hy ↦ by simpa using hτ hy⟩⟩
    · rcases hσ with h | ⟨i, rfl⟩
      · exact absurd h h1
      · have hne : i ≠ i + 1 := fun heq ↦ h1 ⟨i, by simp [heq.symm]⟩
        let e1 : ({i, i + 1} : Finset (ZMod k)) ≃ (Fin 1 → Bool) :=
          { toFun := fun x _ ↦ decide (x.val = i + 1)
            invFun := fun g ↦ if g 0 then ⟨i + 1, by simp⟩ else ⟨i, by simp⟩
            left_inv := fun ⟨x, hx⟩ ↦ by
              simp only [Finset.mem_insert, Finset.mem_singleton] at hx
              rcases hx with rfl | rfl <;> simp [hne]
            right_inv := fun g ↦ funext fun j ↦ by
              obtain rfl := Fin.eq_zero j
              cases hg : g 0
              · simp only [Fin.isValue, hg, Bool.false_eq_true, ↓reduceIte,
                  decide_eq_false_iff_not]
                exact hne
              · simp only [Fin.isValue, hg, ↓reduceIte, decide_eq_true_eq] }
        refine ⟨1, e1, fun τ hτ ↦ ⟨fun hτmem ↦ ?_, ?_⟩⟩
        · have hτne : τ.Nonempty := by rcases hτmem with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp
          by_cases hc : τ.card = 2
          · have hτeq : τ = {i, i + 1} :=
              Finset.eq_of_subset_of_card_le hτ (by rw [Finset.card_pair hne]; omega)
            refine ⟨fun _ ↦ none, ?_⟩; subst hτeq; ext x; simp
          · have hτc : τ.card = 1 := by
              have := (Finset.card_le_card hτ).trans Finset.card_le_two
              have := Finset.card_pos.mpr hτne; omega
            obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp hτc
            rcases (by simpa using hτ (Finset.mem_singleton_self x) : x = i ∨ x = i + 1) with
              rfl | rfl
            · refine ⟨fun _ ↦ some false, Set.ext fun y ↦ ?_⟩
              simp only [Finset.coe_singleton, Set.mem_singleton_iff, Set.mem_ofPred_eq,
                Fin.forall_fin_one, Option.mem_def, Option.some.injEq, forall_eq',
                e1, Equiv.coe_fn_mk, decide_eq_false_iff_not]
              exact ⟨fun h ↦ by subst h; exact ⟨by simp, hne⟩,
                fun ⟨hy, hfy⟩ ↦ by simpa [hfy] using hy⟩
            · refine ⟨fun _ ↦ some true, Set.ext fun y ↦ ?_⟩
              simp only [Finset.coe_singleton, Set.mem_singleton_iff, Set.mem_ofPred_eq,
                Fin.forall_fin_one, Option.mem_def, Option.some.injEq, forall_eq',
                e1, Equiv.coe_fn_mk, decide_eq_true_eq]
              exact ⟨fun h ↦ by subst h; exact ⟨by simp, rfl⟩, fun ⟨_, hfy⟩ ↦ hfy⟩
        · rintro ⟨f, hf⟩
          rcases hfn : f 0 with _ | b
          · exact .inr ⟨i, Finset.coe_injective (by rw [hf]; ext x; simp [hfn])⟩
          · cases b
            · refine .inl ⟨i, Finset.coe_injective (hf.trans (Set.ext fun x ↦ ?_))⟩
              simp only [Fin.forall_fin_one, hfn, Option.mem_def, Option.some.injEq, forall_eq',
                Set.mem_ofPred_eq, Finset.coe_singleton, Set.mem_singleton_iff,
                e1, Equiv.coe_fn_mk, decide_eq_false_iff_not]
              exact ⟨fun ⟨hx, hfx⟩ ↦ by simpa [hfx] using hx,
                fun h ↦ by subst h; exact ⟨by simp, hne⟩⟩
            · refine .inl ⟨i + 1, Finset.coe_injective (hf.trans (Set.ext fun x ↦ ?_))⟩
              simp only [Fin.forall_fin_one, hfn, Option.mem_def, Option.some.injEq, forall_eq',
                Set.mem_ofPred_eq, Finset.coe_singleton, Set.mem_singleton_iff,
                e1, Equiv.coe_fn_mk, decide_eq_true_eq]
              exact ⟨fun ⟨_, hfx⟩ ↦ hfx, fun h ↦ by subst h; exact ⟨by simp, rfl⟩⟩

@[simp, grind =] lemma mem_cycleCubeComplex_iff {k : ℕ} {σ : Finset (ZMod k)} :
    σ ∈ cycleCubeComplex k ↔ (∃ i, σ = {i}) ∨ (∃ i, σ = {i, i + 1}) := Iff.rfl

lemma cycleCubeComplex_oneSkeleton_adj {k : ℕ} {u v : ZMod k} :
    (cycleCubeComplex k).oneSkeleton.Adj u v ↔ u ≠ v ∧ (v = u + 1 ∨ u = v + 1) := by
  rw [oneSkeleton_adj, mem_cycleCubeComplex_iff]
  refine and_congr_right fun hne ↦ ⟨?_, fun h ↦ .inr ?_⟩
  · rintro (⟨i, h⟩ | ⟨i, h⟩)
    · have hu : u ∈ ({u, v} : Finset (ZMod k)) := by simp
      have hv : v ∈ ({u, v} : Finset (ZMod k)) := by simp
      rw [h] at hu hv; simp_all
    · have hu : u ∈ ({i, i + 1} : Finset (ZMod k)) := h ▸ by simp
      have hv : v ∈ ({i, i + 1} : Finset (ZMod k)) := h ▸ by simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> tauto
  · rcases h with rfl | rfl
    · exact ⟨u, rfl⟩
    · exact ⟨v, (Finset.pair_comm v (v + 1)).symm⟩

/-- Every cycle cube complex `cycleCubeComplex k` is locally 5-large (every vertex link is
$0$-dimensional, hence flag-no-square). -/
theorem cycleCubeComplex.isLocallyFiveLarge (k : ℕ) :
    (cycleCubeComplex k).IsLocallyFiveLarge := by
  classical
  rw [isLocallyFiveLarge_iff]
  intro v
  have hno_edge : ∀ a b : { w : ZMod k // (cycleCubeComplex k).oneSkeleton.Adj v w },
      ¬ ((cycleCubeComplex k).vertexLink v).oneSkeleton.Adj a b := fun a b hadj ↦ by
    have hpair : ({a, b} : Finset _) ∈ (cycleCubeComplex k).vertexLink v :=
      (PreAbstractSimplicialComplex.oneSkeleton_adj.mp hadj).2
    rw [mem_vertexLink_iff] at hpair
    obtain ⟨_, σ, hσ, hsub⟩ := hpair
    have hle2 : σ.card ≤ 2 := by
      rcases hσ with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> [simp; exact Finset.card_le_two]
    have hnv : v ∉ ({a, b} : Finset _).image Subtype.val := fun hv ↦ by
      obtain ⟨w, _, hw⟩ := Finset.mem_image.mp hv; exact w.property.ne hw.symm
    have hc : (insert v (({a, b} : Finset _).image Subtype.val)).card = 3 := by
      rw [Finset.card_insert_of_notMem hnv, Finset.card_image_of_injective _ Subtype.val_injective,
        Finset.card_pair hadj.ne]
    have := hc ▸ (Finset.card_le_card hsub).trans hle2
    omega
  refine ⟨?_, ?_⟩
  · rw [← AbstractSimplicialComplex.flagClosure_eq_self_iff]
    refine le_antisymm (fun τ hτ ↦ ?_) (AbstractSimplicialComplex.le_flagClosure _)
    obtain ⟨hne, hcl⟩ := AbstractSimplicialComplex.mem_flagClosure_iff.mp hτ
    obtain ⟨a, ha⟩ := hne
    have hsing : τ = {a} := Finset.eq_singleton_iff_unique_mem.mpr ⟨ha, fun b hb ↦ by
      by_contra hne_ab
      exact hno_edge a b (hcl ha hb (Ne.symm hne_ab))⟩
    rw [hsing]; exact ((cycleCubeComplex k).vertexLink v).singleton_mem a
  · intro a b c d _ _ _ _ _ _ hadj _ _ _; exact (hno_edge a b hadj).elim

/-- For `k ≥ 3`, `cycleCubeComplex k` has no isolated corners. -/
theorem cycleCubeComplex.noIsolatedCorners {k : ℕ} (hk : 3 ≤ k) :
    (cycleCubeComplex k).NoIsolatedCorners := by
  have h1 := zmod_one_ne_zero (by omega : 2 ≤ k)
  have h2 := zmod_two_ne_zero hk
  rw [noIsolatedCorners_iff]
  intro σ hσ v hv
  rcases hσ with ⟨i, rfl⟩ | ⟨i, rfl⟩
  · obtain rfl : v = i := by simpa using hv
    refine ⟨v + 1, cycleCubeComplex_oneSkeleton_adj.mpr ⟨?_, .inl rfl⟩, ?_⟩
    · exact fun heq ↦ h1 (by linear_combination -heq)
    · simp only [Finset.mem_singleton]; exact fun heq ↦ h1 (by linear_combination heq)
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl
    · refine ⟨v - 1, cycleCubeComplex_oneSkeleton_adj.mpr ⟨?_, .inr (by ring)⟩, ?_⟩
      · exact fun heq ↦ h1 (by linear_combination heq)
      · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨fun heq ↦ h1 (by linear_combination -heq), fun heq ↦ h2 (by linear_combination -heq)⟩
    · refine ⟨i + 2, cycleCubeComplex_oneSkeleton_adj.mpr ⟨?_, .inl (by ring)⟩, ?_⟩
      · exact fun heq ↦ h1 (by linear_combination -heq)
      · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨fun heq ↦ h2 (by linear_combination heq), fun heq ↦ h1 (by linear_combination heq)⟩

/-- For `k ≥ 3` (hence in particular `k ≥ 4`), `cycleCubeComplex k` has no disconnecting cubes. -/
theorem cycleCubeComplex.noDisconnectingCubes {k : ℕ} (hk : 3 ≤ k) :
    (cycleCubeComplex k).NoDisconnectingCubes := by
  have : NeZero k := ⟨by omega⟩
  have h1ne := zmod_one_ne_zero (by omega : 2 ≤ k)
  rw [noDisconnectingCubes_iff]
  intro σ hσ
  have hadj_step : ∀ x : ZMod k, (cycleCubeComplex k).oneSkeleton.Adj x (x + 1) := fun x ↦
    cycleCubeComplex_oneSkeleton_adj.mpr ⟨fun h ↦ h1ne (by linear_combination -h), .inl rfl⟩
  have hsub_conn : ∀ (a : ZMod k) (m : ℕ)
      (hm_ne : ∀ j : ℕ, j < m → a + (j : ZMod k) ∉ σ) (hm_pos : 0 < m),
      (∀ u : ZMod k, u ∉ σ → ∃ j : ℕ, j < m ∧ u = a + (j : ZMod k)) →
      ((cycleCubeComplex k).oneSkeleton.induce { v : ZMod k | v ∉ σ }).Connected := by
    intro a m hm_ne hm_pos hall
    have ha0 : a ∈ { v : ZMod k | v ∉ σ } := by simpa using hm_ne 0 hm_pos
    have : Nonempty { v : ZMod k | v ∉ σ } := ⟨⟨a, ha0⟩⟩
    refine ⟨fun ⟨u, hu⟩ ⟨v, hv⟩ ↦ ?_⟩
    have hreach_base : ∀ (j : ℕ) (hj : j < m),
        ((cycleCubeComplex k).oneSkeleton.induce { v : ZMod k | v ∉ σ }).Reachable
          ⟨a, ha0⟩ ⟨a + (j : ZMod k), hm_ne j hj⟩ := by
      intro j; induction j with
      | zero => intro _; simp
      | succ j ih =>
        intro hj
        refine (ih (Nat.lt_of_succ_lt hj)).trans (SimpleGraph.Adj.reachable ?_)
        change (cycleCubeComplex k).oneSkeleton.Adj (a + (j : ZMod k)) (a + ((j + 1 : ℕ) : ZMod k))
        push_cast; rw [← add_assoc]; exact hadj_step _
    obtain ⟨ju, hju, rfl⟩ := hall u hu
    obtain ⟨jv, hjv, rfl⟩ := hall v hv
    exact (hreach_base ju hju).symm.trans (hreach_base jv hjv)
  have hsub_nat : ∀ (m : ℕ), 0 < m → m ≤ k →
      ((k - m : ℕ) : ZMod k) = -(m : ZMod k) := fun m _ hmk ↦ by
    have h : ((k - m : ℕ) : ZMod k) + (m : ZMod k) = 0 := by
      rw [← Nat.cast_add, Nat.sub_add_cancel hmk, ZMod.natCast_self]
    linear_combination h
  rcases hσ with ⟨i, rfl⟩ | ⟨i, rfl⟩
  · refine hsub_conn (i + 1) (k - 1) (fun j hj ↦ ?_) (by omega) fun u hu ↦ ?_
    · simp only [Finset.mem_singleton]; intro h
      have hz : ((j + 1 : ℕ) : ZMod k) = 0 := by push_cast; linear_combination h
      rw [ZMod.natCast_eq_zero_iff] at hz
      have := Nat.le_of_dvd (Nat.succ_pos j) hz; omega
    · refine ⟨(u - (i + 1)).val, ?_, by rw [ZMod.natCast_zmod_val]; ring⟩
      have hlt := ZMod.val_lt (u - (i + 1))
      by_contra! hge
      have hval : (u - (i + 1)).val = k - 1 := by omega
      have heq : u - (i + 1) = ((k - 1 : ℕ) : ZMod k) := hval ▸ (ZMod.natCast_zmod_val _).symm
      rw [hsub_nat 1 (by omega) (by omega), Nat.cast_one] at heq
      exact hu (Finset.mem_singleton.mpr (by linear_combination heq))
  · refine hsub_conn (i + 2) (k - 2) (fun j hj ↦ ?_) (by omega) fun u hu ↦ ?_
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
      · have hz : ((j + 2 : ℕ) : ZMod k) = 0 := by push_cast; linear_combination h
        rw [ZMod.natCast_eq_zero_iff] at hz
        have := Nat.le_of_dvd (Nat.succ_pos _) hz; omega
      · have hz : ((j + 1 : ℕ) : ZMod k) = 0 := by push_cast; linear_combination h
        rw [ZMod.natCast_eq_zero_iff] at hz
        have := Nat.le_of_dvd (Nat.succ_pos j) hz; omega
    · refine ⟨(u - (i + 2)).val, ?_, by rw [ZMod.natCast_zmod_val]; ring⟩
      have hlt := ZMod.val_lt (u - (i + 2))
      by_contra! hge
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hu
      rcases (by omega : (u - (i + 2)).val = k - 2 ∨ (u - (i + 2)).val = k - 1) with hv | hv
      · have heq : u - (i + 2) = ((k - 2 : ℕ) : ZMod k) := hv ▸ (ZMod.natCast_zmod_val _).symm
        rw [hsub_nat 2 (by omega) (by omega)] at heq
        push_cast at heq; exact hu.1 (by linear_combination heq)
      · have heq : u - (i + 2) = ((k - 1 : ℕ) : ZMod k) := hv ▸ (ZMod.natCast_zmod_val _).symm
        rw [hsub_nat 1 (by omega) (by omega), Nat.cast_one] at heq
        exact hu.2 (by linear_combination heq)

section CycleTopology

private def cycleVNode {k : ℕ} (i : ZMod k) :
    { s : Finset (ZMod k) // s ∈ cycleCubeComplex k } :=
  ⟨{i}, .inl ⟨i, rfl⟩⟩

private def cycleENode {k : ℕ} (i : ZMod k) :
    { s : Finset (ZMod k) // s ∈ cycleCubeComplex k } :=
  ⟨{i, i + 1}, .inr ⟨i, rfl⟩⟩

private lemma cycleVNode_ne_cycleENode {k : ℕ} (hk : 3 ≤ k) (i j : ZMod k) :
    cycleVNode i ≠ cycleENode j := fun h ↦ by
  have hc := congrArg (fun s : { s : Finset (ZMod k) // s ∈ cycleCubeComplex k } ↦ s.val.card) h
  have hne : j ≠ j + 1 := fun h1 ↦ zmod_one_ne_zero (by omega : 2 ≤ k) (by linear_combination -h1)
  simp [cycleVNode, cycleENode, Finset.card_pair hne] at hc

private lemma cycleVNode_inj {k : ℕ} {i j : ZMod k} (h : cycleVNode i = cycleVNode j) : i = j := by
  have := congrArg Subtype.val h; simpa [cycleVNode] using this

private lemma cycleENode_inj {k : ℕ} (hk : 3 ≤ k) {i j : ZMod k}
    (h : cycleENode i = cycleENode j) : i = j := by
  have h1 : (cycleENode i).val = (cycleENode j).val := congrArg Subtype.val h
  have hi : i ∈ (cycleENode j).val := h1 ▸ by simp [cycleENode]
  have hj : j ∈ (cycleENode i).val := h1.symm ▸ by simp [cycleENode]
  simp only [cycleENode, Finset.mem_insert, Finset.mem_singleton] at hi hj
  rcases hi with rfl | rfl
  · rfl
  · rcases hj with h2 | h2
    · exact h2.symm
    · exfalso; exact zmod_two_ne_zero hk (by linear_combination -h2)

private lemma cycle_lt_pair {k : ℕ}
    {a b : { s : Finset (ZMod k) // s ∈ cycleCubeComplex k }} (hle : a ≤ b) (hne : a ≠ b) :
    ∃ i j : ZMod k, a = cycleVNode i ∧ b = cycleENode j ∧ (i = j ∨ i = j + 1) := by
  have hlt : a.val ⊂ b.val := ⟨hle, fun h ↦ hne (Subtype.ext (Finset.Subset.antisymm hle h))⟩
  have hb_le2 : b.val.card ≤ 2 := by
    rcases b.property with ⟨_, hb1⟩ | ⟨_, hb1⟩
    · rw [hb1, Finset.card_singleton]; decide
    · rw [hb1]; exact Finset.card_le_two
  have ha1 : a.val.card = 1 := by
    have hpos : 0 < a.val.card :=
        Finset.card_pos.mpr ((cycleCubeComplex k).nonempty_of_mem a.property)
    have hltc := Finset.card_lt_card hlt
    omega
  obtain ⟨i, hi⟩ := Finset.card_eq_one.mp ha1
  have hb2 : b.val.card = 2 := by
    have hltc := Finset.card_lt_card hlt
    omega
  rcases b.property with ⟨_, hj⟩ | ⟨j, hj⟩
  · exfalso; rw [hj, Finset.card_singleton] at hb2; omega
  · have him : i ∈ b.val := hle (hi ▸ Finset.mem_singleton_self i)
    rw [hj] at him
    simp only [Finset.mem_insert, Finset.mem_singleton] at him
    exact ⟨i, j, Subtype.ext hi, Subtype.ext hj, him⟩

private lemma cycle_simplex_subset {k : ℕ} (hk : 3 ≤ k)
    {S : Finset { s : Finset (ZMod k) // s ∈ cycleCubeComplex k }}
    (hS : S ∈ (cycleCubeComplex k).barycentricSubdivision) :
    ∃ i : ZMod k, S ⊆ {cycleVNode i, cycleENode i} ∨ S ⊆ {cycleVNode (i + 1), cycleENode i} := by
  classical
  obtain ⟨hSne, hchain⟩ := mem_barycentricSubdivision_iff.mp hS
  obtain ⟨a, ha, ha_min⟩ := Finset.exists_min_image S (fun s ↦ s.val.card) hSne
  by_cases hlen : ∃ b ∈ S, b ≠ a
  · obtain ⟨b, hb, hne⟩ := hlen
    have hab : a ≤ b := (hchain.total ha hb).elim id fun h ↦
      (Subtype.ext (Finset.eq_of_subset_of_card_le h (ha_min b hb))).symm.le
    obtain ⟨i, j, rfl, rfl, hij⟩ := cycle_lt_pair hab hne.symm
    have hsub : S ⊆ {cycleVNode i, cycleENode j} := fun c hc ↦ by
      by_cases hca : c = cycleVNode i
      · simp [hca]
      · have hac : cycleVNode i ≤ c := (hchain.total ha hc).elim id fun h ↦
          (Subtype.ext (Finset.eq_of_subset_of_card_le h (ha_min c hc))).symm.le
        obtain ⟨_, m, _, rfl, _⟩ := cycle_lt_pair hac (Ne.symm hca)
        rcases hchain.total hb hc with hbc | hcb
        · have hsub_jm : ({j, j + 1} : Finset (ZMod k)) ⊆ {m, m + 1} := hbc
          have hjm : j = m := by
            by_contra hne_jm
            have hj1' := hsub_jm (Finset.mem_insert_self j {j + 1})
            simp only [Finset.mem_insert, Finset.mem_singleton] at hj1'
            have hj1 : j = m + 1 := hj1'.resolve_left hne_jm
            have hj2 := hsub_jm (Finset.mem_insert_of_mem (Finset.mem_singleton_self (j + 1)))
            simp only [Finset.mem_insert, Finset.mem_singleton] at hj2
            rcases hj2 with h | h
            · exact zmod_two_ne_zero hk (by linear_combination h - hj1)
            · exact absurd (by linear_combination h : j = m) hne_jm
          simp [hjm]
        · have hsub_mj : ({m, m + 1} : Finset (ZMod k)) ⊆ {j, j + 1} := hcb
          have hmj : m = j := by
            by_contra hne_mj
            have hm1' := hsub_mj (Finset.mem_insert_self m {m + 1})
            simp only [Finset.mem_insert, Finset.mem_singleton] at hm1'
            have hm1 : m = j + 1 := hm1'.resolve_left hne_mj
            have hm2 := hsub_mj (Finset.mem_insert_of_mem (Finset.mem_singleton_self (m + 1)))
            simp only [Finset.mem_insert, Finset.mem_singleton] at hm2
            rcases hm2 with h | h
            · exact zmod_two_ne_zero hk (by linear_combination h - hm1)
            · exact absurd (by linear_combination h : m = j) hne_mj
          simp [hmj]
    rcases hij with rfl | rfl
    · exact ⟨i, .inl hsub⟩
    · exact ⟨j, .inr hsub⟩
  · push Not at hlen
    rcases a.property with ⟨i, hi⟩ | ⟨i, hi⟩
    · have ha' : a = cycleVNode i := Subtype.ext hi
      exact ⟨i, .inl fun c hc ↦ by simp [hlen c hc, ha']⟩
    · have ha' : a = cycleENode i := Subtype.ext hi
      exact ⟨i, .inl fun c hc ↦ by simp [hlen c hc, ha']⟩

private lemma zmod_coe_succ {k : ℕ} (hk : 3 ≤ k) (i : ZMod k) :
    (((i + 1 : ZMod k).val : ℝ) : AddCircle (k : ℝ)) =
      (((i.val : ℝ) + 1 : ℝ) : AddCircle (k : ℝ)) := by
  have : NeZero k := ⟨by omega⟩
  rw [ZMod.val_add, ZMod.val_one'' (by omega : k ≠ 1)]
  by_cases hlt : i.val + 1 < k
  · rw [Nat.mod_eq_of_lt hlt, Nat.cast_add, Nat.cast_one]
  · have heq : i.val + 1 = k := by have := ZMod.val_lt i; omega
    rw [heq, Nat.mod_self, Nat.cast_zero, AddCircle.coe_zero]
    have hk_eq : (i.val : ℝ) + 1 = (k : ℝ) := by exact_mod_cast heq
    rw [hk_eq, AddCircle.coe_period (k : ℝ)]

private noncomputable def cycleToAddCircleFun (k : ℕ)
    (x : (cycleCubeComplex k).barycentricSubdivision.Realization) : AddCircle (k : ℝ) := by
  classical
  exact QuotientAddGroup.mk <|
    if h : ∃ i : ZMod k, 0 < x.val (cycleVNode i) then
      (h.choose.val : ℝ) + (1 / 2 : ℝ) * x.val (cycleENode h.choose) -
        (1 / 2 : ℝ) * x.val (cycleENode (h.choose - 1))
    else if h' : ∃ i : ZMod k, x.val (cycleENode i) = 1 then
      (h'.choose.val : ℝ) + (1 / 2 : ℝ)
    else 0

private lemma cycleToAddCircleFun_eq_left {k : ℕ} (hk : 3 ≤ k)
    (x : (cycleCubeComplex k).barycentricSubdivision.Realization) (i : ZMod k)
    (hsub : x.val.support ⊆ {cycleVNode i, cycleENode i}) :
    cycleToAddCircleFun k x =
      QuotientAddGroup.mk ((i.val : ℝ) + (1 / 2 : ℝ) * x.val (cycleENode i)) := by
  classical
  obtain ⟨hnn, hsum, _⟩ := TauCeti.mem_standardGeometricComplex_space_iff.mp x.property
  have hzero : ∀ z, z ∉ ({cycleVNode i, cycleENode i} : Finset _) → x.val z = 0 := fun z hz ↦
    Finsupp.notMem_support_iff.mp fun h ↦ hz (hsub h)
  have hxsum : x.val (cycleVNode i) + x.val (cycleENode i) = 1 := by
    rw [← hsum, Finsupp.sum_of_support_subset _ hsub _ (fun _ _ ↦ rfl),
      Finset.sum_pair (cycleVNode_ne_cycleENode hk i i)]
  have he1_zero : x.val (cycleENode (i - 1)) = 0 := hzero _ (by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    refine ⟨(cycleVNode_ne_cycleENode hk i (i - 1)).symm, fun h ↦
      zmod_one_ne_zero (by omega : 2 ≤ k) ?_⟩
    have := cycleENode_inj hk h; linear_combination -this)
  dsimp only [cycleToAddCircleFun]
  by_cases hvpos : 0 < x.val (cycleVNode i)
  · have hex : ∃ j : ZMod k, 0 < x.val (cycleVNode j) := ⟨i, hvpos⟩
    have hch : hex.choose = i := by
      by_contra hne
      have h0 : x.val (cycleVNode hex.choose) = 0 := hzero _ (by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨fun h ↦ hne (cycleVNode_inj h), cycleVNode_ne_cycleENode hk _ _⟩)
      linarith [hex.choose_spec]
    split_ifs
    rw [hch, he1_zero]; simp
  · have hv0 : x.val (cycleVNode i) = 0 := le_antisymm (not_lt.mp hvpos) (hnn _)
    have he1 : x.val (cycleENode i) = 1 := by linarith
    have hnex : ¬ ∃ j : ZMod k, 0 < x.val (cycleVNode j) := by
      rintro ⟨j, hj⟩
      by_cases hji : j = i
      · subst hji; linarith
      · have h0 : x.val (cycleVNode j) = 0 := hzero _ (by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨fun h ↦ hji (cycleVNode_inj h), cycleVNode_ne_cycleENode hk _ _⟩)
        linarith
    have hex' : ∃ j : ZMod k, x.val (cycleENode j) = 1 := ⟨i, he1⟩
    have hch' : hex'.choose = i := by
      by_contra hne
      have h0 : x.val (cycleENode hex'.choose) = 0 := hzero _ (by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨(cycleVNode_ne_cycleENode hk _ _).symm, fun h ↦ hne (cycleENode_inj hk h)⟩)
      linarith [hex'.choose_spec]
    split_ifs
    rw [hch', he1, mul_one]

private lemma cycleToAddCircleFun_eq_right {k : ℕ} (hk : 3 ≤ k)
    (x : (cycleCubeComplex k).barycentricSubdivision.Realization) (i : ZMod k)
    (hsub : x.val.support ⊆ {cycleVNode (i + 1), cycleENode i}) :
    cycleToAddCircleFun k x =
      QuotientAddGroup.mk ((i.val : ℝ) + 1 - (1 / 2 : ℝ) * x.val (cycleENode i)) := by
  classical
  obtain ⟨hnn, hsum, _⟩ := TauCeti.mem_standardGeometricComplex_space_iff.mp x.property
  have hzero : ∀ z, z ∉ ({cycleVNode (i + 1), cycleENode i} : Finset _) → x.val z = 0 := fun z hz ↦
    Finsupp.notMem_support_iff.mp fun h ↦ hz (hsub h)
  have hxsum : x.val (cycleVNode (i + 1)) + x.val (cycleENode i) = 1 := by
    rw [← hsum, Finsupp.sum_of_support_subset _ hsub _ (fun _ _ ↦ rfl),
      Finset.sum_pair (cycleVNode_ne_cycleENode hk (i + 1) i)]
  have he1_zero : x.val (cycleENode (i + 1)) = 0 := hzero _ (by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    refine ⟨(cycleVNode_ne_cycleENode hk _ _).symm, fun h ↦
      zmod_one_ne_zero (by omega : 2 ≤ k) ?_⟩
    have := cycleENode_inj hk h; linear_combination this)
  dsimp only [cycleToAddCircleFun]
  by_cases hvpos : 0 < x.val (cycleVNode (i + 1))
  · have hex : ∃ j : ZMod k, 0 < x.val (cycleVNode j) := ⟨i + 1, hvpos⟩
    have hch : hex.choose = i + 1 := by
      by_contra hne
      have h0 : x.val (cycleVNode hex.choose) = 0 := hzero _ (by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨fun h ↦ hne (cycleVNode_inj h), cycleVNode_ne_cycleENode hk _ _⟩)
      linarith [hex.choose_spec]
    split_ifs
    rw [hch, he1_zero, mul_zero, add_zero, add_sub_cancel_right]
    change QuotientAddGroup.mk (((i + 1).val : ℝ) - (1 / 2 : ℝ) * x.val (cycleENode i)) = _
    rw [QuotientAddGroup.mk_sub, zmod_coe_succ hk i, ← QuotientAddGroup.mk_sub]
  · have hv0 : x.val (cycleVNode (i + 1)) = 0 := le_antisymm (not_lt.mp hvpos) (hnn _)
    have he1 : x.val (cycleENode i) = 1 := by linarith
    have hnex : ¬ ∃ j : ZMod k, 0 < x.val (cycleVNode j) := by
      rintro ⟨j, hj⟩
      by_cases hji : j = i + 1
      · subst hji; linarith
      · have h0 : x.val (cycleVNode j) = 0 := hzero _ (by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨fun h ↦ hji (cycleVNode_inj h), cycleVNode_ne_cycleENode hk _ _⟩)
        linarith
    have hex' : ∃ j : ZMod k, x.val (cycleENode j) = 1 := ⟨i, he1⟩
    have hch' : hex'.choose = i := by
      by_contra hne
      have h0 : x.val (cycleENode hex'.choose) = 0 := hzero _ (by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨(cycleVNode_ne_cycleENode hk _ _).symm, fun h ↦ hne (cycleENode_inj hk h)⟩)
      linarith [hex'.choose_spec]
    split_ifs
    rw [hch', he1]; congr 1; ring

private lemma cycleToAddCircleFun_continuous {k : ℕ} (hk : 3 ≤ k) :
    Continuous (cycleToAddCircleFun k) := by
  classical
  refine continuous_iff_faceInclusion.mpr fun S ↦ ?_
  rcases cycle_simplex_subset hk S.property with ⟨i, hi | hi⟩
  · have heq : cycleToAddCircleFun k ∘ (cycleCubeComplex k).barycentricSubdivision.faceInclusion S =
        fun y ↦ QuotientAddGroup.mk ((i.val : ℝ) + (1 / 2 : ℝ) * y.val (cycleENode i)) :=
      funext fun y ↦ by
        rw [Function.comp_apply, cycleToAddCircleFun_eq_left hk _ i (fun z hz ↦ by
          change z ∈ (faceInclusion _ S y).val.support at hz; rw [faceInclusion_val] at hz
          exact hi (StandardSimplex.support_subset _ hz))]
        simp
    rw [heq]
    exact (AddCircle.continuous_mk' (k : ℝ)).comp
      (continuous_const.add (continuous_const.mul
        ((continuous_apply (cycleENode i)).comp continuous_induced_dom)))
  · have heq : cycleToAddCircleFun k ∘ (cycleCubeComplex k).barycentricSubdivision.faceInclusion S =
        fun y ↦ QuotientAddGroup.mk ((i.val : ℝ) + 1 - (1 / 2 : ℝ) * y.val (cycleENode i)) :=
      funext fun y ↦ by
        rw [Function.comp_apply, cycleToAddCircleFun_eq_right hk _ i (fun z hz ↦ by
          change z ∈ (faceInclusion _ S y).val.support at hz; rw [faceInclusion_val] at hz
          exact hi (StandardSimplex.support_subset _ hz))]
        simp
    rw [heq]
    exact (AddCircle.continuous_mk' (k : ℝ)).comp
      (continuous_const.sub (continuous_const.mul
        ((continuous_apply (cycleENode i)).comp continuous_induced_dom)))

private noncomputable def addCircleToCycleFun (k : ℕ) (hk : 3 ≤ k) (z : AddCircle (k : ℝ)) :
    (cycleCubeComplex k).barycentricSubdivision.Realization := by
  classical
  have : NeZero k := ⟨by omega⟩
  have : Fact ((0 : ℝ) < k) := ⟨by exact_mod_cast (by omega : 0 < k)⟩
  let t : ℝ := AddCircle.equivIco (k : ℝ) 0 z
  have ht : 0 ≤ t ∧ t < k := by
    have hmem := (AddCircle.equivIco (k : ℝ) 0 z).property; simpa [zero_add] using hmem
  let n : ℕ := Int.toNat ⌊t⌋
  have hn_coe : (n : ℝ) = (⌊t⌋ : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg (Int.floor_nonneg.mpr ht.1)
  let r : ℝ := t - n
  have hr : 0 ≤ r ∧ r < 1 :=
    ⟨by dsimp only [r]; rw [hn_coe]; exact sub_nonneg.mpr (Int.floor_le t),
      by dsimp only [r]; rw [hn_coe]; linarith [Int.lt_floor_add_one t]⟩
  let i : ZMod k := (n : ZMod k)
  let c : { s : Finset (ZMod k) // s ∈ cycleCubeComplex k } →₀ ℝ :=
    if r ≤ 1 / 2 then
      (1 - 2 * r) • Finsupp.single (cycleVNode i) (1 : ℝ) +
        (2 * r) • Finsupp.single (cycleENode i) (1 : ℝ)
    else
      (2 - 2 * r) • Finsupp.single (cycleENode i) (1 : ℝ) +
        (2 * r - 1) • Finsupp.single (cycleVNode (i + 1)) (1 : ℝ)
  have hsum_eq : c.sum (fun _ s ↦ s) = 1 := by
    dsimp only [c]; split_ifs <;>
    · rw [Finsupp.sum_add_index' (by simp) (by intros; ring),
        Finsupp.sum_smul_index' (by simp), Finsupp.sum_smul_index' (by simp),
        Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp)]; ring
  refine ⟨c, TauCeti.mem_standardGeometricComplex_space_iff.mpr ⟨?_, hsum_eq, ?_⟩⟩
  · intro s
    have hs0 : ∀ a, (0 : ℝ) ≤ Finsupp.single a (1 : ℝ) s := fun a ↦ by
      by_cases h : a = s <;> simp [h]
    dsimp only [c]; split_ifs
    · exact add_nonneg (mul_nonneg (by linarith [hr.1]) (hs0 _))
        (mul_nonneg (by linarith [hr.1]) (hs0 _))
    · exact add_nonneg (mul_nonneg (by linarith [hr.2]) (hs0 _))
        (mul_nonneg (by linarith [hr.2]) (hs0 _))
  · rw [mem_barycentricSubdivision_iff]
    have hne : c.support.Nonempty := Finsupp.support_nonempty_iff.mpr fun hc ↦ by
      rw [hc, Finsupp.sum_zero_index] at hsum_eq; norm_num at hsum_eq
    refine ⟨hne, fun a ha b hb _ ↦ ?_⟩
    dsimp only [c] at ha hb; split_ifs at ha hb with h
    · have hsub : ((1 - 2 * r) • Finsupp.single (cycleVNode i) (1 : ℝ) +
          (2 * r) • Finsupp.single (cycleENode i) (1 : ℝ)).support ⊆
          {cycleVNode i, cycleENode i} :=
        Finsupp.support_add.trans (Finset.union_subset
          (Finsupp.support_smul.trans
            (Finset.Subset.trans Finsupp.support_single_subset (by simp)))
          (Finsupp.support_smul.trans
            (Finset.Subset.trans Finsupp.support_single_subset (by simp))))
      have ha' := hsub ha; have hb' := hsub hb
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha' hb'
      rcases ha' with rfl | rfl <;> rcases hb' with rfl | rfl
      · exact .inl le_rfl
      · exact .inl (show ({i} : Finset (ZMod k)) ⊆ {i, i + 1} by simp)
      · exact .inr (show ({i} : Finset (ZMod k)) ⊆ {i, i + 1} by simp)
      · exact .inl le_rfl
    · have hsub : ((2 - 2 * r) • Finsupp.single (cycleENode i) (1 : ℝ) +
          (2 * r - 1) • Finsupp.single (cycleVNode (i + 1)) (1 : ℝ)).support ⊆
          {cycleVNode (i + 1), cycleENode i} :=
        Finsupp.support_add.trans (Finset.union_subset
          (Finsupp.support_smul.trans
            (Finset.Subset.trans Finsupp.support_single_subset (by simp)))
          (Finsupp.support_smul.trans
            (Finset.Subset.trans Finsupp.support_single_subset (by simp))))
      have ha' := hsub ha; have hb' := hsub hb
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha' hb'
      rcases ha' with rfl | rfl <;> rcases hb' with rfl | rfl
      · exact .inl le_rfl
      · exact .inl (show ({i + 1} : Finset (ZMod k)) ⊆ {i, i + 1} by simp)
      · exact .inr (show ({i + 1} : Finset (ZMod k)) ⊆ {i, i + 1} by simp)
      · exact .inl le_rfl

private lemma addCircleToCycleFun_val {k : ℕ} (hk : 3 ≤ k) {t : ℝ} (ht : 0 ≤ t ∧ t < k) :
    (addCircleToCycleFun k hk (QuotientAddGroup.mk t)).val =
      let n : ℕ := Int.toNat ⌊t⌋
      let r : ℝ := t - n
      let i : ZMod k := (n : ZMod k)
      if r ≤ 1 / 2 then
        (1 - 2 * r) • Finsupp.single (cycleVNode i) (1 : ℝ) +
          (2 * r) • Finsupp.single (cycleENode i) (1 : ℝ)
      else
        (2 - 2 * r) • Finsupp.single (cycleENode i) (1 : ℝ) +
          (2 * r - 1) • Finsupp.single (cycleVNode (i + 1)) (1 : ℝ) := by
  have : NeZero k := ⟨by omega⟩
  have : Fact ((0 : ℝ) < k) := ⟨by exact_mod_cast (by omega : 0 < k)⟩
  dsimp only [addCircleToCycleFun]
  rw [AddCircle.equivIco_coe_of_mem (by simpa [zero_add] using ht)]

/-- For `k ≥ 3`, the geometric realization `|cycleCubeComplex k|` is homeomorphic to
`AddCircle (k : ℝ)`. -/
theorem cycleCubeComplex_realization_homeo_addCircle {k : ℕ} (hk : 3 ≤ k) :
    Nonempty ((cycleCubeComplex k).barycentricSubdivision.Realization ≃ₜ AddCircle (k : ℝ)) := by
  classical
  have : NeZero k := ⟨by omega⟩
  have : Fact ((0 : ℝ) < k) := ⟨by exact_mod_cast (by omega : 0 < k)⟩
  have hT2 : T2Space (AddCircle (k : ℝ)) :=
    ((AddCircle.homeomorphAddCircle (k : ℝ) (2 * Real.pi)
      (Nat.cast_ne_zero.mpr (NeZero.ne k)) (by positivity)).trans
      AddCircle.homeomorphCircle').isEmbedding.t2Space
  have hleft : Function.LeftInverse (addCircleToCycleFun k hk) (cycleToAddCircleFun k) := by
    intro x
    obtain ⟨hnn, hsum, hsupp⟩ := TauCeti.mem_standardGeometricComplex_space_iff.mp x.property
    rcases cycle_simplex_subset hk hsupp with ⟨i, hi | hi⟩
    · have hzero : ∀ z, z ∉ ({cycleVNode i, cycleENode i} : Finset _) → x.val z = 0 := fun z hz ↦
        Finsupp.notMem_support_iff.mp fun h ↦ hz (hi h)
      have hxsum : x.val (cycleVNode i) + x.val (cycleENode i) = 1 := by
        rw [← hsum, Finsupp.sum_of_support_subset _ hi _ (fun _ _ ↦ rfl),
          Finset.sum_pair (cycleVNode_ne_cycleENode hk i i)]
      have ht_mem : (i.val : ℝ) + (1 / 2 : ℝ) * x.val (cycleENode i) ∈ Set.Ico (0 : ℝ) (0 + k) :=
        ⟨add_nonneg (Nat.cast_nonneg _) (mul_nonneg (by norm_num) (hnn _)), by
          have hlt : (i.val : ℝ) + 1 ≤ k := by
            exact_mod_cast Nat.succ_le_of_lt (ZMod.val_lt i)
          linarith [hnn (cycleVNode i)]⟩
      have heq_t : (AddCircle.equivIco (k : ℝ) 0 (cycleToAddCircleFun k x) : ℝ) =
          (i.val : ℝ) + (1 / 2 : ℝ) * x.val (cycleENode i) := by
        rw [cycleToAddCircleFun_eq_left hk x i hi]; exact AddCircle.equivIco_coe_of_mem ht_mem
      have hfl : ⌊(i.val : ℝ) + (1 / 2 : ℝ) * x.val (cycleENode i)⌋ = (i.val : ℤ) := by
        rw [Int.floor_eq_iff]; push_cast
        constructor <;> linarith [hnn (cycleVNode i), hnn (cycleENode i)]
      apply Subtype.ext; ext z; dsimp only [addCircleToCycleFun]
      simp only [heq_t, hfl, Int.toNat_natCast, ZMod.natCast_zmod_val]
      split_ifs with hif
      · by_cases hz1 : z = cycleVNode i
        · subst hz1; simp [(cycleVNode_ne_cycleENode hk i i).symm]; linarith
        · by_cases hz2 : z = cycleENode i
          · subst hz2; simp [cycleVNode_ne_cycleENode hk i i]
          · simp [hz1, hz2, hzero z (by simp [hz1, hz2])]
      · exfalso; apply hif; linarith [hnn (cycleVNode i)]
    · have hzero : ∀ z, z ∉ ({cycleVNode (i + 1), cycleENode i} : Finset _) → x.val z = 0 :=
        fun z hz ↦ Finsupp.notMem_support_iff.mp fun h ↦ hz (hi h)
      have hxsum : x.val (cycleVNode (i + 1)) + x.val (cycleENode i) = 1 := by
        rw [← hsum, Finsupp.sum_of_support_subset _ hi _ (fun _ _ ↦ rfl),
          Finset.sum_pair (cycleVNode_ne_cycleENode hk (i + 1) i)]
      have hval : cycleToAddCircleFun k x =
          QuotientAddGroup.mk ((i.val : ℝ) + (1 + x.val (cycleVNode (i + 1))) / 2) := by
        rw [cycleToAddCircleFun_eq_right hk x i hi]; congr 1; linarith
      by_cases hv1 : x.val (cycleVNode (i + 1)) = 1
      · have he0 : x.val (cycleENode i) = 0 := by linarith
        have hval1 : cycleToAddCircleFun k x = QuotientAddGroup.mk ((i + 1).val : ℝ) := by
          rw [hval, hv1, QuotientAddGroup.mk_add, show ((1 + (1 : ℝ)) / 2 : ℝ) = 1 from by norm_num,
            ← QuotientAddGroup.mk_add, zmod_coe_succ hk i]
        have heq_t : (AddCircle.equivIco (k : ℝ) 0 (cycleToAddCircleFun k x) : ℝ) =
            ((i + 1).val : ℝ) := by
          rw [hval1]
          exact AddCircle.equivIco_coe_of_mem
            ⟨by positivity, by rw [zero_add]; exact_mod_cast ZMod.val_lt (i + 1)⟩
        apply Subtype.ext; ext z; dsimp only [addCircleToCycleFun]
        simp only [heq_t, Int.floor_natCast, Int.toNat_natCast, ZMod.natCast_zmod_val, sub_self]
        split_ifs with hif
        · by_cases hz1 : z = cycleVNode (i + 1)
          · subst hz1; simp [hv1]
          · by_cases hz2 : z = cycleENode i
            · subst hz2; simp [he0, cycleVNode_ne_cycleENode hk]
            · simp [hz1, hzero z (by simp [hz1, hz2])]
        · exfalso; apply hif; norm_num
      · have hv_lt1 : x.val (cycleVNode (i + 1)) < 1 :=
          lt_of_le_of_ne (by linarith [hnn (cycleENode i)]) hv1
        have ht_mem : (i.val : ℝ) + (1 + x.val (cycleVNode (i + 1))) / 2 ∈ Set.Ico (0 : ℝ) (0 +
            k) :=
          ⟨by linarith [hnn (cycleVNode (i + 1))], by
            have hlt : (i.val : ℝ) + 1 ≤ k := by
              exact_mod_cast Nat.succ_le_of_lt (ZMod.val_lt i)
            linarith⟩
        have heq_t : (AddCircle.equivIco (k : ℝ) 0 (cycleToAddCircleFun k x) : ℝ) =
            (i.val : ℝ) + (1 + x.val (cycleVNode (i + 1))) / 2 := by
          rw [hval]; exact AddCircle.equivIco_coe_of_mem ht_mem
        have hfl : ⌊(i.val : ℝ) + (1 + x.val (cycleVNode (i + 1))) / 2⌋ = (i.val : ℤ) := by
          rw [Int.floor_eq_iff]; push_cast
          constructor <;> linarith [hnn (cycleVNode (i + 1))]
        apply Subtype.ext; ext z; dsimp only [addCircleToCycleFun]
        simp only [heq_t, hfl, Int.toNat_natCast, ZMod.natCast_zmod_val]
        by_cases hpos : 0 < x.val (cycleVNode (i + 1))
        · split_ifs with hif
          · exfalso; linarith
          · by_cases hz1 : z = cycleVNode (i + 1)
            · subst hz1; simp [cycleVNode_ne_cycleENode hk (i + 1) i]; linarith
            · by_cases hz2 : z = cycleENode i
              · subst hz2; simp [(cycleVNode_ne_cycleENode hk (i + 1) i).symm]; linarith
              · simp [hz1, hz2, hzero z (by simp [hz1, hz2])]
        · have hv0 : x.val (cycleVNode (i + 1)) = 0 := le_antisymm (not_lt.mp hpos) (hnn _)
          have he1 : x.val (cycleENode i) = 1 := by linarith
          split_ifs with hif
          · by_cases hz1 : z = cycleENode i
            · subst hz1; simp [he1, hv0]
            · have hz0 : x.val z = 0 :=
                if hz3 : z = cycleVNode (i + 1) then hz3 ▸ hv0 else hzero z (by simp [hz1, hz3])
              rw [hz0]
              by_cases hV : z = cycleVNode i
              · subst hV; simp [(cycleVNode_ne_cycleENode hk i i).symm, hv0]
              · simp [hz1, hV]
          · exfalso; apply hif; linarith [hnn (cycleVNode (i + 1))]
  have hright : Function.RightInverse (addCircleToCycleFun k hk) (cycleToAddCircleFun k) := by
    intro z
    let t : ℝ := AddCircle.equivIco (k : ℝ) 0 z
    have ht : 0 ≤ t ∧ t < k := by
      have hmem := (AddCircle.equivIco (k : ℝ) 0 z).property; simpa [zero_add] using hmem
    let n : ℕ := Int.toNat ⌊t⌋
    have hn_lt : n < k := by
      have hfl : ⌊t⌋ < (k : ℤ) := Int.floor_lt.mpr (by exact_mod_cast ht.2)
      have hnn : 0 ≤ ⌊t⌋ := Int.floor_nonneg.mpr ht.1; omega
    let r : ℝ := t - n
    let i : ZMod k := (n : ZMod k)
    have hi_val : (i.val : ℝ) = n := by rw [ZMod.val_natCast_of_lt hn_lt]
    have hcoe_t : (QuotientAddGroup.mk t : AddCircle (k : ℝ)) = z := AddCircle.coe_equivIco
    rw [← hcoe_t]
    by_cases hr12 : r ≤ 1 / 2
    · have hval : (addCircleToCycleFun k hk (QuotientAddGroup.mk t)).val =
          (1 - 2 * r) • Finsupp.single (cycleVNode i) (1 : ℝ) +
            (2 * r) • Finsupp.single (cycleENode i) (1 : ℝ) := by
        rw [addCircleToCycleFun_val hk ht]
        change (if r ≤ 1 / 2 then (1 - 2 * r) • Finsupp.single (cycleVNode i) (1 : ℝ) +
          (2 * r) • Finsupp.single (cycleENode i) (1 : ℝ) else _) = _
        simp only [hr12, ↓reduceIte]
      have hsub : (addCircleToCycleFun k hk (QuotientAddGroup.mk t)).val.support ⊆
          {cycleVNode i, cycleENode i} := by
        rw [hval]
        exact Finsupp.support_add.trans (Finset.union_subset
          (Finsupp.support_smul.trans (Finset.Subset.trans Finsupp.support_single_subset
            (by simp)))
          (Finsupp.support_smul.trans (Finset.Subset.trans Finsupp.support_single_subset
            (by simp))))
      rw [cycleToAddCircleFun_eq_left hk _ i hsub, hval]
      simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Finsupp.single_eq_same, Finsupp.single_eq_of_ne (cycleVNode_ne_cycleENode hk i i).symm,
        mul_zero, mul_one, zero_add, hi_val]
      congr 1; dsimp only [r]; ring
    · have hval : (addCircleToCycleFun k hk (QuotientAddGroup.mk t)).val =
          (2 - 2 * r) • Finsupp.single (cycleENode i) (1 : ℝ) +
            (2 * r - 1) • Finsupp.single (cycleVNode (i + 1)) (1 : ℝ) := by
        rw [addCircleToCycleFun_val hk ht]
        change (if r ≤ 1 / 2 then _ else
          (2 - 2 * r) • Finsupp.single (cycleENode i) (1 : ℝ) +
            (2 * r - 1) • Finsupp.single (cycleVNode (i + 1)) (1 : ℝ)) = _
        simp only [hr12, ↓reduceIte]
      have hsub : (addCircleToCycleFun k hk (QuotientAddGroup.mk t)).val.support ⊆
          {cycleVNode (i + 1), cycleENode i} := by
        rw [hval]
        exact Finsupp.support_add.trans (Finset.union_subset
          (Finsupp.support_smul.trans (Finset.Subset.trans Finsupp.support_single_subset
            (by simp)))
          (Finsupp.support_smul.trans (Finset.Subset.trans Finsupp.support_single_subset
            (by simp))))
      rw [cycleToAddCircleFun_eq_right hk _ i hsub, hval]
      have hne_ve : cycleVNode (i + 1) ≠ cycleENode i := cycleVNode_ne_cycleENode hk (i + 1) i
      rw [FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, FunLike.coe_smul, Pi.smul_apply,
        Pi.smul_apply, smul_eq_mul, smul_eq_mul, Finsupp.single_eq_same,
        Finsupp.single_eq_of_ne hne_ve.symm, mul_one, mul_zero, add_zero, hi_val]
      congr 1; dsimp only [r]; ring
  let e : (cycleCubeComplex k).barycentricSubdivision.Realization ≃ AddCircle (k : ℝ) :=
    ⟨cycleToAddCircleFun k, addCircleToCycleFun k hk, hleft, hright⟩
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := e) (cycleToAddCircleFun_continuous hk)⟩

/-- For `k ≥ 3`, the geometric realization `|cycleCubeComplex k|` is homeomorphic to
`TopCat.sphere.{0} 1`. -/
theorem cycleCubeComplex_realization_homeo_sphere_one {k : ℕ} (hk : 3 ≤ k) :
    Nonempty ((cycleCubeComplex k).barycentricSubdivision.Realization ≃ₜ TopCat.sphere.{0} 1) := by
  have : NeZero k := ⟨by omega⟩
  obtain ⟨e₁⟩ := cycleCubeComplex_realization_homeo_addCircle hk
  let e₂ : AddCircle (k : ℝ) ≃ₜ AddCircle (2 * Real.pi) :=
    AddCircle.homeomorphAddCircle (k : ℝ) (2 * Real.pi)
      (Nat.cast_ne_zero.mpr (NeZero.ne k)) (by positivity)
  let e₃ : AddCircle (2 * Real.pi) ≃ₜ Circle := AddCircle.homeomorphCircle'
  let e₄ : Circle ≃ₜ TopCat.sphere.{0} 1 :=
    Homeomorph.ulift.symm.trans TauCeti.sphereOneHomeomorphCircle.symm
  exact ⟨e₁.trans (e₂.trans (e₃.trans e₄))⟩

/-- For `k ≥ 3` (in particular `k ≥ 5`), `H¹(|cycleCubeComplex k|; ℚ)` is nontrivial. -/
theorem cycleCubeComplex.nontrivial_singularCohomology_one_rat {k : ℕ} (hk : 3 ≤ k) :
    Nontrivial
      ((TopCat.of (cycleCubeComplex k).barycentricSubdivision.Realization).singularCohomology
        (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) 1) := by
  obtain ⟨e⟩ := cycleCubeComplex_realization_homeo_sphere_one hk
  let iso := (TauCeti.singularCohomologyFunctor (ModuleCat.of ℚ ℚ) ℚ
    (ModuleCat.of ℚ ℚ) 1).mapIso (TopCat.isoOfHomeo (X := TopCat.of _)
      (Y := TopCat.sphere.{0} 1) e).op
  let eqv := iso.symm.toLinearEquiv.toEquiv.trans
    (TauCeti.singularCohomologyTopCatSphereEquiv ℚ (ModuleCat.of ℚ ℚ) 0).toEquiv
  exact eqv.nontrivial

/-- For `k ≥ 3` (in particular `k ≥ 5`) and `i ≥ 2`, `Hⁱ(|cycleCubeComplex k|; ℤ)` is
subsingleton (vanishes). -/
theorem cycleCubeComplex.subsingleton_singularCohomology_of_ge_two_int {k i : ℕ} (hk : 3 ≤ k)
    (hi : 2 ≤ i) :
    Subsingleton
      ((TopCat.of (cycleCubeComplex k).barycentricSubdivision.Realization).singularCohomology
        (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ) i) := by
  obtain ⟨e⟩ := cycleCubeComplex_realization_homeo_sphere_one hk
  obtain ⟨q, rfl⟩ : ∃ q : ℕ, i = q + 2 := ⟨i - 2, by omega⟩
  let iso := (TauCeti.singularCohomologyFunctor (ModuleCat.of ℤ ℤ) ℤ
    (ModuleCat.of ℤ ℤ) (q + 2)).mapIso (TopCat.isoOfHomeo (X := TopCat.of _)
      (Y := TopCat.sphere.{0} 1) e).op
  have hz := TauCeti.isZero_singularCohomology_topCatSphere_of_ne ℤ (ModuleCat.of ℤ ℤ) 1 (q + 1)
    (by omega)
  exact ModuleCat.isZero_iff_subsingleton.mp (hz.of_iso iso.symm)

lemma cycleCubeComplex_cubicalAdjGraph_eq {k : ℕ} :
    (cycleCubeComplex k).cubicalAdjGraph = (cycleCubeComplex k).oneSkeleton := by
  classical
  ext u v
  simp only [cubicalAdjGraph_adj, cubicalAdj_iff, oneSkeleton_adj]
  refine and_congr_right fun hne ↦ ⟨?_, fun h ↦ ⟨{u, v}, h, by simp, by simp⟩⟩
  rintro ⟨σ, hσ, hu, hv⟩
  rcases hσ with ⟨i, rfl⟩ | ⟨i, rfl⟩
  · exfalso; simp only [Finset.mem_singleton] at hu hv; exact hne (hu.trans hv.symm)
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
    have heq : ({u, v} : Finset (ZMod k)) = {i, i + 1} := by
      rcases hu with hu | hu <;> rcases hv with hv | hv
      · exact absurd (hu.trans hv.symm) hne
      · rw [hu, hv]
      · rw [hu, hv, Finset.pair_comm]
      · exact absurd (hu.trans hv.symm) hne
    exact heq ▸ .inr ⟨i, rfl⟩

lemma cycleCubeComplex_oneSkeleton_connected {k : ℕ} (hk : 3 ≤ k) :
    (cycleCubeComplex k).oneSkeleton.Connected := by
  have : NeZero k := ⟨by omega⟩
  have h1ne := zmod_one_ne_zero (by omega : 2 ≤ k)
  have hadj : ∀ x : ZMod k, (cycleCubeComplex k).oneSkeleton.Adj x (x + 1) := fun x ↦
    cycleCubeComplex_oneSkeleton_adj.mpr ⟨fun h ↦ h1ne (by linear_combination -h), .inl rfl⟩
  refine ⟨fun u v ↦ ?_⟩
  have hstep : ∀ (a : ZMod k) (n : ℕ),
      (cycleCubeComplex k).oneSkeleton.Reachable a (a + (n : ZMod k)) := fun a n ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      refine ih.trans (SimpleGraph.Adj.reachable ?_)
      push_cast; rw [← add_assoc]; exact hadj _
  simpa [ZMod.natCast_zmod_val] using hstep u (v - u).val

end CycleTopology

end CycleCubeComplex

end AbstractCubeComplex
