module

public import PaperLib.Analysis.Normed.L1Predual.Extensions

import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Analysis.LocallyConvex.WeakDual
import Mathlib.Analysis.Normed.Module.WeakDual
import TauCeti.Analysis.Normed.Module.Dual.LocalReflexivity

/-!
# Order and Dedekind Completeness on the Bidual of an $L_1$-Predual

This module establishes the second structural pillar in the direct proof of Lindenstrauss's
characterization of real $L_1$-preduals:

1. `hasAlmostFourBallIntersectionProperty_doubleDual_fourBall`: if a real normed space `X` has the
   almost 4-ball intersection property, then its bidual `X**` has the *exact* 4-ball intersection
   property (via the Principle of Local Reflexivity and Banach--Alaoglu weak*-compactness).
2. `DualAMSpace`: for any nontrivial real normed space `E` whose dual `W = StrongDual ℝ E`
   satisfies the exact 4-ball intersection property, Krein--Milman yields an extreme point `e` of
   the closed unit ball of `W`, inducing a Dedekind-complete AM-space lattice structure on `W`
   with order unit `e` and norm characterization `‖u‖ ≤ r ↔ -r • e ≤ u ≤ r • e`.

## Source correspondence

* — `PaperLib.Analysis.Normed.L1Predual`.
* —
  `PaperLib.Analysis.Normed.L1Predual.hasAlmostFourBallIntersectionProperty_doubleDual_fourBall`.
* — `PaperLib.Analysis.Normed.L1Predual.DualAMSpace`,
  `PaperLib.Analysis.Normed.L1Predual.DualAMSpace.ofHasFourBall`.

## References

* J. Lindenstrauss, *Extension of compact operators*, Mem. Amer. Math. Soc. **48** (1964),
  Theorem 6.1, DOI: `10.1090/memo/0048`.
* H. E. Lacey, *The Isometric Theory of Classical Banach Spaces*, Grundlehren **208**,
  Springer (1974), Chapter 7, DOI: `10.1007/978-3-642-65762-7`.
* Abraham Rueda Zoca, *A characterisation of $L_1$-preduals in terms of extending Lipschitz
  maps*, arXiv:2104.06738 (2021) (source licensed under CC BY 4.0).
-/

public section

open Metric Set Filter Topology WeakDual
open scoped BigOperators Finset

universe u

namespace PaperLib.Analysis.Normed.L1Predual

section AlmostFourBallToDoubleDual

/-- If a real normed space `X` has the almost 4-ball intersection property, then its bidual
`StrongDual ℝ (StrongDual ℝ X)` satisfies the exact 4-ball intersection property. -/
theorem hasAlmostFourBallIntersectionProperty_doubleDual_fourBall
    {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (hX : HasAlmostFourBallIntersectionProperty X) :
    HasFourBallIntersectionProperty (StrongDual ℝ (StrongDual ℝ X)) := by
  rw [hasFourBallIntersectionProperty_iff_forall_pos]
  intro u r hr hpair
  have hdist : ∀ i j : Fin 4, ‖u i - u j‖ ≤ r i + r j := by
    intro i j
    by_cases hij : i = j
    · subst hij; rw [sub_self, norm_zero]; linarith [hr i]
    · obtain ⟨w, hwi, hwj⟩ := hpair i j hij
      have h1 : ‖w - u i‖ ≤ r i := by simpa only [mem_closedBall, dist_eq_norm] using hwi
      have h2 : ‖w - u j‖ ≤ r j := by simpa only [mem_closedBall, dist_eq_norm] using hwj
      have htri : u i - u j = (w - u j) - (w - u i) := by abel
      rw [htri]
      exact (norm_sub_le _ _).trans (by linarith)
  let M : ℝ := 2 * ‖u 0‖ + 2 * r 0
  let Idx := { p : Submodule ℝ (StrongDual ℝ X) × ℝ //
    FiniteDimensional ℝ p.1 ∧ 0 < p.2 ∧ p.2 < 1 / 2 }
  let K (p : Idx) : Set (WeakDual ℝ (StrongDual ℝ X)) :=
    (toStrongDual ⁻¹' closedBall (0 : StrongDual ℝ (StrongDual ℝ X)) M) ∩
      ⋂ (i : Fin 4) (g : p.val.1),
        { w : WeakDual ℝ (StrongDual ℝ X) |
          |w g.val - u i g.val| ≤ (1 + 2 * p.val.2) * r i * ‖g.val‖ }
  have hK_closed : ∀ p : Idx, IsClosed (K p) := by
    intro p
    refine (WeakDual.isCompact_closedBall (0 : StrongDual ℝ (StrongDual ℝ X)) M).isClosed.inter
      ?_
    refine isClosed_iInter fun i ↦ isClosed_iInter fun g ↦ ?_
    exact isClosed_le
      (continuous_abs.comp ((WeakDual.continuous_eval continuous_id g.val).sub continuous_const))
      continuous_const
  have hK_compact : ∀ p : Idx, IsCompact (K p) := fun p ↦
    (WeakDual.isCompact_closedBall (0 : StrongDual ℝ (StrongDual ℝ X)) M).of_isClosed_subset
      (hK_closed p) inter_subset_left
  have hK_ne : ∀ p : Idx, (K p).Nonempty := by
    intro ⟨⟨G, δ⟩, hGfin, hδpos, hδhalf⟩
    let _ : FiniteDimensional ℝ G := hGfin
    let V : Submodule ℝ (StrongDual ℝ (StrongDual ℝ X)) := Submodule.span ℝ (Set.range u)
    have _ : FiniteDimensional ℝ V := Module.Finite.span_of_finite ℝ (Set.finite_range u)
    obtain ⟨T, hTnorm, hTdual, -⟩ :=
      LinearIsometry.exists_continuousLinearMap_of_doubleDual (𝕜 := ℝ) (E := X) (V := V)
        V.subtypeₗᵢ G hδpos
    let uV (i : Fin 4) : V := ⟨u i, Submodule.subset_span ⟨i, rfl⟩⟩
    let x (i : Fin 4) : X := T (uV i)
    let r' (i : Fin 4) : ℝ := (1 + δ) * r i
    have hr' : ∀ i : Fin 4, 0 < r' i := fun i ↦ mul_pos (by linarith) (hr i)
    have hpairX : ∀ i j : Fin 4, i ≠ j →
        (closedBall (x i) (r' i) ∩ closedBall (x j) (r' j)).Nonempty := by
      intro i j _
      have hd : ‖x i - x j‖ ≤ r' i + r' j := by
        have hsub : x i - x j = T (uV i - uV j) := (map_sub T (uV i) (uV j)).symm
        rw [hsub]
        calc ‖T (uV i - uV j)‖
          _ ≤ (1 + δ) * ‖uV i - uV j‖ := (hTnorm _).2
          _ = (1 + δ) * ‖u i - u j‖ := rfl
          _ ≤ (1 + δ) * (r i + r j) := mul_le_mul_of_nonneg_left (hdist i j) (by linarith)
          _ = r' i + r' j := by dsimp only [r']; ring
      have hri_pos : 0 < r' i := hr' i
      have hrj_pos : 0 < r' j := hr' j
      have hsum_pos : 0 < r' i + r' j := add_pos hri_pos hrj_pos
      let t : ℝ := r' i / (r' i + r' j)
      have ht_nn : 0 ≤ t := div_nonneg hri_pos.le hsum_pos.le
      have h1mt_nn : 0 ≤ r' j / (r' i + r' j) := div_nonneg hrj_pos.le hsum_pos.le
      refine ⟨(1 - t) • x i + t • x j, ?_, ?_⟩
      · rw [mem_closedBall, dist_eq_norm]
        have heq : (1 - t) • x i + t • x j - x i = t • (x j - x i) := by module
        rw [heq, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht_nn, norm_sub_rev]
        calc t * ‖x i - x j‖
          _ ≤ t * (r' i + r' j) := mul_le_mul_of_nonneg_left hd ht_nn
          _ = r' i := div_mul_cancel₀ _ hsum_pos.ne'
      · rw [mem_closedBall, dist_eq_norm]
        have heq : (1 - t) • x i + t • x j - x j = (1 - t) • (x i - x j) := by module
        have h1mt : 1 - t = r' j / (r' i + r' j) := by
          dsimp only [t]; field_simp [hsum_pos.ne']; ring
        rw [heq, norm_smul, Real.norm_eq_abs, h1mt, abs_of_nonneg h1mt_nn]
        calc r' j / (r' i + r' j) * ‖x i - x j‖
          _ ≤ r' j / (r' i + r' j) * (r' i + r' j) := mul_le_mul_of_nonneg_left hd h1mt_nn
          _ = r' j := div_mul_cancel₀ _ hsum_pos.ne'
    let rmin : ℝ := Finset.univ.inf' Finset.univ_nonempty r
    have hrmin_pos : 0 < rmin := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hr i
    obtain ⟨z, hz⟩ := hX x r' hr' hpairX (δ * rmin) (mul_pos hδpos hrmin_pos)
    have hzx : ∀ i : Fin 4, ‖z - x i‖ ≤ (1 + 2 * δ) * r i := by
      intro i
      have hi : ‖z - x i‖ ≤ (1 + δ) * r i + δ * rmin := by
        simpa only [mem_closedBall, dist_eq_norm, r'] using mem_iInter.mp hz i
      have hrm : rmin ≤ r i := Finset.inf'_le r (Finset.mem_univ i)
      nlinarith
    let jz : StrongDual ℝ (StrongDual ℝ X) := NormedSpace.inclusionInDoubleDual ℝ X z
    refine ⟨StrongDual.toWeakDual jz, ?_, ?_⟩
    · rw [mem_preimage, mem_closedBall_zero_iff]
      change ‖jz‖ ≤ M
      have hz_norm : ‖jz‖ ≤ ‖z‖ := NormedSpace.double_dual_bound ℝ X z
      have hx0 : ‖x 0‖ ≤ (1 + δ) * ‖u 0‖ := (hTnorm (uV 0)).2
      have htri : ‖z‖ ≤ ‖z - x 0‖ + ‖x 0‖ := by
        simpa only [sub_add_cancel] using norm_add_le (z - x 0) (x 0)
      have hz0 := hzx 0
      dsimp only [M]
      nlinarith [norm_nonneg (u 0), hr 0]
    · refine mem_iInter.mpr fun i ↦ mem_iInter.mpr fun g ↦ ?_
      change |jz g.val - u i g.val| ≤ (1 + 2 * δ) * r i * ‖g.val‖
      have hgu : g.val (x i) = u i g.val := hTdual (uV i) g.val g.property
      have heq : jz g.val - u i g.val = g.val (z - x i) := by
        rw [map_sub, hgu]; rfl
      rw [heq]
      calc |g.val (z - x i)|
        _ = ‖g.val (z - x i)‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖g.val‖ * ‖z - x i‖ := g.val.le_opNorm _
        _ ≤ ‖g.val‖ * ((1 + 2 * δ) * r i) := mul_le_mul_of_nonneg_left (hzx i) (norm_nonneg _)
        _ = (1 + 2 * δ) * r i * ‖g.val‖ := by ring
  have hK_dir : Directed (· ⊇ ·) K := by
    rintro ⟨⟨G₁, δ₁⟩, hG₁, hδ₁p, hδ₁h⟩ ⟨⟨G₂, δ₂⟩, hG₂, hδ₂p, hδ₂h⟩
    have _ : FiniteDimensional ℝ G₁ := hG₁
    have _ : FiniteDimensional ℝ G₂ := hG₂
    let p : Idx := ⟨(G₁ ⊔ G₂, min δ₁ δ₂), Submodule.finiteDimensional_sup G₁ G₂,
      lt_min hδ₁p hδ₂p, (min_le_left _ _).trans_lt hδ₁h⟩
    refine ⟨p, ?_, ?_⟩
    · rintro w ⟨hwM, hwI⟩
      refine ⟨hwM, mem_iInter.mpr fun i ↦ mem_iInter.mpr fun g ↦ ?_⟩
      have hmem : |w g.val - u i g.val| ≤ (1 + 2 * min δ₁ δ₂) * r i * ‖g.val‖ :=
        mem_iInter.mp (mem_iInter.mp hwI i) ⟨g.val, Submodule.mem_sup_left g.property⟩
      have hle : min δ₁ δ₂ ≤ δ₁ := min_le_left _ _
      change |w g.val - u i g.val| ≤ (1 + 2 * δ₁) * r i * ‖g.val‖
      exact hmem.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by linarith) (hr i).le) (norm_nonneg g.val))
    · rintro w ⟨hwM, hwI⟩
      refine ⟨hwM, mem_iInter.mpr fun i ↦ mem_iInter.mpr fun g ↦ ?_⟩
      have hmem : |w g.val - u i g.val| ≤ (1 + 2 * min δ₁ δ₂) * r i * ‖g.val‖ :=
        mem_iInter.mp (mem_iInter.mp hwI i) ⟨g.val, Submodule.mem_sup_right g.property⟩
      have hle : min δ₁ δ₂ ≤ δ₂ := min_le_right _ _
      change |w g.val - u i g.val| ≤ (1 + 2 * δ₂) * r i * ‖g.val‖
      exact hmem.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by linarith) (hr i).le) (norm_nonneg g.val))
  have hIdx_ne : Nonempty Idx := ⟨⟨(⊥, 1 / 4), inferInstance, by norm_num, by norm_num⟩⟩
  obtain ⟨w, hw⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    K hK_dir hK_ne hK_compact hK_closed
  refine ⟨WeakDual.toStrongDual w, mem_iInter.mpr fun i ↦ ?_⟩
  rw [mem_closedBall, dist_eq_norm]
  refine ContinuousLinearMap.opNorm_le_bound _ (hr i).le fun g ↦ ?_
  rw [FunLike.coe_sub, Pi.sub_apply, Real.norm_eq_abs]
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  by_cases hg : ‖g‖ = 0
  · have hg0 : g = 0 := norm_eq_zero.mp hg
    simp [hg0, hε.le]
  have hgpos : 0 < ‖g‖ := lt_of_le_of_ne (norm_nonneg g) (Ne.symm hg)
  have hri : 0 < r i := hr i
  let δ : ℝ := min (1 / 4) (ε / (2 * r i * ‖g‖))
  have hδpos : 0 < δ := lt_min (by norm_num) (div_pos hε (by positivity))
  have hδhalf : δ < 1 / 2 := (min_le_left _ _).trans_lt (by norm_num)
  have hδle : δ ≤ ε / (2 * r i * ‖g‖) := min_le_right _ _
  let G : Submodule ℝ (StrongDual ℝ X) := Submodule.span ℝ {g}
  let p : Idx := ⟨(G, δ), Module.Finite.span_singleton ℝ g, hδpos, hδhalf⟩
  have hw_p := (mem_iInter.mp hw p).2
  have hwg := mem_iInter.mp (mem_iInter.mp hw_p i) ⟨g, Submodule.subset_span (mem_singleton g)⟩
  change |w g - u i g| ≤ (1 + 2 * δ) * r i * ‖g‖ at hwg
  have hmul : 2 * δ * r i * ‖g‖ ≤ ε := by
    have h1 := mul_le_mul_of_nonneg_right hδle (by positivity : 0 ≤ 2 * r i * ‖g‖)
    rw [div_mul_cancel₀ _ (by positivity)] at h1
    linarith
  change |w g - u i g| ≤ r i * ‖g‖ + ε
  linarith

end AlmostFourBallToDoubleDual

section DualAMSpaceConstruction

/-- Bundled Dedekind-complete AM-space structure with order unit `unit` on the dual
`W = StrongDual ℝ E` of a nontrivial real normed space `E`. -/
structure DualAMSpace (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  /-- Distinguished unit-norm order unit in `StrongDual ℝ E`. -/
  unit : StrongDual ℝ E
  norm_unit : ‖unit‖ = 1
  /-- Order relation graph `{(u, v) | u ≤ v}` on `StrongDual ℝ E`. -/
  leRel : Set (StrongDual ℝ E × StrongDual ℝ E)
  le_refl' : ∀ u, (u, u) ∈ leRel
  le_trans' : ∀ {u v w}, (u, v) ∈ leRel → (v, w) ∈ leRel → (u, w) ∈ leRel
  le_antisymm' : ∀ {u v}, (u, v) ∈ leRel → (v, u) ∈ leRel → u = v
  le_add_left' : ∀ {u v}, (u, v) ∈ leRel → ∀ w, (w + u, w + v) ∈ leRel
  le_smul' : ∀ {c : ℝ} {u v}, 0 ≤ c → (u, v) ∈ leRel → (c • u, c • v) ∈ leRel
  norm_le_iff' : ∀ (u : StrongDual ℝ E) {r : ℝ}, 0 ≤ r →
    (‖u‖ ≤ r ↔ ((-r) • unit, u) ∈ leRel ∧ (u, r • unit) ∈ leRel)
  /-- Binary lattice supremum on `StrongDual ℝ E`. -/
  sup : StrongDual ℝ E → StrongDual ℝ E → StrongDual ℝ E
  le_sup_left' : ∀ u v, (u, sup u v) ∈ leRel
  le_sup_right' : ∀ u v, (v, sup u v) ∈ leRel
  sup_le' : ∀ {u v w}, (u, w) ∈ leRel → (v, w) ∈ leRel → (sup u v, w) ∈ leRel
  /-- Binary lattice infimum on `StrongDual ℝ E`. -/
  inf : StrongDual ℝ E → StrongDual ℝ E → StrongDual ℝ E
  inf_le_left' : ∀ u v, (inf u v, u) ∈ leRel
  inf_le_right' : ∀ u v, (inf u v, v) ∈ leRel
  le_inf' : ∀ {u v w}, (w, u) ∈ leRel → (w, v) ∈ leRel → (w, inf u v) ∈ leRel
  exists_sSup' : ∀ {A : Set (StrongDual ℝ E)} {a₀ u₀ : StrongDual ℝ E},
    a₀ ∈ A → (∀ a ∈ A, (a, u₀) ∈ leRel) →
    ∃ s : StrongDual ℝ E, (∀ a ∈ A, (a, s) ∈ leRel) ∧
      ∀ v, (∀ a ∈ A, (a, v) ∈ leRel) → (s, v) ∈ leRel

namespace DualAMSpace

section OrderAPI

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] (A : DualAMSpace E)

/-- Partial order relation `u ≤ v` on `StrongDual ℝ E` induced by `A.leRel`. -/
@[expose] def le (u v : StrongDual ℝ E) : Prop := (u, v) ∈ A.leRel

@[simp]
lemma le_refl (u : StrongDual ℝ E) : A.le u u := A.le_refl' u

lemma le_trans {u v w : StrongDual ℝ E} (h1 : A.le u v) (h2 : A.le v w) : A.le u w :=
  A.le_trans' h1 h2

lemma le_antisymm {u v : StrongDual ℝ E} (h1 : A.le u v) (h2 : A.le v u) : u = v :=
  A.le_antisymm' h1 h2

lemma le_add_left {u v : StrongDual ℝ E} (h : A.le u v) (w : StrongDual ℝ E) :
    A.le (w + u) (w + v) := A.le_add_left' h w

lemma le_smul {c : ℝ} {u v : StrongDual ℝ E} (hc : 0 ≤ c) (h : A.le u v) :
    A.le (c • u) (c • v) := A.le_smul' hc h

lemma norm_le_iff (u : StrongDual ℝ E) {r : ℝ} (hr : 0 ≤ r) :
    ‖u‖ ≤ r ↔ A.le ((-r) • A.unit) u ∧ A.le u (r • A.unit) := A.norm_le_iff' u hr

lemma le_sup_left (u v : StrongDual ℝ E) : A.le u (A.sup u v) := A.le_sup_left' u v

lemma le_sup_right (u v : StrongDual ℝ E) : A.le v (A.sup u v) := A.le_sup_right' u v

lemma sup_le {u v w : StrongDual ℝ E} (h1 : A.le u w) (h2 : A.le v w) : A.le (A.sup u v) w :=
  A.sup_le' h1 h2

lemma inf_le_left (u v : StrongDual ℝ E) : A.le (A.inf u v) u := A.inf_le_left' u v

lemma inf_le_right (u v : StrongDual ℝ E) : A.le (A.inf u v) v := A.inf_le_right' u v

lemma le_inf {u v w : StrongDual ℝ E} (h1 : A.le w u) (h2 : A.le w v) : A.le w (A.inf u v) :=
  A.le_inf' h1 h2

lemma exists_sSup {S : Set (StrongDual ℝ E)} {a₀ u₀ : StrongDual ℝ E}
    (ha₀ : a₀ ∈ S) (hu₀ : ∀ a ∈ S, A.le a u₀) :
    ∃ s : StrongDual ℝ E, (∀ a ∈ S, A.le a s) ∧ ∀ v, (∀ a ∈ S, A.le a v) → A.le s v :=
  A.exists_sSup' ha₀ hu₀

end OrderAPI

section InternalHelpers

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma exists_extreme_unit [Nontrivial E] :
    ∃ e : StrongDual ℝ E,
      e ∈ (closedBall (0 : StrongDual ℝ E) 1).extremePoints ℝ ∧ ‖e‖ = 1 := by
  let S : Set (WeakDual ℝ E) := toStrongDual ⁻¹' closedBall (0 : StrongDual ℝ E) 1
  have hcomp : IsCompact S := WeakDual.isCompact_closedBall (0 : StrongDual ℝ E) 1
  have hne : S.Nonempty := ⟨0, by simp [S]⟩
  have _ : LocallyConvexSpace ℝ (WeakDual ℝ E) := WeakBilin.locallyConvexSpace
  obtain ⟨eW, heW⟩ := hcomp.extremePoints_nonempty hne
  let e : StrongDual ℝ E := toStrongDual eW
  have he_ext : e ∈ (closedBall (0 : StrongDual ℝ E) 1).extremePoints ℝ := by
    refine ⟨heW.1, fun x hx y hy hmem ↦ ?_⟩
    have hxS : StrongDual.toWeakDual x ∈ S := hx
    have hyS : StrongDual.toWeakDual y ∈ S := hy
    have hseg : eW ∈ openSegment ℝ (StrongDual.toWeakDual x) (StrongDual.toWeakDual y) := by
      rcases hmem with ⟨a, b, ha, hb, hab, hcomb⟩
      refine ⟨a, b, ha, hb, hab, ?_⟩
      change StrongDual.toWeakDual (a • x + b • y) = eW
      rw [hcomb]
      rfl
    exact congrArg toStrongDual (heW.2 hxS hyS hseg)
  have hnorm1 : ‖e‖ = 1 := by
    have hle1 : ‖e‖ ≤ 1 := mem_closedBall_zero_iff.mp he_ext.1
    obtain ⟨x₀, hx₀⟩ := exists_ne (0 : E)
    obtain ⟨f₀, hf₀_norm, -⟩ := exists_dual_vector ℝ x₀ (norm_ne_zero_iff.mpr hx₀)
    have hf₀_ne : f₀ ≠ 0 := fun h ↦ by simp [h] at hf₀_norm
    by_contra hne1
    have hlt1 : ‖e‖ < 1 := lt_of_le_of_ne hle1 hne1
    by_cases he0 : e = 0
    · subst he0
      have hseg : (0 : StrongDual ℝ E) ∈ openSegment ℝ f₀ (-f₀) := by
        refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
        module
      have h1 : f₀ ∈ closedBall (0 : StrongDual ℝ E) 1 := by simp [hf₀_norm]
      have h2 : -f₀ ∈ closedBall (0 : StrongDual ℝ E) 1 := by simp [hf₀_norm]
      exact hf₀_ne (he_ext.2 h1 h2 hseg)
    · have hepos : 0 < ‖e‖ := norm_pos_iff.mpr he0
      let y : StrongDual ℝ E := ‖e‖⁻¹ • e
      have hy : y ∈ closedBall (0 : StrongDual ℝ E) 1 := by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hepos),
          inv_mul_cancel₀ hepos.ne']
      have h0 : (0 : StrongDual ℝ E) ∈ closedBall (0 : StrongDual ℝ E) 1 :=
        mem_closedBall_self zero_le_one
      have hseg : e ∈ openSegment ℝ (0 : StrongDual ℝ E) y := by
        refine ⟨1 - ‖e‖, ‖e‖, by linarith, hepos, by ring, ?_⟩
        simp only [smul_zero, zero_add, y, smul_smul, mul_inv_cancel₀ hepos.ne', one_smul]
      exact he0 (he_ext.2 h0 hy hseg).symm
  exact ⟨e, he_ext, hnorm1⟩

private def coneLe (e u v : StrongDual ℝ E) : Prop :=
  ∃ M : ℝ, 0 ≤ M ∧ ‖(v - u) - M • e‖ ≤ M

private lemma coneLe_refl (e u : StrongDual ℝ E) : coneLe e u u :=
  ⟨0, le_rfl, by simp⟩

private lemma coneLe_trans {e u v w : StrongDual ℝ E}
    (h1 : coneLe e u v) (h2 : coneLe e v w) : coneLe e u w := by
  rcases h1 with ⟨M₁, hM₁, hb₁⟩
  rcases h2 with ⟨M₂, hM₂, hb₂⟩
  refine ⟨M₁ + M₂, add_nonneg hM₁ hM₂, ?_⟩
  have heq : (w - u) - (M₁ + M₂) • e = ((w - v) - M₂ • e) + ((v - u) - M₁ • e) := by module
  rw [heq]
  exact (norm_add_le _ _).trans (by linarith)

private lemma coneLe_antisymm {e : StrongDual ℝ E}
    (he_ext : e ∈ (closedBall (0 : StrongDual ℝ E) 1).extremePoints ℝ)
    {u v : StrongDual ℝ E} (h1 : coneLe e u v) (h2 : coneLe e v u) : u = v := by
  rcases h1 with ⟨M₁, hM₁, hb₁⟩
  rcases h2 with ⟨M₂, hM₂, hb₂⟩
  let M : ℝ := max M₁ M₂
  have hMnn : 0 ≤ M := _root_.le_trans hM₁ (le_max_left _ _)
  rcases eq_or_lt_of_le hMnn with hM0 | hMpos
  · have hM₁0 : M₁ = 0 := _root_.le_antisymm ((le_max_left _ _).trans_eq hM0.symm) hM₁
    rw [hM₁0, zero_smul, sub_zero] at hb₁
    exact (sub_eq_zero.mp (norm_le_zero_iff.mp hb₁)).symm
  · have hb₁' : ‖(v - u) - M • e‖ ≤ M := by
      have heq : (v - u) - M • e = ((v - u) - M₁ • e) - (M - M₁) • e := by module
      have he1 : ‖e‖ ≤ 1 := mem_closedBall_zero_iff.mp he_ext.1
      rw [heq]
      calc ‖((v - u) - M₁ • e) - (M - M₁) • e‖
        _ ≤ ‖(v - u) - M₁ • e‖ + ‖(M - M₁) • e‖ := norm_sub_le _ _
        _ ≤ M₁ + (M - M₁) * 1 := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (le_max_left _ _))]
          nlinarith [le_max_left M₁ M₂]
        _ = M := by ring
    have hb₂' : ‖(u - v) - M • e‖ ≤ M := by
      have heq : (u - v) - M • e = ((u - v) - M₂ • e) - (M - M₂) • e := by module
      have he1 : ‖e‖ ≤ 1 := mem_closedBall_zero_iff.mp he_ext.1
      rw [heq]
      calc ‖((u - v) - M₂ • e) - (M - M₂) • e‖
        _ ≤ ‖(u - v) - M₂ • e‖ + ‖(M - M₂) • e‖ := norm_sub_le _ _
        _ ≤ M₂ + (M - M₂) * 1 := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (le_max_right _ _))]
          nlinarith [le_max_right M₁ M₂]
        _ = M := by ring
    let a : StrongDual ℝ E := e - M⁻¹ • (v - u)
    let b : StrongDual ℝ E := e + M⁻¹ • (v - u)
    have hMe : M⁻¹ • M • e = e := by rw [smul_smul, inv_mul_cancel₀ hMpos.ne', one_smul]
    have ha : a ∈ closedBall (0 : StrongDual ℝ E) 1 := by
      rw [mem_closedBall_zero_iff]
      have heq : a = (-M⁻¹) • ((v - u) - M • e) := by
        simp only [a, neg_smul, smul_sub, hMe]; abel
      rw [heq, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (inv_pos.mpr hMpos)]
      exact (mul_le_mul_of_nonneg_left hb₁' (inv_nonneg.mpr hMpos.le)).trans_eq
        (inv_mul_cancel₀ hMpos.ne')
    have hb : b ∈ closedBall (0 : StrongDual ℝ E) 1 := by
      rw [mem_closedBall_zero_iff]
      have heq : b = (-M⁻¹) • ((u - v) - M • e) := by
        simp only [b, neg_smul, smul_sub, hMe]; abel
      rw [heq, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (inv_pos.mpr hMpos)]
      exact (mul_le_mul_of_nonneg_left hb₂' (inv_nonneg.mpr hMpos.le)).trans_eq
        (inv_mul_cancel₀ hMpos.ne')
    have hseg : e ∈ openSegment ℝ a b := by
      refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
      dsimp only [a, b]; module
    have hae : a = e := he_ext.2 ha hb hseg
    have hdiff0 : M⁻¹ • (v - u) = 0 := by simpa only [a, sub_eq_self] using hae
    have hvu0 : v - u = 0 := (smul_eq_zero.mp hdiff0).resolve_left (inv_ne_zero hMpos.ne')
    exact (sub_eq_zero.mp hvu0).symm

private lemma coneLe_add_left {e u v : StrongDual ℝ E} (h : coneLe e u v)
    (w : StrongDual ℝ E) : coneLe e (w + u) (w + v) := by
  simpa only [coneLe, add_sub_add_left_eq_sub] using h

private lemma coneLe_smul {e u v : StrongDual ℝ E} {c : ℝ} (hc : 0 ≤ c) (h : coneLe e u v) :
    coneLe e (c • u) (c • v) := by
  rcases h with ⟨M, hM, hb⟩
  refine ⟨c * M, mul_nonneg hc hM, ?_⟩
  have heq : c • v - c • u - (c * M) • e = c • ((v - u) - M • e) := by module
  rw [heq, norm_smul, Real.norm_eq_abs, abs_of_nonneg hc]
  exact mul_le_mul_of_nonneg_left hb hc

private lemma coneLe_norm_le_iff {e : StrongDual ℝ E}
    (he_ext : e ∈ (closedBall (0 : StrongDual ℝ E) 1).extremePoints ℝ) (he1 : ‖e‖ = 1)
    (h4 : HasFourBallIntersectionProperty (StrongDual ℝ E))
    (u : StrongDual ℝ E) {r : ℝ} (hr : 0 ≤ r) :
    ‖u‖ ≤ r ↔ coneLe e ((-r) • e) u ∧ coneLe e u (r • e) := by
  constructor
  · intro hu
    refine ⟨⟨r, hr, ?_⟩, ⟨r, hr, ?_⟩⟩
    · have heq : u - (-r) • e - r • e = u := by module
      rw [heq]; exact hu
    · have heq : r • e - u - r • e = -u := by module
      rw [heq, norm_neg]; exact hu
  · rintro ⟨hlo, hhi⟩
    rcases eq_or_lt_of_le hr with rfl | hrpos
    · simp only [neg_zero, zero_smul] at hlo hhi
      have hu0 : u = 0 := coneLe_antisymm he_ext hhi hlo
      simp [hu0]
    · suffices hunit : ∀ v : StrongDual ℝ E, coneLe e (-e) v → coneLe e v e → ‖v‖ ≤ 1 by
        have h1 : coneLe e (-e) (r⁻¹ • u) := by
          have := coneLe_smul (inv_nonneg.mpr hrpos.le) hlo
          have heq : r⁻¹ • (-r) • e = -e := by
            rw [smul_smul, mul_neg, inv_mul_cancel₀ hrpos.ne', neg_one_smul]
          rwa [heq] at this
        have h2 : coneLe e (r⁻¹ • u) e := by
          have := coneLe_smul (inv_nonneg.mpr hrpos.le) hhi
          simpa only [smul_smul, inv_mul_cancel₀ hrpos.ne', one_smul] using this
        have h3 := hunit (r⁻¹ • u) h1 h2
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hrpos),
          inv_mul_le_iff₀ hrpos, mul_one] at h3
        exact h3
      intro v ⟨M₁, hM₁, hb₁⟩ ⟨M₂, hM₂, hb₂⟩
      let M : ℝ := max (max M₁ M₂) 1
      have hM1 : 1 ≤ M := le_max_right _ _
      have hMpos : 0 < M := lt_of_lt_of_le zero_lt_one hM1
      have hM₁le : M₁ ≤ M := (le_max_left _ _).trans (le_max_left _ _)
      have hM₂le : M₂ ≤ M := (le_max_right _ _).trans (le_max_left _ _)
      have hdist1 : ‖v - M • e‖ ≤ M + 1 := by
        have heq : v - M • e = ((v - (-e)) - M₁ • e) - (M - M₁ + 1) • e := by module
        rw [heq]
        calc ‖((v - (-e)) - M₁ • e) - (M - M₁ + 1) • e‖
          _ ≤ ‖(v - (-e)) - M₁ • e‖ + ‖(M - M₁ + 1) • e‖ := norm_sub_le _ _
          _ ≤ M₁ + (M - M₁ + 1) * 1 := by
            rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith), he1]
            linarith
          _ = M + 1 := by ring
      have hdist2 : ‖v - (-M • e)‖ ≤ M + 1 := by
        have heq : v - (-M • e) = -((e - v) - M₂ • e) + (M - M₂ + 1) • e := by module
        rw [heq]
        calc ‖-((e - v) - M₂ • e) + (M - M₂ + 1) • e‖
          _ ≤ ‖-((e - v) - M₂ • e)‖ + ‖(M - M₂ + 1) • e‖ := norm_add_le _ _
          _ = ‖(e - v) - M₂ • e‖ + (M - M₂ + 1) * 1 := by
            rw [norm_neg, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith), he1]
          _ ≤ M + 1 := by linarith
      let bx : Fin 4 → StrongDual ℝ E := ![M • e, -M • e, v, v]
      let br : Fin 4 → ℝ := ![M, M, 1, 1]
      have hpair_aux : ∀ a b : StrongDual ℝ E, ∀ ra rb : ℝ, 0 < ra → 0 < rb →
          ‖a - b‖ ≤ ra + rb → (closedBall a ra ∩ closedBall b rb).Nonempty := by
        intro a b ra rb hra hrb hd
        let t : ℝ := ra / (ra + rb)
        refine ⟨(1 - t) • a + t • b, ?_, ?_⟩
        · rw [mem_closedBall, dist_eq_norm]
          have heq : (1 - t) • a + t • b - a = t • (b - a) := by module
          rw [heq, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), norm_sub_rev]
          exact (mul_le_mul_of_nonneg_left hd (by positivity)).trans_eq
            (div_mul_cancel₀ _ (by linarith))
        · rw [mem_closedBall, dist_eq_norm]
          have heq : (1 - t) • a + t • b - b = (1 - t) • (a - b) := by module
          have hsum_ne : ra + rb ≠ 0 := by linarith
          have h1mt : 1 - t = rb / (ra + rb) := by dsimp only [t]; field_simp [hsum_ne]; ring
          rw [heq, norm_smul, Real.norm_eq_abs, h1mt, abs_of_nonneg (by positivity)]
          exact (mul_le_mul_of_nonneg_left hd (by positivity)).trans_eq
            (div_mul_cancel₀ _ (by linarith))
      have h0_in_pos : (0 : StrongDual ℝ E) ∈ closedBall (M • e) M := by
        rw [mem_closedBall, dist_zero_left, norm_smul, Real.norm_eq_abs, abs_of_pos hMpos, he1,
          mul_one]
      have h0_in_neg : (0 : StrongDual ℝ E) ∈ closedBall (-M • e) M := by
        rw [mem_closedBall, dist_zero_left, norm_smul, Real.norm_eq_abs, abs_neg,
          abs_of_pos hMpos, he1, mul_one]
      have hpair4 : ∀ i j : Fin 4, i ≠ j →
          (closedBall (bx i) (br i) ∩ closedBall (bx j) (br j)).Nonempty := by
        intro i j _
        fin_cases i <;> fin_cases j <;> dsimp [bx, br]
        · exact ⟨M • e, mem_closedBall_self hMpos.le, mem_closedBall_self hMpos.le⟩
        · exact ⟨0, h0_in_pos, h0_in_neg⟩
        · exact hpair_aux _ _ _ _ hMpos zero_lt_one (by rw [norm_sub_rev]; exact hdist1)
        · exact hpair_aux _ _ _ _ hMpos zero_lt_one (by rw [norm_sub_rev]; exact hdist1)
        · exact ⟨0, h0_in_neg, h0_in_pos⟩
        · exact ⟨-M • e, mem_closedBall_self hMpos.le, mem_closedBall_self hMpos.le⟩
        · exact hpair_aux _ _ _ _ hMpos zero_lt_one (by rw [norm_sub_rev]; exact hdist2)
        · exact hpair_aux _ _ _ _ hMpos zero_lt_one (by rw [norm_sub_rev]; exact hdist2)
        · exact hpair_aux _ _ _ _ zero_lt_one hMpos (by linarith [hdist1])
        · exact hpair_aux _ _ _ _ zero_lt_one hMpos (by linarith [hdist2])
        · exact ⟨v, mem_closedBall_self zero_le_one, mem_closedBall_self zero_le_one⟩
        · exact ⟨v, mem_closedBall_self zero_le_one, mem_closedBall_self zero_le_one⟩
        · exact hpair_aux _ _ _ _ zero_lt_one hMpos (by linarith [hdist1])
        · exact hpair_aux _ _ _ _ zero_lt_one hMpos (by linarith [hdist2])
        · exact ⟨v, mem_closedBall_self zero_le_one, mem_closedBall_self zero_le_one⟩
        · exact ⟨v, mem_closedBall_self zero_le_one, mem_closedBall_self zero_le_one⟩
      obtain ⟨w, hw⟩ := h4 bx br hpair4
      have hw0 : ‖w - M • e‖ ≤ M := by
        simpa [bx, br, mem_closedBall, dist_eq_norm] using mem_iInter.mp hw 0
      have hw1 : ‖w - (-M • e)‖ ≤ M := by
        simpa [bx, br, mem_closedBall, dist_eq_norm] using mem_iInter.mp hw 1
      have hw2 : ‖w - v‖ ≤ 1 := by
        simpa [bx, br, mem_closedBall, dist_eq_norm] using mem_iInter.mp hw 2
      have hle_0w : coneLe e 0 w := ⟨M, hMpos.le, by simpa using hw0⟩
      have hle_w0 : coneLe e w 0 := ⟨M, hMpos.le, by
        have heq : (0 - w) - M • e = -(w - (-M • e)) := by module
        rw [heq, norm_neg]; exact hw1⟩
      have hw_zero : w = 0 := coneLe_antisymm he_ext hle_w0 hle_0w
      rw [hw_zero, zero_sub, norm_neg] at hw2
      exact hw2

private lemma mem_closedBall_add_iff_coneLe {e : StrongDual ℝ E}
    (he_ext : e ∈ (closedBall (0 : StrongDual ℝ E) 1).extremePoints ℝ) (he1 : ‖e‖ = 1)
    (h4 : HasFourBallIntersectionProperty (StrongDual ℝ E))
    (u w : StrongDual ℝ E) {M : ℝ} (hM : 0 ≤ M) :
    w ∈ closedBall (u + M • e) M ↔ coneLe e u w ∧ coneLe e w (u + (2 * M) • e) := by
  rw [mem_closedBall, dist_eq_norm, coneLe_norm_le_iff he_ext he1 h4 _ hM]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · have := coneLe_add_left h1 (u + M • e)
      have heq1 : (u + M • e) + (-M) • e = u := by module
      have heq2 : (u + M • e) + (w - (u + M • e)) = w := by module
      rwa [heq1, heq2] at this
    · have := coneLe_add_left h2 (u + M • e)
      have heq1 : (u + M • e) + (w - (u + M • e)) = w := by module
      have heq2 : (u + M • e) + M • e = u + (2 * M) • e := by module
      rwa [heq1, heq2] at this
  · rintro ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · have := coneLe_add_left h1 (-(u + M • e))
      have heq1 : -(u + M • e) + u = (-M) • e := by module
      have heq2 : -(u + M • e) + w = w - (u + M • e) := by module
      rwa [heq1, heq2] at this
    · have := coneLe_add_left h2 (-(u + M • e))
      have heq1 : -(u + M • e) + w = w - (u + M • e) := by module
      have heq2 : -(u + M • e) + (u + (2 * M) • e) = M • e := by module
      rwa [heq1, heq2] at this

private lemma mem_closedBall_sub_iff_coneLe {e : StrongDual ℝ E}
    (he_ext : e ∈ (closedBall (0 : StrongDual ℝ E) 1).extremePoints ℝ) (he1 : ‖e‖ = 1)
    (h4 : HasFourBallIntersectionProperty (StrongDual ℝ E))
    (v w : StrongDual ℝ E) {M : ℝ} (hM : 0 ≤ M) :
    w ∈ closedBall (v - M • e) M ↔ coneLe e (v - (2 * M) • e) w ∧ coneLe e w v := by
  have heq : v - M • e = (v - (2 * M) • e) + M • e := by module
  have heq2 : (v - (2 * M) • e) + (2 * M) • e = v := by module
  rw [heq, mem_closedBall_add_iff_coneLe he_ext he1 h4 _ _ hM, heq2]

private lemma coneLe_riesz_interp {e : StrongDual ℝ E}
    (he_ext : e ∈ (closedBall (0 : StrongDual ℝ E) 1).extremePoints ℝ) (he1 : ‖e‖ = 1)
    (h4 : HasFourBallIntersectionProperty (StrongDual ℝ E))
    {u₁ u₂ v₁ v₂ : StrongDual ℝ E}
    (h11 : coneLe e u₁ v₁) (h12 : coneLe e u₁ v₂)
    (h21 : coneLe e u₂ v₁) (h22 : coneLe e u₂ v₂) :
    ∃ z : StrongDual ℝ E,
      coneLe e u₁ z ∧ coneLe e u₂ z ∧ coneLe e z v₁ ∧ coneLe e z v₂ := by
  let M : ℝ := max (max ‖v₁ - u₁‖ ‖v₂ - u₁‖) (max ‖v₁ - u₂‖ ‖v₂ - u₂‖) + 1
  have hMnn : 0 ≤ M := by positivity
  have hle_2M : ∀ a b : StrongDual ℝ E, coneLe e a b → ‖b - a‖ ≤ M →
      coneLe e b (a + (2 * M) • e) ∧ coneLe e (b - (2 * M) • e) a := by
    intro a b hab hnorm
    have hnorm2 : ‖b - a‖ ≤ 2 * M := by linarith
    have hba := ((coneLe_norm_le_iff he_ext he1 h4 (b - a) (by linarith)).mp hnorm2).2
    refine ⟨?_, ?_⟩
    · have := coneLe_add_left hba a
      have heq : a + (b - a) = b := by module
      rwa [heq] at this
    · have := coneLe_add_left hba (a - (2 * M) • e)
      have heq1 : (a - (2 * M) • e) + (b - a) = b - (2 * M) • e := by module
      have heq2 : (a - (2 * M) • e) + (2 * M) • e = a := by module
      rwa [heq1, heq2] at this
  have h11M : ‖v₁ - u₁‖ ≤ M := by
    dsimp only [M]
    linarith [le_max_left (max ‖v₁ - u₁‖ ‖v₂ - u₁‖) (max ‖v₁ - u₂‖ ‖v₂ - u₂‖),
      le_max_left ‖v₁ - u₁‖ ‖v₂ - u₁‖]
  have h12M : ‖v₂ - u₁‖ ≤ M := by
    dsimp only [M]
    linarith [le_max_left (max ‖v₁ - u₁‖ ‖v₂ - u₁‖) (max ‖v₁ - u₂‖ ‖v₂ - u₂‖),
      le_max_right ‖v₁ - u₁‖ ‖v₂ - u₁‖]
  have h21M : ‖v₁ - u₂‖ ≤ M := by
    dsimp only [M]
    linarith [le_max_right (max ‖v₁ - u₁‖ ‖v₂ - u₁‖) (max ‖v₁ - u₂‖ ‖v₂ - u₂‖),
      le_max_left ‖v₁ - u₂‖ ‖v₂ - u₂‖]
  have h22M : ‖v₂ - u₂‖ ≤ M := by
    dsimp only [M]
    linarith [le_max_right (max ‖v₁ - u₁‖ ‖v₂ - u₁‖) (max ‖v₁ - u₂‖ ‖v₂ - u₂‖),
      le_max_right ‖v₁ - u₂‖ ‖v₂ - u₂‖]
  have hm11 := hle_2M u₁ v₁ h11 h11M
  have hm12 := hle_2M u₁ v₂ h12 h12M
  have hm21 := hle_2M u₂ v₁ h21 h21M
  have hm22 := hle_2M u₂ v₂ h22 h22M
  let bx : Fin 4 → StrongDual ℝ E := ![u₁ + M • e, u₂ + M • e, v₁ - M • e, v₂ - M • e]
  let br : Fin 4 → ℝ := fun _ ↦ M
  have hB1 : ∀ w, w ∈ closedBall (bx 0) M ↔ coneLe e u₁ w ∧ coneLe e w (u₁ + (2 * M) • e) :=
    fun w ↦ mem_closedBall_add_iff_coneLe he_ext he1 h4 u₁ w hMnn
  have hB2 : ∀ w, w ∈ closedBall (bx 1) M ↔ coneLe e u₂ w ∧ coneLe e w (u₂ + (2 * M) • e) :=
    fun w ↦ mem_closedBall_add_iff_coneLe he_ext he1 h4 u₂ w hMnn
  have hB3 : ∀ w, w ∈ closedBall (bx 2) M ↔ coneLe e (v₁ - (2 * M) • e) w ∧ coneLe e w v₁ :=
    fun w ↦ mem_closedBall_sub_iff_coneLe he_ext he1 h4 v₁ w hMnn
  have hB4 : ∀ w, w ∈ closedBall (bx 3) M ↔ coneLe e (v₂ - (2 * M) • e) w ∧ coneLe e w v₂ :=
    fun w ↦ mem_closedBall_sub_iff_coneLe he_ext he1 h4 v₂ w hMnn
  have hv1_0 : v₁ ∈ closedBall (bx 0) M := (hB1 v₁).mpr ⟨h11, hm11.1⟩
  have hv1_1 : v₁ ∈ closedBall (bx 1) M := (hB2 v₁).mpr ⟨h21, hm21.1⟩
  have hv1_2 : v₁ ∈ closedBall (bx 2) M :=
    (hB3 v₁).mpr ⟨coneLe_trans hm11.2 h11, coneLe_refl e v₁⟩
  have hv2_0 : v₂ ∈ closedBall (bx 0) M := (hB1 v₂).mpr ⟨h12, hm12.1⟩
  have hv2_1 : v₂ ∈ closedBall (bx 1) M := (hB2 v₂).mpr ⟨h22, hm22.1⟩
  have hv2_3 : v₂ ∈ closedBall (bx 3) M :=
    (hB4 v₂).mpr ⟨coneLe_trans hm12.2 h12, coneLe_refl e v₂⟩
  have hu1_2 : u₁ ∈ closedBall (bx 2) M := (hB3 u₁).mpr ⟨hm11.2, h11⟩
  have hu1_3 : u₁ ∈ closedBall (bx 3) M := (hB4 u₁).mpr ⟨hm12.2, h12⟩
  have hpair4 : ∀ i j : Fin 4, i ≠ j →
      (closedBall (bx i) (br i) ∩ closedBall (bx j) (br j)).Nonempty := by
    intro i j _
    change (closedBall (bx i) M ∩ closedBall (bx j) M).Nonempty
    fin_cases i <;> fin_cases j
    · exact ⟨v₁, hv1_0, hv1_0⟩
    · exact ⟨v₁, hv1_0, hv1_1⟩
    · exact ⟨v₁, hv1_0, hv1_2⟩
    · exact ⟨v₂, hv2_0, hv2_3⟩
    · exact ⟨v₁, hv1_1, hv1_0⟩
    · exact ⟨v₁, hv1_1, hv1_1⟩
    · exact ⟨v₁, hv1_1, hv1_2⟩
    · exact ⟨v₂, hv2_1, hv2_3⟩
    · exact ⟨v₁, hv1_2, hv1_0⟩
    · exact ⟨v₁, hv1_2, hv1_1⟩
    · exact ⟨v₁, hv1_2, hv1_2⟩
    · exact ⟨u₁, hu1_2, hu1_3⟩
    · exact ⟨v₂, hv2_3, hv2_0⟩
    · exact ⟨v₂, hv2_3, hv2_1⟩
    · exact ⟨u₁, hu1_3, hu1_2⟩
    · exact ⟨v₂, hv2_3, hv2_3⟩
  obtain ⟨z, hz⟩ := h4 bx br hpair4
  exact ⟨z, ((hB1 z).mp (mem_iInter.mp hz 0)).1, ((hB2 z).mp (mem_iInter.mp hz 1)).1,
    ((hB3 z).mp (mem_iInter.mp hz 2)).2, ((hB4 z).mp (mem_iInter.mp hz 3)).2⟩

private lemma exists_sup_coneLe {e : StrongDual ℝ E}
    (he_ext : e ∈ (closedBall (0 : StrongDual ℝ E) 1).extremePoints ℝ) (he1 : ‖e‖ = 1)
    (h4 : HasFourBallIntersectionProperty (StrongDual ℝ E))
    (u₁ u₂ : StrongDual ℝ E) :
    ∃ s : StrongDual ℝ E, coneLe e u₁ s ∧ coneLe e u₂ s ∧
      ∀ v, coneLe e u₁ v → coneLe e u₂ v → coneLe e s v := by
  let M : ℝ := max ‖u₁‖ ‖u₂‖ + 1
  have hMnn : 0 ≤ M := by positivity
  have hu1_le : coneLe e u₁ (M • e) :=
    ((coneLe_norm_le_iff he_ext he1 h4 u₁ hMnn).mp
      (by dsimp only [M]; linarith [le_max_left ‖u₁‖ ‖u₂‖])).2
  have hu2_le : coneLe e u₂ (M • e) :=
    ((coneLe_norm_le_iff he_ext he1 h4 u₂ hMnn).mp
      (by dsimp only [M]; linarith [le_max_right ‖u₁‖ ‖u₂‖])).2
  let U := { v : StrongDual ℝ E // coneLe e u₁ v ∧ coneLe e u₂ v ∧ coneLe e v (M • e) }
  have hU_ne : Nonempty U := ⟨⟨M • e, hu1_le, hu2_le, coneLe_refl e _⟩⟩
  let R : ℝ := 3 * M
  have hRnn : 0 ≤ R := by positivity
  have hball_sub : ∀ (a b : StrongDual ℝ E), coneLe e a b →
      coneLe e ((-M) • e) a → coneLe e b (M • e) →
      coneLe e b (a + (2 * R) • e) ∧ coneLe e (b - (2 * R) • e) a := by
    intro a b _ ha hb
    have hnorma : ‖a‖ ≤ M := (coneLe_norm_le_iff he_ext he1 h4 a hMnn).mpr
      ⟨ha, coneLe_trans ‹coneLe e a b› hb⟩
    have hnormb : ‖b‖ ≤ M := (coneLe_norm_le_iff he_ext he1 h4 b hMnn).mpr
      ⟨coneLe_trans ha ‹coneLe e a b›, hb⟩
    have hba_norm : ‖b - a‖ ≤ 2 * R := by
      calc ‖b - a‖
        _ ≤ ‖b‖ + ‖a‖ := norm_sub_le b a
        _ ≤ M + M := add_le_add hnormb hnorma
        _ ≤ 2 * R := by dsimp only [R]; linarith
    have hba := ((coneLe_norm_le_iff he_ext he1 h4 (b - a) (by linarith)).mp hba_norm).2
    refine ⟨?_, ?_⟩
    · have := coneLe_add_left hba a
      have heq : a + (b - a) = b := by module
      rwa [heq] at this
    · have := coneLe_add_left hba (a - (2 * R) • e)
      have heq1 : (a - (2 * R) • e) + (b - a) = b - (2 * R) • e := by module
      have heq2 : (a - (2 * R) • e) + (2 * R) • e = a := by module
      rwa [heq1, heq2] at this
  have hu1_lo : coneLe e ((-M) • e) u₁ :=
    ((coneLe_norm_le_iff he_ext he1 h4 u₁ hMnn).mp
      (by dsimp only [M]; linarith [le_max_left ‖u₁‖ ‖u₂‖])).1
  have hu2_lo : coneLe e ((-M) • e) u₂ :=
    ((coneLe_norm_le_iff he_ext he1 h4 u₂ hMnn).mp
      (by dsimp only [M]; linarith [le_max_right ‖u₁‖ ‖u₂‖])).1
  let K (v : U) : Set (WeakDual ℝ E) :=
    (toStrongDual ⁻¹' closedBall (u₁ + R • e) R) ∩
      (toStrongDual ⁻¹' closedBall (u₂ + R • e) R) ∩
      (toStrongDual ⁻¹' closedBall (v.val - R • e) R)
  have hK_mem : ∀ (v : U) (w : StrongDual ℝ E),
      StrongDual.toWeakDual w ∈ K v ↔ coneLe e u₁ w ∧ coneLe e u₂ w ∧ coneLe e w v.val := by
    intro v w
    change (w ∈ closedBall (u₁ + R • e) R ∧ w ∈ closedBall (u₂ + R • e) R) ∧
      w ∈ closedBall (v.val - R • e) R ↔ _
    simp only [mem_closedBall_add_iff_coneLe he_ext he1 h4 _ _ hRnn,
      mem_closedBall_sub_iff_coneLe he_ext he1 h4 _ _ hRnn]
    constructor
    · rintro ⟨⟨⟨h1, -⟩, ⟨h2, -⟩⟩, ⟨-, h3⟩⟩; exact ⟨h1, h2, h3⟩
    · rintro ⟨h1, h2, h3⟩
      have hwM : coneLe e w (M • e) := coneLe_trans h3 v.property.2.2
      have h1' := (hball_sub u₁ w h1 hu1_lo hwM).1
      have h2' := (hball_sub u₂ w h2 hu2_lo hwM).1
      have h3' := (hball_sub w v.val h3 (coneLe_trans hu1_lo h1) v.property.2.2).2
      exact ⟨⟨⟨h1, h1'⟩, ⟨h2, h2'⟩⟩, ⟨h3', h3⟩⟩
  have hK_closed : ∀ v : U, IsClosed (K v) := fun v ↦
    ((WeakDual.isCompact_closedBall _ R).isClosed.inter
      (WeakDual.isCompact_closedBall _ R).isClosed).inter
      (WeakDual.isCompact_closedBall _ R).isClosed
  have hK_compact : ∀ v : U, IsCompact (K v) := fun v ↦
    (WeakDual.isCompact_closedBall (u₁ + R • e) R).of_isClosed_subset (hK_closed v)
      (inter_subset_left.trans inter_subset_left)
  have hK_ne : ∀ v : U, (K v).Nonempty := fun v ↦
    ⟨StrongDual.toWeakDual v.val,
        (hK_mem v v.val).mpr ⟨v.property.1, v.property.2.1, coneLe_refl e v.val⟩⟩
  have hK_dir : Directed (· ⊇ ·) K := by
    intro v₁ v₂
    obtain ⟨z, hz1, hz2, hzv1, hzv2⟩ :=
      coneLe_riesz_interp he_ext he1 h4 v₁.property.1 v₂.property.1 v₁.property.2.1 v₂.property.2.1
    refine ⟨⟨z, hz1, hz2, coneLe_trans hzv1 v₁.property.2.2⟩, ?_, ?_⟩
    · intro w hw
      have h := (hK_mem ⟨z, hz1, hz2, coneLe_trans hzv1 v₁.property.2.2⟩ (toStrongDual w)).mp hw
      exact (hK_mem v₁ (toStrongDual w)).mpr ⟨h.1, h.2.1, coneLe_trans h.2.2 hzv1⟩
    · intro w hw
      have h := (hK_mem ⟨z, hz1, hz2, coneLe_trans hzv1 v₁.property.2.2⟩ (toStrongDual w)).mp hw
      exact (hK_mem v₂ (toStrongDual w)).mpr ⟨h.1, h.2.1, coneLe_trans h.2.2 hzv2⟩
  obtain ⟨sW, hsW⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    K hK_dir hK_ne hK_compact hK_closed
  let s : StrongDual ℝ E := toStrongDual sW
  have hs_all : ∀ v : U, coneLe e u₁ s ∧ coneLe e u₂ s ∧ coneLe e s v.val := fun v ↦
    (hK_mem v s).mp (mem_iInter.mp hsW v)
  have hs0 := hs_all ⟨M • e, hu1_le, hu2_le, coneLe_refl e _⟩
  refine ⟨s, hs0.1, hs0.2.1, fun v hv1 hv2 ↦ ?_⟩
  obtain ⟨z, hz1, hz2, hzv, hzM⟩ := coneLe_riesz_interp he_ext he1 h4 hv1 hu1_le hv2 hu2_le
  exact coneLe_trans (hs_all ⟨z, hz1, hz2, hzM⟩).2.2 hzv

private lemma exists_sSup_coneLe {e : StrongDual ℝ E}
    (he_ext : e ∈ (closedBall (0 : StrongDual ℝ E) 1).extremePoints ℝ) (he1 : ‖e‖ = 1)
    (h4 : HasFourBallIntersectionProperty (StrongDual ℝ E))
    (sup : StrongDual ℝ E → StrongDual ℝ E → StrongDual ℝ E)
    (hsup_l : ∀ u v, coneLe e u (sup u v))
    (hsup_r : ∀ u v, coneLe e v (sup u v))
    (hsup_le : ∀ {u v w}, coneLe e u w → coneLe e v w → coneLe e (sup u v) w)
    (inf : StrongDual ℝ E → StrongDual ℝ E → StrongDual ℝ E)
    (hinf_l : ∀ u v, coneLe e (inf u v) u)
    (hinf_r : ∀ u v, coneLe e (inf u v) v)
    (hle_inf : ∀ {u v w}, coneLe e w u → coneLe e w v → coneLe e w (inf u v))
    {A : Set (StrongDual ℝ E)} {a₀ u₀ : StrongDual ℝ E}
    (ha₀ : a₀ ∈ A) (hu₀ : ∀ a ∈ A, coneLe e a u₀) :
    ∃ s : StrongDual ℝ E, (∀ a ∈ A, coneLe e a s) ∧
      ∀ v, (∀ a ∈ A, coneLe e a v) → coneLe e s v := by
  let M : ℝ := max ‖a₀‖ ‖u₀‖ + 1
  have hMnn : 0 ≤ M := by positivity
  let R : ℝ := 3 * M
  have hRnn : 0 ≤ R := by positivity
  have ha0_lo : coneLe e ((-M) • e) a₀ :=
    ((coneLe_norm_le_iff he_ext he1 h4 a₀ hMnn).mp
      (by dsimp only [M]; linarith [le_max_left ‖a₀‖ ‖u₀‖])).1
  have hu0_hi : coneLe e u₀ (M • e) :=
    ((coneLe_norm_le_iff he_ext he1 h4 u₀ hMnn).mp
      (by dsimp only [M]; linarith [le_max_right ‖a₀‖ ‖u₀‖])).2
  have hball_sub : ∀ (a b : StrongDual ℝ E), coneLe e a b →
      coneLe e ((-M) • e) a → coneLe e b (M • e) →
      coneLe e b (a + (2 * R) • e) ∧ coneLe e (b - (2 * R) • e) a := by
    intro a b hab ha hb
    have hnorma : ‖a‖ ≤ M := (coneLe_norm_le_iff he_ext he1 h4 a hMnn).mpr ⟨ha, coneLe_trans hab hb⟩
    have hnormb : ‖b‖ ≤ M := (coneLe_norm_le_iff he_ext he1 h4 b hMnn).mpr ⟨coneLe_trans ha hab, hb⟩
    have hba_norm : ‖b - a‖ ≤ 2 * R := by
      calc ‖b - a‖ ≤ ‖b‖ + ‖a‖ := norm_sub_le b a
        _ ≤ M + M := add_le_add hnormb hnorma
        _ ≤ 2 * R := by dsimp only [R]; linarith
    have hba := ((coneLe_norm_le_iff he_ext he1 h4 (b - a) (by linarith)).mp hba_norm).2
    refine ⟨?_, ?_⟩
    · have := coneLe_add_left hba a
      have heq : a + (b - a) = b := by module
      rwa [heq] at this
    · have := coneLe_add_left hba (a - (2 * R) • e)
      have heq1 : (a - (2 * R) • e) + (b - a) = b - (2 * R) • e := by module
      have heq2 : (a - (2 * R) • e) + (2 * R) • e = a := by module
      rwa [heq1, heq2] at this
  let Idx := { p : StrongDual ℝ E × StrongDual ℝ E //
    coneLe e a₀ p.1 ∧ (∀ v, (∀ a ∈ A, coneLe e a v) → coneLe e p.1 v) ∧
    (∀ a ∈ A, coneLe e a p.2) ∧ coneLe e p.2 u₀ }
  have hIdx_ne : Nonempty Idx :=
    ⟨⟨(a₀, u₀), coneLe_refl e a₀, fun _ hv ↦ hv a₀ ha₀, hu₀, coneLe_refl e u₀⟩⟩
  let K (p : Idx) : Set (WeakDual ℝ E) :=
    (toStrongDual ⁻¹' closedBall (p.val.1 + R • e) R) ∩
      (toStrongDual ⁻¹' closedBall (p.val.2 - R • e) R)
  have hK_mem : ∀ (p : Idx) (w : StrongDual ℝ E),
      StrongDual.toWeakDual w ∈ K p ↔ coneLe e p.val.1 w ∧ coneLe e w p.val.2 := by
    intro p w
    change w ∈ closedBall (p.val.1 + R • e) R ∧ w ∈ closedBall (p.val.2 - R • e) R ↔ _
    simp only [mem_closedBall_add_iff_coneLe he_ext he1 h4 _ _ hRnn,
      mem_closedBall_sub_iff_coneLe he_ext he1 h4 _ _ hRnn]
    constructor
    · rintro ⟨⟨h1, -⟩, ⟨-, h2⟩⟩; exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩
      have hp1_lo : coneLe e ((-M) • e) p.val.1 := coneLe_trans ha0_lo p.property.1
      have hp2_hi : coneLe e p.val.2 (M • e) := coneLe_trans p.property.2.2.2 hu0_hi
      have hw_hi : coneLe e w (M • e) := coneLe_trans h2 hp2_hi
      have hw_lo : coneLe e ((-M) • e) w := coneLe_trans hp1_lo h1
      exact ⟨⟨h1, (hball_sub p.val.1 w h1 hp1_lo hw_hi).1⟩,
        ⟨(hball_sub w p.val.2 h2 hw_lo hp2_hi).2, h2⟩⟩
  have hK_closed : ∀ p : Idx, IsClosed (K p) := fun p ↦
    (WeakDual.isCompact_closedBall _ R).isClosed.inter (WeakDual.isCompact_closedBall _ R).isClosed
  have hK_compact : ∀ p : Idx, IsCompact (K p) := fun p ↦
    (WeakDual.isCompact_closedBall _ R).of_isClosed_subset (hK_closed p) inter_subset_left
  have hK_ne : ∀ p : Idx, (K p).Nonempty := fun p ↦
    ⟨StrongDual.toWeakDual p.val.1,
      (hK_mem p p.val.1).mpr ⟨coneLe_refl e _, p.property.2.1 p.val.2 p.property.2.2.1⟩⟩
  have hK_dir : Directed (· ⊇ ·) K := by
    intro p₁ p₂
    let p : Idx := ⟨(sup p₁.val.1 p₂.val.1, inf p₁.val.2 p₂.val.2),
      coneLe_trans p₁.property.1 (hsup_l _ _),
      fun v hv ↦ hsup_le (p₁.property.2.1 v hv) (p₂.property.2.1 v hv),
      fun a ha ↦ hle_inf (p₁.property.2.2.1 a ha) (p₂.property.2.2.1 a ha),
      coneLe_trans (hinf_l _ _) p₁.property.2.2.2⟩
    refine ⟨p, ?_, ?_⟩
    · intro w hw
      have h := (hK_mem p (toStrongDual w)).mp hw
      exact (hK_mem p₁ (toStrongDual w)).mpr
        ⟨coneLe_trans (hsup_l _ _) h.1, coneLe_trans h.2 (hinf_l _ _)⟩
    · intro w hw
      have h := (hK_mem p (toStrongDual w)).mp hw
      exact (hK_mem p₂ (toStrongDual w)).mpr
        ⟨coneLe_trans (hsup_r _ _) h.1, coneLe_trans h.2 (hinf_r _ _)⟩
  obtain ⟨sW, hsW⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    K hK_dir hK_ne hK_compact hK_closed
  let s : StrongDual ℝ E := toStrongDual sW
  have hs_all : ∀ p : Idx, coneLe e p.val.1 s ∧ coneLe e s p.val.2 := fun p ↦
    (hK_mem p s).mp (mem_iInter.mp hsW p)
  refine ⟨s, ?_, ?_⟩
  · intro a ha
    let p : Idx := ⟨(sup a₀ a, u₀), hsup_l _ _,
      fun v hv ↦ hsup_le (hv a₀ ha₀) (hv a ha), hu₀, coneLe_refl e u₀⟩
    exact coneLe_trans (hsup_r a₀ a) (hs_all p).1
  · intro v hv
    let p : Idx := ⟨(a₀, inf v u₀), coneLe_refl e a₀,
      fun w hw ↦ hw a₀ ha₀, fun a ha ↦ hle_inf (hv a ha) (hu₀ a ha), hinf_r v u₀⟩
    exact coneLe_trans (hs_all p).2 (hinf_l v u₀)

end InternalHelpers

/-- Constructs the Dedekind-complete AM-space structure on `StrongDual ℝ E` from the exact
4-ball intersection property and nontriviality of `E`. -/
noncomputable def ofHasFourBall {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Nontrivial E] (h4 : HasFourBallIntersectionProperty (StrongDual ℝ E)) :
    DualAMSpace E := by
  let W := StrongDual ℝ E
  let e : W := Classical.choose (exists_extreme_unit (E := E))
  have he_spec := Classical.choose_spec (exists_extreme_unit (E := E))
  have he_ext : e ∈ (closedBall (0 : W) 1).extremePoints ℝ := he_spec.1
  have he1 : ‖e‖ = 1 := he_spec.2
  let leW : W → W → Prop := coneLe e
  have hrefl : ∀ u, leW u u := coneLe_refl e
  have htrans : ∀ {u v w}, leW u v → leW v w → leW u w := coneLe_trans
  have hanti : ∀ {u v}, leW u v → leW v u → u = v := coneLe_antisymm he_ext
  have haddL : ∀ {u v}, leW u v → ∀ w, leW (w + u) (w + v) := coneLe_add_left
  have hsmul : ∀ {c : ℝ} {u v}, 0 ≤ c → leW u v → leW (c • u) (c • v) := coneLe_smul
  have hnorm_iff : ∀ (u : W) {r : ℝ}, 0 ≤ r →
      (‖u‖ ≤ r ↔ leW ((-r) • e) u ∧ leW u (r • e)) := coneLe_norm_le_iff he_ext he1 h4
  have hneg : ∀ {u v}, leW u v → leW (-v) (-u) := fun {u v} h ↦ by
    have := haddL h (-(u + v))
    have h1 : -(u + v) + u = -v := by module
    have h2 : -(u + v) + v = -u := by module
    rwa [h1, h2] at this
  let supW (u v : W) : W := Classical.choose (exists_sup_coneLe he_ext he1 h4 u v)
  have hsup_l : ∀ u v, leW u (supW u v) := fun u v ↦
    (Classical.choose_spec (exists_sup_coneLe he_ext he1 h4 u v)).1
  have hsup_r : ∀ u v, leW v (supW u v) := fun u v ↦
    (Classical.choose_spec (exists_sup_coneLe he_ext he1 h4 u v)).2.1
  have hsup_le : ∀ {u v w}, leW u w → leW v w → leW (supW u v) w := fun {u v w} h1 h2 ↦
    (Classical.choose_spec (exists_sup_coneLe he_ext he1 h4 u v)).2.2 w h1 h2
  let infW (u v : W) : W := -supW (-u) (-v)
  have hinf_l : ∀ u v, leW (infW u v) u := fun u v ↦ by
    simpa only [infW, neg_neg] using hneg (hsup_l (-u) (-v))
  have hinf_r : ∀ u v, leW (infW u v) v := fun u v ↦ by
    simpa only [infW, neg_neg] using hneg (hsup_r (-u) (-v))
  have hle_inf : ∀ {u v w}, leW w u → leW w v → leW w (infW u v) := fun {u v w} h1 h2 ↦ by
    simpa only [infW, neg_neg] using hneg (hsup_le (hneg h1) (hneg h2))
  exact
    { unit := e
      norm_unit := he1
      leRel := { p : W × W | leW p.1 p.2 }
      le_refl' := hrefl
      le_trans' := htrans
      le_antisymm' := hanti
      le_add_left' := haddL
      le_smul' := hsmul
      norm_le_iff' := hnorm_iff
      sup := supW
      le_sup_left' := hsup_l
      le_sup_right' := hsup_r
      sup_le' := hsup_le
      inf := infW
      inf_le_left' := hinf_l
      inf_le_right' := hinf_r
      le_inf' := hle_inf
      exists_sSup' := fun ha₀ hu₀ ↦
        exists_sSup_coneLe he_ext he1 h4 supW hsup_l hsup_r hsup_le
          infW hinf_l hinf_r hle_inf ha₀ hu₀ }

end DualAMSpace

end DualAMSpaceConstruction

end PaperLib.Analysis.Normed.L1Predual
