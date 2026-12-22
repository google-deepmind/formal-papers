/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Normed.Mankiewicz
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Expand-Contract Plasticity of Metric Spaces, Balls, and Spheres

This module develops the metric and normed-space theory of expand-contract plasticity: a
pseudometric space `M` is expand-contract plastic (`Metric.IsExpandContractPlastic M`) if every
bijective non-expansive (`1`-Lipschitz) self-map `F : M → M` is an isometry. We establish the
equivalence with non-contractive (`1`-anti-Lipschitz) bijection rigidity, upgrade to surjective
isometries, isometric invariance, the Freudenthal--Hurewicz (1936) theorems for surjective
non-expansive and arbitrary non-contractive self-maps of totally bounded spaces, the
Naimpally--Piotrowski--Wingler (2006) plasticity theorem for totally bounded, compact, and finite
spaces, plasticity of closed balls and spheres in proper spaces and finite-dimensional real normed
spaces, unique real-linear isometric extension for bijective non-expansive self-maps of centered
closed balls in finite dimension via Mankiewicz's theorem, the canonical open Banach-space
plasticity and Tingley conjectures with their conditional linear-rigidity consequences, and concrete
positive and sharpness witnesses.

## Main declarations

* `Metric.IsExpandContractPlastic`, `Metric.isExpandContractPlastic_def`,
  `Metric.isExpandContractPlastic_iff`, `Metric.isExpandContractPlastic_iff_dist`,
  `Metric.isExpandContractPlastic_iff_antilipschitzWith_one`,
  `Metric.isExpandContractPlastic_iff_le_dist`: expand-contract plasticity of pseudometric spaces
  and equivalent non-expansive and non-contractive formulations.
* `Metric.IsExpandContractPlastic.isometry`,
  `Metric.IsExpandContractPlastic.isometry_of_antilipschitzWith_one`,
  `Metric.IsExpandContractPlastic.isometryEquivOfBijective`,
  `Metric.IsExpandContractPlastic.isometryEquivOfBijective_apply`,
  `Metric.IsExpandContractPlastic.isometryEquivOfBijective_symm_apply`,
  `Metric.IsExpandContractPlastic.isometryEquivOfBijectiveAntilipschitz`,
  `Metric.IsExpandContractPlastic.isometryEquivOfBijectiveAntilipschitz_apply`,
  `Metric.IsExpandContractPlastic.isometryEquivOfBijectiveAntilipschitz_symm_apply`: upgrade of
  bijective `1`-Lipschitz and `1`-anti-Lipschitz maps on plastic spaces to `M ≃ᵢ M`.
* `IsometryEquiv.isExpandContractPlastic_iff`, `Metric.IsExpandContractPlastic.of_isometryEquiv`,
  `Metric.isExpandContractPlastic_of_subsingleton`: isometric invariance and subsingleton
  plasticity.
* `Metric.isometry_of_surjective_lipschitzWith_one_of_totallyBounded`,
  `Metric.isometry_of_antilipschitzWith_one_of_totallyBounded`: the Freudenthal--Hurewicz theorems
  on totally bounded pseudometric spaces.
* `Metric.isExpandContractPlastic_of_totallyBounded`,
  `Metric.isExpandContractPlastic_of_compactSpace`, `Metric.isExpandContractPlastic_of_finite`,
  `Metric.isExpandContractPlastic_closedBall_of_properSpace`,
  `Metric.isExpandContractPlastic_sphere_of_properSpace`: plasticity of totally bounded, compact,
  and finite spaces, and of closed balls and spheres in proper spaces.
* `NormedSpace.isExpandContractPlastic_closedBall_of_finiteDimensional`,
  `NormedSpace.isExpandContractPlastic_closedUnitBall_of_finiteDimensional`,
  `NormedSpace.isExpandContractPlastic_sphere_of_finiteDimensional`,
  `NormedSpace.isExpandContractPlastic_unitSphere_of_finiteDimensional`,
  `NormedSpace.existsUnique_linearIsometryEquiv_of_closedBall_bijective_lipschitzWith_one`,
  `NormedSpace.existsUnique_linearIsometryEquiv_of_closedUnitBall_bijective_lipschitzWith_one`:
  plasticity and unique real-linear isometric extension in finite-dimensional real normed spaces.
* `NormedSpace.UnitBallPlasticityConjecture`,
  `NormedSpace.UnitBallPlasticityConjecture.existsUnique_linearIsometryEquiv`,
  `NormedSpace.TingleyProblem`, `NormedSpace.tingleyProblem_of_forall_hasMazurUlamProperty`,
  `NormedSpace.TingleyProblem.existsUnique_linearIsometryEquiv`,
  `NormedSpace.UnitSpherePlasticityConjecture`,
  `NormedSpace.UnitSpherePlasticityConjecture.existsUnique_linearIsometryEquiv_of_tingleyProblem`:
  canonical open Banach-space conjectures and conditional linear-isometry extension theorems.
* `Metric.isExpandContractPlastic_Icc_real`,
  `NormedSpace.isExpandContractPlastic_closedUnitBall_fin_two`,
  `NormedSpace.isExpandContractPlastic_unitSphere_fin_two`,
  `Metric.not_isExpandContractPlastic_real`, `Metric.not_isExpandContractPlastic_Ici_zero`,
  `Metric.exists_injective_lipschitzWith_one_not_isometry_Icc_zero_one`,
  `Metric.exists_bijective_continuous_not_isometry_Icc_zero_one`: concrete non-vacuity and
  hypothesis-sharpness witnesses.

## References

* Olesia Zavarzina, *Plasticity of the unit sphere of the space $c_0$*, arXiv:2610.27855 (2026)
  (source licensed under CC BY 4.0).
-/

public section

open Set Function

/-! ### Expand-Contract Plasticity of Pseudometric Spaces -/

namespace Metric

/-- A pseudometric space `M` is **expand-contract plastic** (or simply **plastic**) if every
bijective `1`-Lipschitz (non-expansive) map `F : M → M` is an isometry. -/
def IsExpandContractPlastic (M : Type*) [PseudoMetricSpace M] : Prop :=
  ∀ F : M → M, Bijective F → LipschitzWith 1 F → Isometry F

/-- Definitional characterization of `Metric.IsExpandContractPlastic`. -/
theorem isExpandContractPlastic_def (M : Type*) [PseudoMetricSpace M] :
    IsExpandContractPlastic M ↔ ∀ F : M → M, Bijective F → LipschitzWith 1 F → Isometry F :=
  Iff.rfl

section Defs

variable {M N : Type*} [PseudoMetricSpace M] [PseudoMetricSpace N]

/-- Unfolding characterization of `Metric.IsExpandContractPlastic`. -/
theorem isExpandContractPlastic_iff :
    IsExpandContractPlastic M ↔ ∀ F : M → M, Bijective F → LipschitzWith 1 F → Isometry F :=
  Iff.rfl

/-- Characterization of `Metric.IsExpandContractPlastic` directly in terms of pairwise `dist`
inequalities. -/
theorem isExpandContractPlastic_iff_dist :
    IsExpandContractPlastic M ↔
      ∀ F : M → M, Bijective F →
        (∀ x y, dist (F x) (F y) ≤ dist x y) → ∀ x y, dist (F x) (F y) = dist x y := by
  rw [isExpandContractPlastic_iff]
  constructor
  · intro h F hbij hdist x y
    have hlip : LipschitzWith 1 F :=
      LipschitzWith.of_dist_le_mul fun a b ↦ by
        simpa only [NNReal.coe_one, one_mul] using hdist a b
    exact (h F hbij hlip).dist_eq x y
  · intro h F hbij hlip
    refine Isometry.of_dist_eq (h F hbij fun x y ↦ ?_)
    simpa only [NNReal.coe_one, one_mul] using hlip.dist_le_mul x y

private lemma antilipschitzWith_one_symm_of_lipschitzWith_one {F : M → N} (hbij : Bijective F)
    (hlip : LipschitzWith 1 F) : AntilipschitzWith 1 (Equiv.ofBijective F hbij).symm := by
  refine AntilipschitzWith.of_le_mul_dist fun u v ↦ ?_
  let e : M ≃ N := Equiv.ofBijective F hbij
  have h := hlip.dist_le_mul (e.symm u) (e.symm v)
  simpa only [e, NNReal.coe_one, one_mul, Equiv.ofBijective_apply_symm_apply] using h

private lemma lipschitzWith_one_symm_of_antilipschitzWith_one {G : M → N} (hbij : Bijective G)
    (hanti : AntilipschitzWith 1 G) : LipschitzWith 1 (Equiv.ofBijective G hbij).symm := by
  refine LipschitzWith.of_dist_le_mul fun u v ↦ ?_
  let e : M ≃ N := Equiv.ofBijective G hbij
  have h := hanti.le_mul_dist (e.symm u) (e.symm v)
  simpa only [e, NNReal.coe_one, one_mul, Equiv.ofBijective_apply_symm_apply] using h

/-- Equivalence between `Metric.IsExpandContractPlastic` and rigidity of bijective
`1`-anti-Lipschitz (non-contractive) self-maps. -/
theorem isExpandContractPlastic_iff_antilipschitzWith_one :
    IsExpandContractPlastic M ↔
      ∀ G : M → M, Bijective G → AntilipschitzWith 1 G → Isometry G := by
  rw [isExpandContractPlastic_iff]
  constructor
  · intro h G hbij hanti
    let e : M ≃ M := Equiv.ofBijective G hbij
    have hiso_symm : Isometry e.symm :=
      h e.symm e.symm.bijective (lipschitzWith_one_symm_of_antilipschitzWith_one hbij hanti)
    refine Isometry.of_dist_eq fun x y ↦ ?_
    have hd := hiso_symm.dist_eq (G x) (G y)
    simpa only [e, Equiv.ofBijective_symm_apply_apply] using hd.symm
  · intro h F hbij hlip
    let e : M ≃ M := Equiv.ofBijective F hbij
    have hiso_symm : Isometry e.symm :=
      h e.symm e.symm.bijective (antilipschitzWith_one_symm_of_lipschitzWith_one hbij hlip)
    refine Isometry.of_dist_eq fun x y ↦ ?_
    have hd := hiso_symm.dist_eq (F x) (F y)
    simpa only [e, Equiv.ofBijective_symm_apply_apply] using hd.symm

/-- Characterization of `Metric.IsExpandContractPlastic` via pairwise non-contractive `dist`
inequalities. -/
theorem isExpandContractPlastic_iff_le_dist :
    IsExpandContractPlastic M ↔
      ∀ G : M → M, Bijective G →
        (∀ x y, dist x y ≤ dist (G x) (G y)) → ∀ x y, dist (G x) (G y) = dist x y := by
  rw [isExpandContractPlastic_iff_antilipschitzWith_one]
  constructor
  · intro h G hbij hdist x y
    have hanti : AntilipschitzWith 1 G :=
      AntilipschitzWith.of_le_mul_dist fun a b ↦ by
        simpa only [NNReal.coe_one, one_mul] using hdist a b
    exact (h G hbij hanti).dist_eq x y
  · intro h G hbij hanti
    refine Isometry.of_dist_eq (h G hbij fun x y ↦ ?_)
    simpa only [NNReal.coe_one, one_mul] using hanti.le_mul_dist x y

/-- On an expand-contract plastic pseudometric space, every bijective `1`-Lipschitz self-map is an
isometry. -/
theorem IsExpandContractPlastic.isometry (hM : IsExpandContractPlastic M) {F : M → M}
    (hbij : Bijective F) (hlip : LipschitzWith 1 F) : Isometry F :=
  hM F hbij hlip

/-- On an expand-contract plastic pseudometric space, every bijective `1`-anti-Lipschitz self-map
is an isometry. -/
theorem IsExpandContractPlastic.isometry_of_antilipschitzWith_one
    (hM : IsExpandContractPlastic M) {G : M → M} (hbij : Bijective G)
    (hanti : AntilipschitzWith 1 G) : Isometry G :=
  isExpandContractPlastic_iff_antilipschitzWith_one.mp hM G hbij hanti

/-- Canonical upgrade of a bijective `1`-Lipschitz self-map on an expand-contract plastic space `M`
to a surjective isometry `M ≃ᵢ M`. -/
noncomputable def IsExpandContractPlastic.isometryEquivOfBijective
    (hM : IsExpandContractPlastic M) {F : M → M} (hbij : Bijective F)
    (hlip : LipschitzWith 1 F) : M ≃ᵢ M where
  toEquiv := Equiv.ofBijective F hbij
  isometry_toFun := hM.isometry hbij hlip

@[simp]
theorem IsExpandContractPlastic.isometryEquivOfBijective_apply
    (hM : IsExpandContractPlastic M) {F : M → M} (hbij : Bijective F)
    (hlip : LipschitzWith 1 F) (x : M) :
    hM.isometryEquivOfBijective hbij hlip x = F x := by
  rfl

@[simp]
theorem IsExpandContractPlastic.isometryEquivOfBijective_symm_apply
    (hM : IsExpandContractPlastic M) {F : M → M} (hbij : Bijective F)
    (hlip : LipschitzWith 1 F) (x : M) :
    (hM.isometryEquivOfBijective hbij hlip).symm (F x) = x :=
  (hM.isometryEquivOfBijective hbij hlip).symm_apply_apply x

/-- Canonical upgrade of a bijective `1`-anti-Lipschitz self-map on an expand-contract plastic
space `M` to a surjective isometry `M ≃ᵢ M`. -/
noncomputable def IsExpandContractPlastic.isometryEquivOfBijectiveAntilipschitz
    (hM : IsExpandContractPlastic M) {G : M → M} (hbij : Bijective G)
    (hanti : AntilipschitzWith 1 G) : M ≃ᵢ M where
  toEquiv := Equiv.ofBijective G hbij
  isometry_toFun := hM.isometry_of_antilipschitzWith_one hbij hanti

@[simp]
theorem IsExpandContractPlastic.isometryEquivOfBijectiveAntilipschitz_apply
    (hM : IsExpandContractPlastic M) {G : M → M} (hbij : Bijective G)
    (hanti : AntilipschitzWith 1 G) (x : M) :
    hM.isometryEquivOfBijectiveAntilipschitz hbij hanti x = G x := by
  rfl

@[simp]
theorem IsExpandContractPlastic.isometryEquivOfBijectiveAntilipschitz_symm_apply
    (hM : IsExpandContractPlastic M) {G : M → M} (hbij : Bijective G)
    (hanti : AntilipschitzWith 1 G) (x : M) :
    (hM.isometryEquivOfBijectiveAntilipschitz hbij hanti).symm (G x) = x :=
  (hM.isometryEquivOfBijectiveAntilipschitz hbij hanti).symm_apply_apply x

/-- Expand-contract plasticity transfers along surjective isometries. -/
theorem IsExpandContractPlastic.of_isometryEquiv (hM : IsExpandContractPlastic M)
    (e : M ≃ᵢ N) : IsExpandContractPlastic N := by
  rw [isExpandContractPlastic_iff_dist] at hM ⊢
  intro F hbij hdist u v
  let F' : M → M := fun x ↦ e.symm (F (e x))
  have hbij' : Bijective F' := e.symm.bijective.comp (hbij.comp e.bijective)
  have hdist' : ∀ x y, dist (F' x) (F' y) ≤ dist x y := fun x y ↦ by
    calc
      dist (F' x) (F' y) = dist (F (e x)) (F (e y)) := e.symm.dist_eq _ _
      _ ≤ dist (e x) (e y) := hdist (e x) (e y)
      _ = dist x y := e.dist_eq x y
  have hiso' := hM F' hbij' hdist' (e.symm u) (e.symm v)
  calc
    dist (F u) (F v) = dist (F (e (e.symm u))) (F (e (e.symm v))) := by
      simp only [e.apply_symm_apply]
    _ = dist (F' (e.symm u)) (F' (e.symm v)) := (e.symm.dist_eq _ _).symm
    _ = dist (e.symm u) (e.symm v) := hiso'
    _ = dist u v := e.symm.dist_eq u v

end Defs

end Metric

/-- Expand-contract plasticity is invariant under surjective isometries. -/
theorem IsometryEquiv.isExpandContractPlastic_iff {M N : Type*} [PseudoMetricSpace M]
    [PseudoMetricSpace N] (e : M ≃ᵢ N) :
    Metric.IsExpandContractPlastic M ↔ Metric.IsExpandContractPlastic N :=
  ⟨fun h ↦ h.of_isometryEquiv e, fun h ↦ h.of_isometryEquiv e.symm⟩

namespace Metric

/-- Every subsingleton pseudometric space is expand-contract plastic. -/
theorem isExpandContractPlastic_of_subsingleton {M : Type*} [PseudoMetricSpace M] [Subsingleton M] :
    IsExpandContractPlastic M := by
  rw [isExpandContractPlastic_iff_dist]
  intro F _ _ x y
  rw [Subsingleton.elim x y, dist_self, dist_self]

/-! ### The Freudenthal--Hurewicz Theorems and Plasticity of Totally Bounded Spaces -/

private lemma iterate_rightInverse {α : Type*} {F g : α → α} (hfg : RightInverse g F) :
    ∀ k : ℕ, ∀ x : α, F^[k] (g^[k] x) = x
  | 0, _ => rfl
  | k + 1, x => by
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply', hfg (g^[k] x)]
    exact iterate_rightInverse hfg k x

section TotallyBounded

variable {M : Type*} [PseudoMetricSpace M]

private lemma totallyBounded_prod_univ (htb : TotallyBounded (univ : Set M)) :
    TotallyBounded (univ : Set (M × M)) := by
  refine totallyBounded_iff.mpr fun ε hε ↦ ?_
  obtain ⟨t, hfin, hcov⟩ := totallyBounded_iff.mp htb ε hε
  refine ⟨t ×ˢ t, hfin.prod hfin, fun p _ ↦ ?_⟩
  obtain ⟨y₁, hy₁t, hy₁b⟩ := mem_iUnion₂.mp (hcov (mem_univ p.1))
  obtain ⟨y₂, hy₂t, hy₂b⟩ := mem_iUnion₂.mp (hcov (mem_univ p.2))
  refine mem_iUnion₂.mpr ⟨(y₁, y₂), ⟨hy₁t, hy₂t⟩, ?_⟩
  rw [mem_ball, Prod.dist_eq]
  exact max_lt (mem_ball.mp hy₁b) (mem_ball.mp hy₂b)

/-- Quantitative sequence recurrence in a totally bounded pseudometric space: every sequence
`z : ℕ → Z` admits indices `m < n` at distance strictly less than any prescribed `η > 0`. -/
private lemma exists_lt_dist_lt_of_totallyBounded {Z : Type*} [PseudoMetricSpace Z]
    (htb : TotallyBounded (univ : Set Z)) (z : ℕ → Z) {η : ℝ} (hη : 0 < η) :
    ∃ m n : ℕ, m < n ∧ dist (z m) (z n) < η := by
  obtain ⟨t, hfin, hcov⟩ := totallyBounded_iff.mp htb (η / 2) (half_pos hη)
  have hmem : ∀ k : ℕ, ∃ y : t, z k ∈ ball (y : Z) (η / 2) := fun k ↦ by
    obtain ⟨y, hyt, hyb⟩ := mem_iUnion₂.mp (hcov (mem_univ (z k)))
    exact ⟨⟨y, hyt⟩, hyb⟩
  choose c hc using hmem
  have : Finite t := hfin.to_subtype
  obtain ⟨i, j, hij, hcij⟩ := Finite.exists_ne_map_eq_of_infinite c
  have hdist : ∀ a b : ℕ, c a = c b → dist (z a) (z b) < η := fun a b hab ↦ by
    have ha : dist (z a) (c a : Z) < η / 2 := mem_ball.mp (hc a)
    have hb : dist (z b) (c a : Z) < η / 2 := hab ▸ mem_ball.mp (hc b)
    calc
      dist (z a) (z b) ≤ dist (z a) (c a : Z) + dist (c a : Z) (z b) := dist_triangle _ _ _
      _ = dist (z a) (c a : Z) + dist (z b) (c a : Z) := by rw [dist_comm (c a : Z) (z b)]
      _ < η / 2 + η / 2 := add_lt_add ha hb
      _ = η := add_halves η
  rcases hij.lt_or_gt with hlt | hgt
  · exact ⟨i, j, hlt, hdist i j hcij⟩
  · exact ⟨j, i, hgt, hdist j i hcij.symm⟩

private lemma iterate_lipschitzWith_one {F : M → M} (hlip : LipschitzWith 1 F) :
    ∀ k : ℕ, ∀ x y : M, dist (F^[k] x) (F^[k] y) ≤ dist x y
  | 0, _, _ => le_rfl
  | k + 1, x, y => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    have hstep : dist (F (F^[k] x)) (F (F^[k] y)) ≤ dist (F^[k] x) (F^[k] y) := by
      simpa only [NNReal.coe_one, one_mul] using hlip.dist_le_mul (F^[k] x) (F^[k] y)
    exact hstep.trans (iterate_lipschitzWith_one hlip k x y)

private lemma iterate_antilipschitzWith_one {G : M → M} (hanti : AntilipschitzWith 1 G) :
    ∀ k : ℕ, ∀ x y : M, dist x y ≤ dist (G^[k] x) (G^[k] y)
  | 0, _, _ => le_rfl
  | k + 1, x, y => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    have hstep : dist (G^[k] x) (G^[k] y) ≤ dist (G (G^[k] x)) (G (G^[k] y)) := by
      simpa only [NNReal.coe_one, one_mul] using hanti.le_mul_dist (G^[k] x) (G^[k] y)
    exact (iterate_antilipschitzWith_one hanti k x y).trans hstep

/-- **Freudenthal--Hurewicz Theorem** (surjective non-expansive form, 1936): on any totally bounded
pseudometric space `M`, every surjective `1`-Lipschitz self-map `F : M → M` is an isometry. -/
theorem isometry_of_surjective_lipschitzWith_one_of_totallyBounded
    (htb : TotallyBounded (univ : Set M)) {F : M → M} (hsurj : Surjective F)
    (hlip : LipschitzWith 1 F) : Isometry F := by
  refine Isometry.of_dist_eq fun a b ↦ ?_
  have hle : dist (F a) (F b) ≤ dist a b := by
    simpa only [NNReal.coe_one, one_mul] using hlip.dist_le_mul a b
  by_contra hne
  have hlt : dist (F a) (F b) < dist a b := lt_of_le_of_ne hle hne
  set δ : ℝ := dist a b - dist (F a) (F b)
  have hδ : 0 < δ := sub_pos.mpr hlt
  let g : M → M := surjInv hsurj
  have hfg : RightInverse g F := rightInverse_surjInv hsurj
  obtain ⟨m, n, hmn, hpair⟩ :=
    exists_lt_dist_lt_of_totallyBounded (totallyBounded_prod_univ htb)
      (fun k ↦ (g^[k] a, g^[k] b)) (half_pos hδ)
  have hda : dist (g^[m] a) (g^[n] a) < δ / 2 :=
    (le_max_left _ _).trans_lt (by simpa only [Prod.dist_eq] using hpair)
  have hdb : dist (g^[m] b) (g^[n] b) < δ / 2 :=
    (le_max_right _ _).trans_lt (by simpa only [Prod.dist_eq] using hpair)
  set r : ℕ := n - m - 1
  have hnm : n = (m + 1) + r := by omega
  have hFn : ∀ x : M, F^[m + 1] (g^[n] x) = g^[r] x := fun x ↦ by
    have hg_split : g^[n] x = g^[m + 1] (g^[r] x) := by rw [hnm, Function.iterate_add_apply]
    rw [hg_split]
    exact iterate_rightInverse hfg (m + 1) (g^[r] x)
  have hFm : ∀ x : M, F^[m + 1] (g^[m] x) = F x := fun x ↦ by
    rw [Function.iterate_succ_apply', iterate_rightInverse hfg m x]
  have hlow : dist a b ≤ dist (g^[r] a) (g^[r] b) := by
    calc
      dist a b = dist (F^[r] (g^[r] a)) (F^[r] (g^[r] b)) := by
        rw [iterate_rightInverse hfg r a, iterate_rightInverse hfg r b]
      _ ≤ dist (g^[r] a) (g^[r] b) := iterate_lipschitzWith_one hlip r _ _
  have htri₁ := dist_triangle (F^[m + 1] (g^[n] a)) (F^[m + 1] (g^[m] a)) (F^[m + 1] (g^[n] b))
  have htri₂ := dist_triangle (F^[m + 1] (g^[m] a)) (F^[m + 1] (g^[m] b)) (F^[m + 1] (g^[n] b))
  have hlip₁ := iterate_lipschitzWith_one hlip (m + 1) (g^[n] a) (g^[m] a)
  have hlip₂ := iterate_lipschitzWith_one hlip (m + 1) (g^[m] b) (g^[n] b)
  rw [hFn a, hFn b, hFm a] at htri₁
  rw [hFm a, hFm b, hFn b] at htri₂
  rw [hFn a, hFm a, dist_comm (g^[n] a) (g^[m] a)] at hlip₁
  rw [hFm b, hFn b] at hlip₂
  linarith

/-- **Dual Freudenthal--Hurewicz Theorem** (non-contractive form, 1936): on any totally bounded
pseudometric space `M`, every `1`-anti-Lipschitz self-map `G : M → M` is an isometry. -/
theorem isometry_of_antilipschitzWith_one_of_totallyBounded
    (htb : TotallyBounded (univ : Set M)) {G : M → M} (hanti : AntilipschitzWith 1 G) :
    Isometry G := by
  refine Isometry.of_dist_eq fun a b ↦ ?_
  have hle : dist a b ≤ dist (G a) (G b) := by
    simpa only [NNReal.coe_one, one_mul] using hanti.le_mul_dist a b
  by_contra hne
  have hlt : dist a b < dist (G a) (G b) := lt_of_le_of_ne hle (Ne.symm hne)
  set δ : ℝ := dist (G a) (G b) - dist a b
  have hδ : 0 < δ := sub_pos.mpr hlt
  obtain ⟨m, n, hmn, hpair⟩ :=
    exists_lt_dist_lt_of_totallyBounded (totallyBounded_prod_univ htb)
      (fun k ↦ (G^[k] a, G^[k] b)) (half_pos hδ)
  have hda : dist (G^[m] a) (G^[n] a) < δ / 2 :=
    (le_max_left _ _).trans_lt (by simpa only [Prod.dist_eq] using hpair)
  have hdb : dist (G^[m] b) (G^[n] b) < δ / 2 :=
    (le_max_right _ _).trans_lt (by simpa only [Prod.dist_eq] using hpair)
  set p : ℕ := n - m
  set r : ℕ := p - 1
  have hnm : n = m + p := by omega
  have hpr : p = r + 1 := by omega
  have hpa : dist a (G^[p] a) < δ / 2 := by
    calc
      dist a (G^[p] a) ≤ dist (G^[m] a) (G^[m] (G^[p] a)) :=
        iterate_antilipschitzWith_one hanti m a (G^[p] a)
      _ = dist (G^[m] a) (G^[n] a) := by rw [← Function.iterate_add_apply, ← hnm]
      _ < δ / 2 := hda
  have hpb : dist b (G^[p] b) < δ / 2 := by
    calc
      dist b (G^[p] b) ≤ dist (G^[m] b) (G^[m] (G^[p] b)) :=
        iterate_antilipschitzWith_one hanti m b (G^[p] b)
      _ = dist (G^[m] b) (G^[n] b) := by rw [← Function.iterate_add_apply, ← hnm]
      _ < δ / 2 := hdb
  have hlow : dist (G a) (G b) ≤ dist (G^[p] a) (G^[p] b) := by
    rw [hpr, Function.iterate_succ_apply, Function.iterate_succ_apply]
    exact iterate_antilipschitzWith_one hanti r (G a) (G b)
  have htri₁ := dist_triangle (G^[p] a) a (G^[p] b)
  have htri₂ := dist_triangle a b (G^[p] b)
  rw [dist_comm (G^[p] a) a] at htri₁
  linarith

/-- **Naimpally--Piotrowski--Wingler Theorem** (2006): every totally bounded pseudometric space is
expand-contract plastic. -/
theorem isExpandContractPlastic_of_totallyBounded (htb : TotallyBounded (univ : Set M)) :
    IsExpandContractPlastic M :=
  fun _ hbij hlip ↦ isometry_of_surjective_lipschitzWith_one_of_totallyBounded htb hbij.2 hlip

/-- Every compact pseudometric space is expand-contract plastic. -/
theorem isExpandContractPlastic_of_compactSpace [CompactSpace M] : IsExpandContractPlastic M :=
  isExpandContractPlastic_of_totallyBounded isCompact_univ.totallyBounded

/-- Every finite pseudometric space is expand-contract plastic. -/
theorem isExpandContractPlastic_of_finite [Finite M] : IsExpandContractPlastic M :=
  isExpandContractPlastic_of_compactSpace

end TotallyBounded

section ProperSpace

variable {E : Type*} [PseudoMetricSpace E] [ProperSpace E]

/-- In any proper pseudometric space, every closed ball is expand-contract plastic. -/
theorem isExpandContractPlastic_closedBall_of_properSpace (c : E) (r : ℝ) :
    IsExpandContractPlastic (closedBall c r) :=
  isExpandContractPlastic_of_compactSpace

/-- In any proper pseudometric space, every sphere is expand-contract plastic. -/
theorem isExpandContractPlastic_sphere_of_properSpace (c : E) (r : ℝ) :
    IsExpandContractPlastic (sphere c r) :=
  isExpandContractPlastic_of_compactSpace

end ProperSpace

end Metric

/-! ### Finite-Dimensional Normed Spaces and Banach-Space Plasticity Problems -/

namespace NormedSpace

/-- In any finite-dimensional real normed space, the closed unit ball is expand-contract plastic. -/
theorem isExpandContractPlastic_closedUnitBall_of_finiteDimensional (E : Type*)
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] :
    Metric.IsExpandContractPlastic (Metric.closedBall (0 : E) 1) :=
  Metric.isExpandContractPlastic_closedBall_of_properSpace (0 : E) 1

/-- In any finite-dimensional real normed space, the unit sphere is expand-contract plastic. -/
theorem isExpandContractPlastic_unitSphere_of_finiteDimensional (E : Type*)
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] :
    Metric.IsExpandContractPlastic (Metric.sphere (0 : E) 1) :=
  Metric.isExpandContractPlastic_sphere_of_properSpace (0 : E) 1

section FiniteDimensional

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- In any finite-dimensional real normed space, every closed ball is expand-contract plastic. -/
theorem isExpandContractPlastic_closedBall_of_finiteDimensional (c : E) (r : ℝ) :
    Metric.IsExpandContractPlastic (Metric.closedBall c r) :=
  Metric.isExpandContractPlastic_closedBall_of_properSpace c r

/-- In any finite-dimensional real normed space, every sphere is expand-contract plastic. -/
theorem isExpandContractPlastic_sphere_of_finiteDimensional (c : E) (r : ℝ) :
    Metric.IsExpandContractPlastic (Metric.sphere c r) :=
  Metric.isExpandContractPlastic_sphere_of_properSpace c r

/-- Combining finite-dimensional ball plasticity with Mankiewicz's theorem: on a finite-dimensional
real normed space `E`, every bijective `1`-Lipschitz self-map of `Metric.closedBall (0 : E) r`
(`0 < r`) extends uniquely to a surjective real-linear isometry `E ≃ₗᵢ[ℝ] E`. -/
theorem existsUnique_linearIsometryEquiv_of_closedBall_bijective_lipschitzWith_one {r : ℝ}
    (hr : 0 < r) {F : Metric.closedBall (0 : E) r → Metric.closedBall (0 : E) r}
    (hbij : Bijective F) (hlip : LipschitzWith 1 F) :
    ∃! T : E ≃ₗᵢ[ℝ] E, ∀ x : Metric.closedBall (0 : E) r, T x.val = (F x).val :=
  ((isExpandContractPlastic_closedBall_of_finiteDimensional (0 : E) r).isometryEquivOfBijective
    hbij hlip).existsUnique_linearIsometryEquiv_of_closedBall hr

/-- On a finite-dimensional real normed space `E`, every bijective `1`-Lipschitz self-map of the
closed unit ball `Metric.closedBall (0 : E) 1` extends uniquely to a surjective real-linear isometry
`E ≃ₗᵢ[ℝ] E`. -/
theorem existsUnique_linearIsometryEquiv_of_closedUnitBall_bijective_lipschitzWith_one
    {F : Metric.closedBall (0 : E) 1 → Metric.closedBall (0 : E) 1} (hbij : Bijective F)
    (hlip : LipschitzWith 1 F) :
    ∃! T : E ≃ₗᵢ[ℝ] E, ∀ x : Metric.closedBall (0 : E) 1, T x.val = (F x).val :=
  existsUnique_linearIsometryEquiv_of_closedBall_bijective_lipschitzWith_one zero_lt_one hbij hlip

end FiniteDimensional

section OpenConjectures

/-- **The Unit-Ball Plasticity Problem** (B. Cascales, V. Kadets, J. Orihuela, and E. J. Wingler,
*Plasticity of the unit ball of a strictly convex Banach space*, Rev. R. Acad. Cienc. Exactas Fís.
Nat. Ser. A Mat. RACSAM 110 (2016), 723--727): for every real Banach space `X` in universe `u`, the
closed unit ball `Metric.closedBall (0 : X) 1` is expand-contract plastic. -/
def UnitBallPlasticityConjecture.{u} : Prop :=
  ∀ (X : Type u) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X],
    Metric.IsExpandContractPlastic (Metric.closedBall (0 : X) 1)

/-- Definitional characterization of `NormedSpace.UnitBallPlasticityConjecture`. -/
theorem unitBallPlasticityConjecture_def.{u} :
    UnitBallPlasticityConjecture.{u} ↔
      ∀ (X : Type u) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X],
        Metric.IsExpandContractPlastic (Metric.closedBall (0 : X) 1) :=
  Iff.rfl

/-- Unfolding characterization of `NormedSpace.UnitBallPlasticityConjecture`. -/
theorem unitBallPlasticityConjecture_iff.{u} :
    UnitBallPlasticityConjecture.{u} ↔
      ∀ (X : Type u) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X],
        Metric.IsExpandContractPlastic (Metric.closedBall (0 : X) 1) :=
  Iff.rfl

/-- Conditional consequence via Mankiewicz's theorem: under `UnitBallPlasticityConjecture`, for
every real Banach space `X`, every bijective `1`-Lipschitz self-map of the closed unit ball extends
uniquely to a surjective real-linear isometry `X ≃ₗᵢ[ℝ] X`. -/
theorem UnitBallPlasticityConjecture.existsUnique_linearIsometryEquiv.{u}
    (hconj : UnitBallPlasticityConjecture.{u})
    {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    {F : Metric.closedBall (0 : X) 1 → Metric.closedBall (0 : X) 1}
    (hbij : Bijective F) (hlip : LipschitzWith 1 F) :
    ∃! T : X ≃ₗᵢ[ℝ] X, ∀ x : Metric.closedBall (0 : X) 1, T x.val = (F x).val :=
  ((hconj X).isometryEquivOfBijective hbij hlip).existsUnique_linearIsometryEquiv_of_closedUnitBall

/-- **Tingley's Problem** (D. Tingley, *Isometries of the unit sphere*, Geom. Dedicata 22 (1987),
371--378): for all real Banach spaces `X` (in universe `u`) and `Y` (in universe `v`), every
surjective isometry `f : Metric.sphere (0 : X) 1 ≃ᵢ Metric.sphere (0 : Y) 1` between their unit
spheres extends to a surjective real-linear isometry `T : X ≃ₗᵢ[ℝ] Y`. -/
def TingleyProblem.{u, v} : Prop :=
  ∀ (X : Type u) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (Y : Type v) [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    (f : Metric.sphere (0 : X) 1 ≃ᵢ Metric.sphere (0 : Y) 1),
    ∃ T : X ≃ₗᵢ[ℝ] Y, ∀ x : Metric.sphere (0 : X) 1, T x.val = (f x).val

/-- Definitional characterization of `NormedSpace.TingleyProblem`. -/
theorem tingleyProblem_def.{u, v} :
    TingleyProblem.{u, v} ↔
      ∀ (X : Type u) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
        (Y : Type v) [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
        (f : Metric.sphere (0 : X) 1 ≃ᵢ Metric.sphere (0 : Y) 1),
        ∃ T : X ≃ₗᵢ[ℝ] Y, ∀ x : Metric.sphere (0 : X) 1, T x.val = (f x).val :=
  Iff.rfl

/-- Unfolding characterization of `NormedSpace.TingleyProblem`. -/
theorem tingleyProblem_iff.{u, v} :
    TingleyProblem.{u, v} ↔
      ∀ (X : Type u) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
        (Y : Type v) [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
        (f : Metric.sphere (0 : X) 1 ≃ᵢ Metric.sphere (0 : Y) 1),
        ∃ T : X ≃ₗᵢ[ℝ] Y, ∀ x : Metric.sphere (0 : X) 1, T x.val = (f x).val :=
  Iff.rfl

/-- If every real Banach space in universe `u` has the Mazur--Ulam property for targets in universe
`v`, then `TingleyProblem.{u, v}` holds. -/
theorem tingleyProblem_of_forall_hasMazurUlamProperty.{u, v}
    (h : ∀ (X : Type u) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X],
      HasMazurUlamProperty.{u, v} X) :
    TingleyProblem.{u, v} :=
  fun X _ _ _ Y _ _ _ f ↦ (hasMazurUlamProperty_iff X).mp (h X) Y f

/-- Under `TingleyProblem.{u, v}`, the extending surjective real-linear isometry `T : X ≃ₗᵢ[ℝ] Y`
of any unit-sphere isometry `f` is automatically unique. -/
theorem TingleyProblem.existsUnique_linearIsometryEquiv.{u, v}
    (hT : TingleyProblem.{u, v})
    {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    {Y : Type v} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    (f : Metric.sphere (0 : X) 1 ≃ᵢ Metric.sphere (0 : Y) 1) :
    ∃! T : X ≃ₗᵢ[ℝ] Y, ∀ x : Metric.sphere (0 : X) 1, T x.val = (f x).val := by
  obtain ⟨T, hTf⟩ := hT X Y f
  exact ⟨T, hTf, fun T' hT' ↦ LinearIsometryEquiv.eq_of_eqOn_sphere fun u ↦ by rw [hT' u, hTf u]⟩

/-- **The Unit-Sphere Plasticity Problem** (V. Kadets, 2024; M. Levchenko and O. Zavarzina,
*Plasticity of the unit sphere of some Banach spaces*, 2026): for every real Banach
space `X` in universe `u`, the unit sphere `Metric.sphere (0 : X) 1` is expand-contract plastic. -/
def UnitSpherePlasticityConjecture.{u} : Prop :=
  ∀ (X : Type u) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X],
    Metric.IsExpandContractPlastic (Metric.sphere (0 : X) 1)

/-- Definitional characterization of `NormedSpace.UnitSpherePlasticityConjecture`. -/
theorem unitSpherePlasticityConjecture_def.{u} :
    UnitSpherePlasticityConjecture.{u} ↔
      ∀ (X : Type u) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X],
        Metric.IsExpandContractPlastic (Metric.sphere (0 : X) 1) :=
  Iff.rfl

/-- Unfolding characterization of `NormedSpace.UnitSpherePlasticityConjecture`. -/
theorem unitSpherePlasticityConjecture_iff.{u} :
    UnitSpherePlasticityConjecture.{u} ↔
      ∀ (X : Type u) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X],
        Metric.IsExpandContractPlastic (Metric.sphere (0 : X) 1) :=
  Iff.rfl

/-- Joint conditional consequence: if both `UnitSpherePlasticityConjecture.{u}` and
`TingleyProblem.{u, u}` hold, then for every real Banach space `X` in universe `u`, every bijective
`1`-Lipschitz self-map of `Metric.sphere (0 : X) 1` extends uniquely to a surjective real-linear
isometry `X ≃ₗᵢ[ℝ] X`. -/
theorem UnitSpherePlasticityConjecture.existsUnique_linearIsometryEquiv_of_tingleyProblem.{u}
    (hS : UnitSpherePlasticityConjecture.{u}) (hT : TingleyProblem.{u, u})
    {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    {F : Metric.sphere (0 : X) 1 → Metric.sphere (0 : X) 1}
    (hbij : Bijective F) (hlip : LipschitzWith 1 F) :
    ∃! T : X ≃ₗᵢ[ℝ] X, ∀ x : Metric.sphere (0 : X) 1, T x.val = (F x).val :=
  hT.existsUnique_linearIsometryEquiv ((hS X).isometryEquivOfBijective hbij hlip)

end OpenConjectures

end NormedSpace

/-! ### Concrete Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Every compact real interval `Set.Icc a b` (`a b : ℝ`) is expand-contract plastic. -/
theorem Metric.isExpandContractPlastic_Icc_real (a b : ℝ) :
    Metric.IsExpandContractPlastic (Set.Icc a b) :=
  Metric.isExpandContractPlastic_of_compactSpace

/-- Concrete two-dimensional non-vacuity witness: the Euclidean closed unit disk in
`EuclideanSpace ℝ (Fin 2)` is expand-contract plastic. -/
theorem NormedSpace.isExpandContractPlastic_closedUnitBall_fin_two :
    Metric.IsExpandContractPlastic (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
  NormedSpace.isExpandContractPlastic_closedUnitBall_of_finiteDimensional
    (EuclideanSpace ℝ (Fin 2))

/-- Concrete two-dimensional non-vacuity witness: the Euclidean unit circle in
`EuclideanSpace ℝ (Fin 2)` is expand-contract plastic. -/
theorem NormedSpace.isExpandContractPlastic_unitSphere_fin_two :
    Metric.IsExpandContractPlastic (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
  NormedSpace.isExpandContractPlastic_unitSphere_of_finiteDimensional (EuclideanSpace ℝ (Fin 2))

/-- Unboundedness counterexample: `ℝ` is a proper complete metric space that is not expand-contract
plastic, witnessed by `x ↦ x / 2`. -/
theorem Metric.not_isExpandContractPlastic_real : ¬ Metric.IsExpandContractPlastic ℝ := by
  intro hpl
  let F : ℝ → ℝ := fun x ↦ x / 2
  have hbij : Bijective F :=
    ⟨fun x y h ↦ by dsimp only [F] at h; linarith, fun y ↦ ⟨2 * y, by dsimp only [F]; ring⟩⟩
  have hlip : LipschitzWith 1 F := LipschitzWith.of_dist_le_mul fun x y ↦ by
    simp only [F, NNReal.coe_one, one_mul, Real.dist_eq]
    rw [show x / 2 - y / 2 = (x - y) / 2 by ring, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith [abs_nonneg (x - y)]
  have hiso := (hpl.isometry hbij hlip).dist_eq 1 0
  simp only [F, Real.dist_eq] at hiso
  norm_num at hiso

/-- Unbounded convex subset counterexample: the closed half-line `[0, ∞)` is a proper complete
metric space that is not expand-contract plastic, witnessed by `x ↦ x / 2`. -/
theorem Metric.not_isExpandContractPlastic_Ici_zero :
    ¬ Metric.IsExpandContractPlastic (Set.Ici (0 : ℝ)) := by
  intro hpl
  let F : Set.Ici (0 : ℝ) → Set.Ici (0 : ℝ) :=
      fun x ↦ ⟨x.val / 2, div_nonneg x.property (by norm_num)⟩
  have hbij : Bijective F := by
    refine ⟨fun x y h ↦ Subtype.ext ?_, fun y ↦ ⟨⟨2 * y.val, mul_nonneg
        (by norm_num) y.property⟩, ?_⟩⟩
    · have hv : x.val / 2 = y.val / 2 := congrArg Subtype.val h
      linarith
    · exact Subtype.ext (by dsimp only [F]; ring)
  have hlip : LipschitzWith 1 F := LipschitzWith.of_dist_le_mul fun x y ↦ by
    simp only [F, NNReal.coe_one, one_mul, Subtype.dist_eq, Real.dist_eq]
    rw [show x.val / 2 - y.val / 2 = (x.val - y.val) / 2 by ring, abs_div,
      abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith [abs_nonneg (x.val - y.val)]
  have hiso := (hpl.isometry hbij hlip).dist_eq ⟨1, by norm_num⟩ ⟨0, by norm_num⟩
  simp only [F, Subtype.dist_eq, Real.dist_eq] at hiso
  norm_num at hiso

/-- Sharpness of surjectivity in
`Metric.isometry_of_surjective_lipschitzWith_one_of_totallyBounded`: on the compact interval
`[0, 1]`, `x ↦ x / 2` is injective and `1`-Lipschitz, yet not an isometry. -/
theorem Metric.exists_injective_lipschitzWith_one_not_isometry_Icc_zero_one :
    ∃ F : Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1,
      Injective F ∧ LipschitzWith 1 F ∧ ¬ Isometry F := by
  let F : Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1 := fun x ↦
    ⟨x.val / 2, ⟨div_nonneg x.property.1 (by norm_num), by linarith [x.property.2]⟩⟩
  refine ⟨F, fun x y h ↦ Subtype.ext ?_, LipschitzWith.of_dist_le_mul fun x y ↦ ?_, fun hiso ↦ ?_⟩
  · have hv : x.val / 2 = y.val / 2 := congrArg Subtype.val h
    linarith
  · simp only [F, NNReal.coe_one, one_mul, Subtype.dist_eq, Real.dist_eq]
    rw [show x.val / 2 - y.val / 2 = (x.val - y.val) / 2 by ring, abs_div,
      abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith [abs_nonneg (x.val - y.val)]
  · have hd := hiso.dist_eq ⟨1, by norm_num⟩ ⟨0, by norm_num⟩
    simp only [F, Subtype.dist_eq, Real.dist_eq] at hd
    norm_num at hd

/-- Sharpness of `1`-Lipschitz non-expansiveness in `Metric.IsExpandContractPlastic`: on the compact
plastic interval `[0, 1]`, `x ↦ x ^ 2` is bijective and continuous, yet not an isometry. -/
theorem Metric.exists_bijective_continuous_not_isometry_Icc_zero_one :
    ∃ H : Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1,
      Bijective H ∧ Continuous H ∧ ¬ Isometry H := by
  let H : Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1 := fun x ↦
    ⟨x.val ^ 2, ⟨sq_nonneg x.val, by nlinarith [x.property.1, x.property.2]⟩⟩
  refine ⟨H, ⟨fun x y h ↦ Subtype.ext ?_, fun y ↦ ?_⟩, ?_, fun hiso ↦ ?_⟩
  · have hv : x.val ^ 2 = y.val ^ 2 := congrArg Subtype.val h
    nlinarith [x.property.1, y.property.1]
  · refine ⟨⟨√y.val, ⟨Real.sqrt_nonneg y.val, Real.sqrt_le_one.mpr y.property.2⟩⟩, Subtype.ext ?_⟩
    exact Real.sq_sqrt y.property.1
  · exact Continuous.subtype_mk (continuous_subtypeVal.pow 2) _
  · have hd := hiso.dist_eq ⟨1 / 2, by norm_num⟩ ⟨0, by norm_num⟩
    simp only [H, Subtype.dist_eq, Real.dist_eq] at hd
    norm_num at hd

end Witnesses
