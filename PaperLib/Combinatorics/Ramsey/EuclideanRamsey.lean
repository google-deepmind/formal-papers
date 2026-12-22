/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Geometry.Euclidean.TwoDistance.Basic
public import Mathlib.Geometry.Euclidean.Sphere.Basic

/-!
# Euclidean Ramsey Theory, Spherical Sets, and Line Progressions

Foundational structural theory of Euclidean Ramsey configurations in `EuclideanSpace ℝ (Fin d)`:

1. **Sphericity, congruence invariance, and sphere embeddability**: Equivalence between
   `EuclideanGeometry.Cospherical` and `Set.IsSpherical`, unconditional congruence invariance of
   cosphericality across dimensions (`Set.AreCongruent.cospherical_iff`), and positive-radius
   Euclidean sphere embeddability (`EuclideanGeometry.cospherical_iff_exists_sphere_congruent`,
   `EuclideanGeometry.cospherical_iff_exists_isometry_mem_sphere`).
2. **Copy-invariant weighted squared-norm identity**: The
   Erdős–Graham–Montgomery–Rothschild–Spencer–Straus characterization of finite non-cospherical sets
   via zero-sum, zero-barycenter weights whose weighted squared-norm sum equals a positive constant
   `B` across isometric copies in arbitrary real inner product spaces.
3. **Euclidean Ramsey arrows and unit-step line progressions**: Isometric-copy containment
   (`Combinatorics.HasIsometricCopyIn`), multicolor/two-color/diagonal Euclidean Ramsey arrows,
   `Combinatorics.IsEuclideanRamsey`, functoriality, small-set witnesses, and the unit-step line
   progression `Combinatorics.euclideanLineProg` (`ℓ_m`) with its sphericity threshold (`m ≤ 2`) and
   Conlon–Wu quadratic squared-norm parameterization.
4. **Necessity of sphericity, Szlam's product lemma, subtransitivity, and open conjectures**:
   Proof under standard Lean axioms that every finite Euclidean Ramsey set is cospherical
   (`Combinatorics.IsEuclideanRamsey.cospherical`), Szlam's orthogonal-sum two-color lemma,
   transitive and subtransitive Euclidean sets and their sphericity, and canonical `Prop`
   formulations of the spherical sets, subtransitive sets, and Conlon–Wu conjectures.

## Main declarations

* `EuclideanGeometry.cospherical_iff_isSpherical`, `Set.AreCongruent.cospherical_iff`,
  `EuclideanGeometry.cospherical_iff_exists_sphere_congruent`,
  `EuclideanGeometry.cospherical_iff_exists_isometry_mem_sphere`.
* `EuclideanGeometry.exists_zeroSum_sq_norm_invariant_of_not_cospherical`,
  `EuclideanGeometry.exists_zeroSum_sq_norm_areCongruent_of_not_cospherical`,
  `EuclideanGeometry.not_cospherical_of_zeroSum_sq_norm_invariant`,
  `EuclideanGeometry.not_cospherical_iff_exists_zeroSum_sq_norm_invariant`.
* `Combinatorics.HasIsometricCopyIn`, `Combinatorics.EuclideanRamseyArrow`,
  `Combinatorics.EuclideanRamseyArrow₂`, `Combinatorics.EuclideanRamseyDiag`,
  `Combinatorics.IsEuclideanRamsey`, `Combinatorics.euclideanLineProg`,
  `Combinatorics.exists_sq_norm_eq_quadratic_of_areCongruent_lineProg`.
* `Combinatorics.IsEuclideanRamsey.cospherical`,
  `Combinatorics.IsEuclideanRamsey.exists_euclideanRamseyArrow₂`,
  `Combinatorics.IsEuclideanRamsey.forall_exists_euclideanRamseyArrow₂_lineProg`,
  `Combinatorics.IsTransitiveEuclideanSet`, `Combinatorics.IsSubtransitive`,
  `Combinatorics.IsSubtransitive.cospherical`, `Combinatorics.SphericalSetsRamseyConjecture`,
  `Combinatorics.SubtransitiveRamseyConjecture`, `Combinatorics.ConlonWuLineRamseyConjecture`.

## References

* David Conlon, Jakob Führer, *Non-spherical sets versus lines in Euclidean Ramsey theory*,
  arXiv:2406.07718 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped InnerProductSpace Finset

private noncomputable def orthPair {n m : ℕ}
    (u : EuclideanSpace ℝ (Fin n)) (v : EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin (n + m)) :=
  WithLp.toLp 2 (Fin.addCases u.ofLp v.ofLp)

private lemma orthPair_sub_norm_sq {n m : ℕ}
    (u₁ u₂ : EuclideanSpace ℝ (Fin n)) (v₁ v₂ : EuclideanSpace ℝ (Fin m)) :
    ‖orthPair u₁ v₁ - orthPair u₂ v₂‖ ^ 2 = ‖u₁ - u₂‖ ^ 2 + ‖v₁ - v₂‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
    EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_add]
  congr 1
  · exact Finset.sum_congr rfl fun i _ ↦ by simp [orthPair, Fin.addCases_left]
  · exact Finset.sum_congr rfl fun j _ ↦ by simp [orthPair, Fin.addCases_right]

private lemma isometry_orthPair_left {n m : ℕ} (v : EuclideanSpace ℝ (Fin m)) :
    Isometry (fun u : EuclideanSpace ℝ (Fin n) ↦ orthPair u v) :=
  Isometry.of_dist_eq fun u₁ u₂ ↦ by
    rw [dist_eq_norm, dist_eq_norm, ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
      orthPair_sub_norm_sq]
    simp

private lemma isometry_orthPair_right {n m : ℕ} (u : EuclideanSpace ℝ (Fin n)) :
    Isometry (fun v : EuclideanSpace ℝ (Fin m) ↦ orthPair u v) :=
  Isometry.of_dist_eq fun v₁ v₂ ↦ by
    rw [dist_eq_norm, dist_eq_norm, ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
      orthPair_sub_norm_sq]
    simp

private noncomputable def castDimEmbed {n₁ n₂ : ℕ} (h : n₁ ≤ n₂)
    (u : EuclideanSpace ℝ (Fin n₁)) : EuclideanSpace ℝ (Fin n₂) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (finCongr (Nat.add_sub_of_le h))
    (orthPair u (0 : EuclideanSpace ℝ (Fin (n₂ - n₁))))

private lemma isometry_castDimEmbed {n₁ n₂ : ℕ} (h : n₁ ≤ n₂) : Isometry (castDimEmbed h) :=
  (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (finCongr (Nat.add_sub_of_le h))).isometry.comp
    (isometry_orthPair_left 0)

/-! ## Section 1: Sphericity, Congruence Invariance, and Sphere Embeddability -/

namespace Set

section CongruenceHelpers

variable {E F : Type*} [PseudoMetricSpace E] [PseudoMetricSpace F]

/-- The empty subsets of any two pseudometric spaces are congruent. -/
theorem areCongruent_empty : (∅ : Set E).AreCongruent (∅ : Set F) :=
  (Set.areCongruent_def _ _).mpr ⟨Equiv.equivOfIsEmpty _ _, fun x ↦ x.property.elim⟩

/-- Congruence preserves and reflects emptiness. -/
theorem AreCongruent.eq_empty_iff {X : Set E} {Y : Set F} (h : X.AreCongruent Y) :
    X = ∅ ↔ Y = ∅ := by
  obtain ⟨e, _⟩ := (Set.areCongruent_def X Y).mp h
  simp only [Set.eq_empty_iff_forall_notMem]
  exact ⟨fun hX y hy ↦ hX (e.symm ⟨y, hy⟩).val (e.symm ⟨y, hy⟩).property,
    fun hY x hx ↦ hY (e ⟨x, hx⟩).val (e ⟨x, hx⟩).property⟩

/-- Restricting `X.AreCongruent Y` to `X' ⊆ X` yields a congruent subset `Y' ⊆ Y`. -/
theorem AreCongruent.exists_subset {X X' : Set E} {Y : Set F} (hsub : X' ⊆ X)
    (h : X.AreCongruent Y) : ∃ Y' ⊆ Y, X'.AreCongruent Y' := by
  obtain ⟨e, he⟩ := (Set.areCongruent_def X Y).mp h
  let g : X' → F := fun x ↦ (e ⟨x.val, hsub x.property⟩ : F)
  have hg_inj : Function.Injective g := fun a b hab ↦ by
    have heq : (⟨a.val, hsub a.property⟩ : X) = ⟨b.val, hsub b.property⟩ :=
        e.injective (Subtype.ext hab)
    exact Subtype.ext (by simpa using congrArg Subtype.val heq)
  exact ⟨Set.range g, fun _ ⟨x, hx⟩ ↦ hx ▸ (e ⟨x.val, hsub x.property⟩).property,
    (Set.areCongruent_def _ _).mpr
      ⟨Equiv.ofInjective g hg_inj, fun a b ↦ he ⟨a.val, hsub a.property⟩ ⟨b.val, hsub b.property⟩⟩⟩

/-- Transporting an injective enumeration `p : Fin s ↪ E` of `X` along `X.AreCongruent Y` produces
an injective enumeration `x : Fin s ↪ F` of `Y` with identical pairwise distances. -/
theorem AreCongruent.exists_embedding_dist_eq {s : ℕ} {p : Fin s ↪ E} {X : Set E} {Y : Set F}
    (hp : Set.range p = X) (hXY : X.AreCongruent Y) :
    ∃ x : Fin s ↪ F, Set.range x = Y ∧ ∀ j k : Fin s, dist (x j) (x k) = dist (p j) (p k) := by
  obtain ⟨e, he⟩ := (Set.areCongruent_def X Y).mp hXY
  let pSub : Fin s → X := fun j ↦ ⟨p j, hp ▸ Set.mem_range_self j⟩
  let xFun : Fin s → F := fun j ↦ (e (pSub j) : F)
  have hx_inj : Function.Injective xFun := fun j k hjk ↦
    p.injective (congrArg Subtype.val (e.injective (Subtype.ext hjk)))
  refine ⟨⟨xFun, hx_inj⟩, ?_, fun j k ↦ (he.dist_eq (pSub j) (pSub k)).symm⟩
  ext y
  simp only [Set.mem_range]
  refine ⟨fun ⟨j, hj⟩ ↦ hj ▸ (e (pSub j)).property, fun hy ↦ ?_⟩
  obtain ⟨j, hj⟩ : (e.symm ⟨y, hy⟩ : E) ∈ Set.range p := hp.symm ▸ (e.symm ⟨y, hy⟩).property
  have hpj : pSub j = e.symm ⟨y, hy⟩ := Subtype.ext hj
  exact ⟨j, by simp [xFun, hpj]⟩

end CongruenceHelpers

section MetricCongruenceHelpers

variable {E F : Type*} [MetricSpace E] [MetricSpace F]

/-- Any two singleton subsets of metric spaces are congruent. -/
theorem areCongruent_singleton (x : E) (y : F) : ({x} : Set E).AreCongruent ({y} : Set F) := by
  rw [Set.areCongruent_def]
  refine ⟨⟨fun _ ↦ ⟨y, Set.mem_singleton y⟩, fun _ ↦ ⟨x, Set.mem_singleton x⟩,
    fun ⟨_, hu⟩ ↦ Subtype.ext (Set.mem_singleton_iff.mp hu).symm,
    fun ⟨_, hv⟩ ↦ Subtype.ext (Set.mem_singleton_iff.mp hv).symm⟩, fun ⟨_, hu₁⟩ ⟨_, hu₂⟩ ↦ ?_⟩
  rcases Set.mem_singleton_iff.mp hu₁ with rfl
  rcases Set.mem_singleton_iff.mp hu₂ with rfl
  simp

/-- Two pair subsets `{x₀, x₁}` and `{y₀, y₁}` of metric spaces with `dist x₀ x₁ = dist y₀ y₁` are
congruent. -/
theorem areCongruent_pair_of_dist_eq {x₀ x₁ : E} {y₀ y₁ : F} (hd : dist x₀ x₁ = dist y₀ y₁) :
    ({x₀, x₁} : Set E).AreCongruent ({y₀, y₁} : Set F) := by
  by_cases hxx : x₀ = x₁
  · subst hxx
    have hyy : y₀ = y₁ := dist_eq_zero.mp (by simpa using hd.symm)
    subst hyy
    simpa using areCongruent_singleton x₀ y₀
  · classical
    have hyy : y₀ ≠ y₁ := fun h ↦ hxx (dist_eq_zero.mp (by simpa [h] using hd))
    rw [Set.areCongruent_def]
    let fwd : ({x₀, x₁} : Set E) → ({y₀, y₁} : Set F) :=
      fun u ↦ if u.val = x₀ then ⟨y₀, by simp⟩ else ⟨y₁, by simp⟩
    let inv : ({y₀, y₁} : Set F) → ({x₀, x₁} : Set E) :=
      fun v ↦ if v.val = y₀ then ⟨x₀, by simp⟩ else ⟨x₁, by simp⟩
    have hfwd₀ : fwd ⟨x₀, by simp⟩ = ⟨y₀, by simp⟩ := by simp [fwd]
    have hfwd₁ : fwd ⟨x₁, by simp⟩ = ⟨y₁, by simp⟩ := by simp [fwd, Ne.symm hxx]
    have hinv₀ : inv ⟨y₀, by simp⟩ = ⟨x₀, by simp⟩ := by simp [inv]
    have hinv₁ : inv ⟨y₁, by simp⟩ = ⟨x₁, by simp⟩ := by simp [inv, Ne.symm hyy]
    refine ⟨⟨fwd, inv, ?_, ?_⟩, ?_⟩
    · rintro ⟨u, rfl | rfl⟩
      · rw [hfwd₀, hinv₀]
      · rw [hfwd₁, hinv₁]
    · rintro ⟨v, rfl | rfl⟩
      · rw [hinv₀, hfwd₀]
      · rw [hinv₁, hfwd₁]
    · rintro ⟨u₁, rfl | rfl⟩ ⟨u₂, rfl | rfl⟩
      · simp [hfwd₀]
      · simp [hfwd₀, hfwd₁, edist_dist, hd]
      · simp only [Equiv.coe_fn_mk, hfwd₀, hfwd₁, edist_dist]
        rw [dist_comm u₁ u₂, hd, dist_comm y₀ y₁]
      · simp [hfwd₁]

end MetricCongruenceHelpers

end Set

namespace EuclideanGeometry

/-- Equivalence between `EuclideanGeometry.Cospherical` and `Set.IsSpherical` in `𝔼^d`. -/
theorem cospherical_iff_isSpherical {d : ℕ} (X : Set (EuclideanSpace ℝ (Fin d))) :
    Cospherical X ↔ X.IsSpherical := by
  rw [cospherical_def, Set.isSpherical_def]
  refine ⟨fun ⟨c, r, hr⟩ ↦ ⟨c, r ^ 2, (Set.isSphericalOn_def X c _).mpr fun x hx ↦ ?_⟩,
    fun ⟨c, t, ht⟩ ↦ ⟨c, Real.sqrt t, fun x hx ↦ ?_⟩⟩
  · rw [← dist_eq_norm, hr x hx]
  · rw [Set.isSphericalOn_def] at ht
    rw [dist_eq_norm, ← ht x hx, Real.sqrt_sq (norm_nonneg _)]

end EuclideanGeometry

namespace Set

private lemma inner_sub_eq_of_congruent {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂]
    {X : Set E₁} {Y : Set E₂} (e : X ≃ Y)
    (he : Congruent (fun x : X ↦ (x : E₁)) (fun x : X ↦ (e x : E₂))) (x₀ a b : X) :
    ⟪(a : E₁) - (x₀ : E₁), (b : E₁) - (x₀ : E₁)⟫_ℝ =
      ⟪(e a : E₂) - (e x₀ : E₂), (e b : E₂) - (e x₀ : E₂)⟫_ℝ := by
  have hda : ‖(a : E₁) - (x₀ : E₁)‖ = ‖(e a : E₂) - (e x₀ : E₂)‖ := by
    simpa [dist_eq_norm] using he.dist_eq a x₀
  have hdb : ‖(b : E₁) - (x₀ : E₁)‖ = ‖(e b : E₂) - (e x₀ : E₂)‖ := by
    simpa [dist_eq_norm] using he.dist_eq b x₀
  have hdab : ‖((a : E₁) - (x₀ : E₁)) - ((b : E₁) - (x₀ : E₁))‖ =
      ‖((e a : E₂) - (e x₀ : E₂)) - ((e b : E₂) - (e x₀ : E₂))‖ := by
    rw [sub_sub_sub_cancel_right, sub_sub_sub_cancel_right]
    simpa [dist_eq_norm] using he.dist_eq a b
  have h₁ := norm_sub_sq_real ((a : E₁) - (x₀ : E₁)) ((b : E₁) - (x₀ : E₁))
  have h₂ := norm_sub_sq_real ((e a : E₂) - (e x₀ : E₂)) ((e b : E₂) - (e x₀ : E₂))
  rw [hda, hdb, hdab] at h₁
  linarith

private lemma cospherical_of_areCongruent {d₁ d₂ : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin d₁))} {Y : Set (EuclideanSpace ℝ (Fin d₂))}
    (h : X.AreCongruent Y) (hX : EuclideanGeometry.Cospherical X) :
    EuclideanGeometry.Cospherical Y := by
  rcases X.eq_empty_or_nonempty with rfl | ⟨p₀, hp₀⟩
  · exact h.eq_empty_iff.mp rfl ▸ EuclideanGeometry.cospherical_empty
  · rw [EuclideanGeometry.cospherical_iff_isSpherical,
      Set.isSpherical_iff_exists_inAffineSpan ⟨p₀, hp₀⟩] at hX
    rcases hX with ⟨c₁, t, hc₁⟩
    rw [Set.isSphericalInAffineSpan_def, Set.isSphericalOn_def] at hc₁
    obtain ⟨hc₁_mem, hc₁_sph⟩ := hc₁
    obtain ⟨e, he⟩ := (Set.areCongruent_def X Y).mp h
    let x₀ : X := ⟨p₀, hp₀⟩
    let u₁ : X → EuclideanSpace ℝ (Fin d₁) := fun a ↦ (a : EuclideanSpace ℝ (Fin d₁)) - p₀
    let u₂ : X → EuclideanSpace ℝ (Fin d₂) := fun a ↦ (e a : EuclideanSpace ℝ (Fin d₂)) - e x₀
    have hinner : ∀ a b : X, ⟪u₁ a, u₁ b⟫_ℝ = ⟪u₂ a, u₂ b⟫_ℝ :=
      inner_sub_eq_of_congruent e he x₀
    have hc₁_span : c₁ - p₀ ∈ Submodule.span ℝ (Set.range u₁) := by
      have hv : c₁ -ᵥ p₀ ∈ vectorSpan ℝ X := by
        rw [← direction_affineSpan ℝ X]
        exact AffineSubspace.vsub_mem_direction hc₁_mem (subset_affineSpan ℝ X hp₀)
      rw [vectorSpan_eq_span_vsub_set_right ℝ hp₀] at hv
      have hset : (· -ᵥ p₀) '' X = Set.range u₁ := by
        ext v
        simp [u₁, vsub_eq_sub]
      rw [hset, vsub_eq_sub] at hv
      exact hv
    obtain ⟨w, hw⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hc₁_span
    let c₂ : EuclideanSpace ℝ (Fin d₂) :=
      (e x₀ : EuclideanSpace ℝ (Fin d₂)) + w.sum fun a r ↦ r • u₂ a
    rw [EuclideanGeometry.cospherical_iff_isSpherical, Set.isSpherical_def]
    refine ⟨c₂, t, (Set.isSphericalOn_def Y c₂ t).mpr fun y hy ↦ ?_⟩
    let x : X := e.symm ⟨y, hy⟩
    have hex : (e x : EuclideanSpace ℝ (Fin d₂)) = y :=
      congrArg Subtype.val (e.apply_symm_apply _)
    have hdiff₁ : (x : EuclideanSpace ℝ (Fin d₁)) - c₁ = u₁ x - ∑ a ∈ w.support, w a • u₁ a := by
      have hw' : ∑ a ∈ w.support, w a • u₁ a = c₁ - p₀ := hw
      simp [u₁, hw', sub_sub_sub_cancel_right]
    have hdiff₂ : y - c₂ = u₂ x - ∑ a ∈ w.support, w a • u₂ a := by
      change y - ((e x₀ : EuclideanSpace ℝ (Fin d₂)) + ∑ a ∈ w.support, w a • u₂ a) = _
      rw [← hex]
      simp [u₂, sub_add_eq_sub_sub]
    have hu_sq : ‖u₂ x‖ ^ 2 = ‖u₁ x‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, hinner x x]
    have hmid : ⟪u₂ x, ∑ a ∈ w.support, w a • u₂ a⟫_ℝ =
        ⟪u₁ x, ∑ a ∈ w.support, w a • u₁ a⟫_ℝ := by
      simp_rw [inner_sum, inner_smul_right, hinner]
    have hquad : ‖∑ a ∈ w.support, w a • u₂ a‖ ^ 2 = ‖∑ a ∈ w.support, w a • u₁ a‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
      simp_rw [sum_inner, inner_sum, inner_smul_left, inner_smul_right, hinner]
    have hsq_eq :
        ‖u₂ x - ∑ a ∈ w.support, w a • u₂ a‖ ^ 2 =
          ‖u₁ x - ∑ a ∈ w.support, w a • u₁ a‖ ^ 2 := by
      rw [norm_sub_sq_real (u₂ x) _, norm_sub_sq_real (u₁ x) _, hu_sq, hmid, hquad]
    rw [hdiff₂, hsq_eq, ← hdiff₁, hc₁_sph x.val x.property]

/-- Cosphericality is unconditionally invariant under `Set.AreCongruent` between arbitrary subsets
of Euclidean spaces of possibly different dimensions. -/
theorem AreCongruent.cospherical_iff {d₁ d₂ : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin d₁))} {Y : Set (EuclideanSpace ℝ (Fin d₂))}
    (h : X.AreCongruent Y) :
    EuclideanGeometry.Cospherical X ↔ EuclideanGeometry.Cospherical Y :=
  ⟨cospherical_of_areCongruent h, cospherical_of_areCongruent h.symm⟩

end Set

namespace EuclideanGeometry

/-- A subset `X ⊆ EuclideanSpace ℝ (Fin d)` is cospherical if and only if it is congruent to a
subset of a positive-radius Euclidean sphere in some dimension `N`. -/
theorem cospherical_iff_exists_sphere_congruent {d : ℕ} (X : Set (EuclideanSpace ℝ (Fin d))) :
    Cospherical X ↔
      ∃ (N : ℕ) (c : EuclideanSpace ℝ (Fin N)) (r : ℝ) (Y : Set (EuclideanSpace ℝ (Fin N))),
        0 < r ∧ Y ⊆ Metric.sphere c r ∧ X.AreCongruent Y := by
  constructor
  · intro hX
    rcases (cospherical_def X).mp hX with ⟨p, r₀, hp⟩
    let e1 : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
    let c : EuclideanSpace ℝ (Fin (d + 1)) := orthPair p e1
    let r : ℝ := Real.sqrt (r₀ ^ 2 + 1)
    let f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin (d + 1)) := fun x ↦ orthPair x 0
    have hf : Isometry f := isometry_orthPair_left 0
    have hr_pos : 0 < r := Real.sqrt_pos.mpr (by positivity)
    refine ⟨d + 1, c, r, f '' X, hr_pos, ?_, Set.AreCongruent.of_isometry hf hf.injective⟩
    rintro _ ⟨x, hx, rfl⟩
    rw [Metric.mem_sphere, dist_eq_norm, ← sq_eq_sq₀ (norm_nonneg _) hr_pos.le]
    have he1 : ‖(0 : EuclideanSpace ℝ (Fin 1)) - e1‖ ^ 2 = 1 := by simp [e1]
    have hxp : ‖x - p‖ ^ 2 = r₀ ^ 2 := by rw [← dist_eq_norm, hp x hx]
    rw [orthPair_sub_norm_sq, hxp, he1, Real.sq_sqrt (by positivity)]
  · rintro ⟨N, c, r, Y, _, hYsub, hXY⟩
    exact hXY.cospherical_iff.mpr ((Sphere.cospherical ⟨c, r⟩).subset hYsub)

/-- A subset `X ⊆ EuclideanSpace ℝ (Fin d)` is cospherical if and only if there exists an isometric
embedding of `X` into a positive-radius Euclidean sphere in some dimension `N`. -/
theorem cospherical_iff_exists_isometry_mem_sphere {d : ℕ} (X : Set (EuclideanSpace ℝ (Fin d))) :
    Cospherical X ↔
      ∃ (N : ℕ) (c : EuclideanSpace ℝ (Fin N)) (r : ℝ) (f : X → EuclideanSpace ℝ (Fin N)),
        0 < r ∧ Isometry f ∧ ∀ x : X, f x ∈ Metric.sphere c r := by
  rw [cospherical_iff_exists_sphere_congruent]
  constructor
  · rintro ⟨N, c, r, Y, hr, hY, hXY⟩
    obtain ⟨e, he⟩ := (Set.areCongruent_def X Y).mp hXY
    exact ⟨N, c, r, fun x ↦ (e x : EuclideanSpace ℝ (Fin N)), hr,
      fun x₁ x₂ ↦ (he x₁ x₂).symm, fun x ↦ hY (e x).property⟩
  · rintro ⟨N, c, r, f, hr, hf, hmem⟩
    exact ⟨N, c, r, Set.range f, hr, fun _ ⟨x, hx⟩ ↦ hx ▸ hmem x,
      (Set.areCongruent_def _ _).mpr
        ⟨Equiv.ofInjective f hf.injective, fun x₁ x₂ ↦ (hf.edist_eq x₁ x₂).symm⟩⟩

/-! ## Section 2: Copy-Invariant Weighted Squared-Norm Characterization of Non-Spherical Sets -/

private lemma double_sum_sq_norm_sub_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {s : ℕ} {c : Fin s → ℝ} (hc : ∑ j : Fin s, c j = 0) (v : Fin s → E) :
    ∑ j : Fin s, ∑ k : Fin s, c j * c k * ‖v j - v k‖ ^ 2 =
      -2 * ‖∑ j : Fin s, c j • v j‖ ^ 2 := by
  have h1 : ∑ j : Fin s, ∑ k : Fin s, c j * c k * ‖v j‖ ^ 2 = 0 := by
    have hrow : ∀ j : Fin s, ∑ k : Fin s, c j * c k * ‖v j‖ ^ 2 =
        (c j * ‖v j‖ ^ 2) * ∑ k : Fin s, c k := fun j ↦ by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    simp [hrow, hc]
  have h2 : ∑ j : Fin s, ∑ k : Fin s, c j * c k * ‖v k‖ ^ 2 = 0 := by
    rw [Finset.sum_comm]
    have hcol : ∀ k : Fin s, ∑ j : Fin s, c j * c k * ‖v k‖ ^ 2 =
        (c k * ‖v k‖ ^ 2) * ∑ j : Fin s, c j := fun k ↦ by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    simp [hcol, hc]
  have h3 : ∑ j : Fin s, ∑ k : Fin s, c j * c k * ⟪v j, v k⟫_ℝ = ‖∑ j : Fin s, c j • v j‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]
    simp_rw [sum_inner, inner_sum, inner_smul_left, inner_smul_right, conj_trivial]
    exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
  have hexp : ∑ j : Fin s, ∑ k : Fin s, c j * c k * ‖v j - v k‖ ^ 2 =
      (∑ j : Fin s, ∑ k : Fin s, c j * c k * ‖v j‖ ^ 2) -
        2 * (∑ j : Fin s, ∑ k : Fin s, c j * c k * ⟪v j, v k⟫_ℝ) +
        (∑ j : Fin s, ∑ k : Fin s, c j * c k * ‖v k‖ ^ 2) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [norm_sub_sq_real]; ring
  rw [hexp, h1, h2, h3]
  ring

private lemma weighted_sq_norm_sub_anchor_eq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {s : ℕ} {c : Fin s → ℝ} (hc : ∑ j : Fin s, c j = 0)
    {v : Fin s → E} (hv : ∑ j : Fin s, c j • v j = 0) (j₀ : Fin s) :
    ∑ j : Fin s, c j * ‖v j - v j₀‖ ^ 2 = ∑ j : Fin s, c j * ‖v j‖ ^ 2 := by
  have hmid : ∑ j : Fin s, c j * ⟪v j, v j₀⟫_ℝ = 0 := by
    have hsum : ∑ j : Fin s, c j * ⟪v j, v j₀⟫_ℝ = ⟪∑ j : Fin s, c j • v j, v j₀⟫_ℝ := by
      simp_rw [sum_inner, inner_smul_left, conj_trivial]
    rw [hsum, hv, inner_zero_left]
  have hright : ∑ j : Fin s, c j * ‖v j₀‖ ^ 2 = 0 := by rw [← Finset.sum_mul, hc, zero_mul]
  have hexp : ∑ j : Fin s, c j * ‖v j - v j₀‖ ^ 2 =
      (∑ j : Fin s, c j * ‖v j‖ ^ 2) - 2 * (∑ j : Fin s, c j * ⟪v j, v j₀⟫_ℝ) +
        ∑ j : Fin s, c j * ‖v j₀‖ ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [norm_sub_sq_real]; ring
  rw [hexp, hmid, hright]
  ring

/-- **Erdős–Graham–Montgomery–Rothschild–Spencer–Straus quadratic invariant**: every finite
non-cospherical subset `X ⊆ EuclideanSpace ℝ (Fin d)` admits an injective enumeration
`p : Fin s ↪ EuclideanSpace ℝ (Fin d)`, weights `c : Fin s → ℝ` with zero sum and zero weighted
barycenter, and `B > 0` such that `∑ j, c j * ‖x j‖ ^ 2 = B` for every distance-preserving copy `x`
in any real inner product space `E`. -/
theorem exists_zeroSum_sq_norm_invariant_of_not_cospherical {d : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin d))} (hfin : X.Finite) (hns : ¬ Cospherical X) :
    ∃ (s : ℕ) (p : Fin s ↪ EuclideanSpace ℝ (Fin d)) (c : Fin s → ℝ) (B : ℝ),
      Set.range p = X ∧ 0 < B ∧ (∑ j : Fin s, c j = 0) ∧ (∑ j : Fin s, c j • p j = 0) ∧
      ∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (x : Fin s → E),
        (∀ j k : Fin s, dist (x j) (x k) = dist (p j) (p k)) →
          ∑ j : Fin s, c j * ‖x j‖ ^ 2 = B := by
  classical
  let F : Finset (EuclideanSpace ℝ (Fin d)) := hfin.toFinset
  let s : ℕ := F.card
  let eF : Fin s ≃ F := F.equivFin.symm
  let p : Fin s ↪ EuclideanSpace ℝ (Fin d) :=
    ⟨fun j ↦ (eF j).val, fun j k hjk ↦ eF.injective (Subtype.ext hjk)⟩
  have hp_range : Set.range p = X := by
    ext y
    simp only [p, Set.mem_range]
    exact ⟨fun ⟨j, hj⟩ ↦ hj ▸ hfin.mem_toFinset.mp (eF j).property,
      fun hy ↦ ⟨eF.symm ⟨y, hfin.mem_toFinset.mpr hy⟩,
        congrArg Subtype.val (eF.apply_symm_apply _)⟩⟩
  have hs_pos : 0 < s := by
    by_contra hs0
    have hX_empty : X = ∅ := by
      rw [← hp_range, Set.eq_empty_iff_forall_notMem]
      rintro _ ⟨⟨j, hj⟩, rfl⟩
      omega
    exact hns (hX_empty ▸ cospherical_empty)
  let j₀ : Fin s := ⟨0, hs_pos⟩
  let T : (EuclideanSpace ℝ (Fin d) × ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin s) :=
    { toFun := fun w ↦ WithLp.toLp 2 fun j ↦ 2 * ⟪p j, w.1⟫_ℝ + w.2
      map_add' := fun w₁ w₂ ↦ by
        ext j
        simp only [PiLp.add_apply, Prod.fst_add, Prod.snd_add, inner_add_right]
        ring
      map_smul' := fun r w ↦ by
        ext j
        simp only [PiLp.smul_apply, Prod.smul_fst, Prod.smul_snd, inner_smul_right,
          RingHom.id_apply, smul_eq_mul]
        ring }
  have hT_apply (w : EuclideanSpace ℝ (Fin d) × ℝ) (j : Fin s) :
      T w j = 2 * ⟪p j, w.1⟫_ℝ + w.2 := rfl
  let u : EuclideanSpace ℝ (Fin s) := WithLp.toLp 2 fun j ↦ ‖p j‖ ^ 2
  let K : Submodule ℝ (EuclideanSpace ℝ (Fin s)) := LinearMap.range T
  have hu_notMem : u ∉ K := by
    rintro ⟨⟨z, τ⟩, hTz⟩
    refine hns ((cospherical_iff_isSpherical X).mpr ⟨z, τ + ‖z‖ ^ 2, ?_⟩)
    rw [Set.isSphericalOn_def, ← hp_range]
    rintro _ ⟨j, rfl⟩
    have hj : 2 * ⟪p j, z⟫_ℝ + τ = ‖p j‖ ^ 2 := congrArg (fun v ↦ v j) hTz
    rw [norm_sub_sq_real]
    linarith
  let cVec : EuclideanSpace ℝ (Fin s) := u - K.starProjection u
  have hcVec_ne : cVec ≠ 0 := fun hc0 ↦
    hu_notMem (sub_eq_zero.mp hc0 ▸ Submodule.starProjection_apply_mem K u)
  have horth : ∀ v ∈ K, ⟪cVec, v⟫_ℝ = 0 :=
    fun v hv ↦ Submodule.starProjection_inner_eq_zero u v hv
  let c : Fin s → ℝ := fun j ↦ cVec j
  let B : ℝ := ⟪cVec, u⟫_ℝ
  have hB_pos : 0 < B := by
    have hp_orth : ⟪cVec, K.starProjection u⟫_ℝ = 0 :=
      horth _ (Submodule.starProjection_apply_mem K u)
    have hB_eq : B = ‖cVec‖ ^ 2 := by
      calc
        B = ⟪cVec, cVec + K.starProjection u⟫_ℝ := by simp [B, cVec]
        _ = ⟪cVec, cVec⟫_ℝ + ⟪cVec, K.starProjection u⟫_ℝ := inner_add_right _ _ _
        _ = ‖cVec‖ ^ 2 := by rw [hp_orth, add_zero, real_inner_self_eq_norm_sq]
    exact hB_eq ▸ sq_pos_of_pos (norm_pos_iff.mpr hcVec_ne)
  have hB_sum : ∑ j : Fin s, c j * ‖p j‖ ^ 2 = B := by
    simp only [B, c, u, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  have hc_sum : ∑ j : Fin s, c j = 0 := by
    have h1 := horth (T (0, 1)) ⟨(0, 1), rfl⟩
    rw [PiLp.inner_apply] at h1
    simpa [hT_apply, c] using h1
  have hc_bary : ∑ j : Fin s, c j • p j = 0 := by
    set w₀ : EuclideanSpace ℝ (Fin d) := ∑ j : Fin s, c j • p j with hw₀_def
    have hz := horth (T (w₀, 0)) ⟨(w₀, 0), rfl⟩
    rw [PiLp.inner_apply] at hz
    have hz' : ∑ j : Fin s, 2 * ⟪p j, w₀⟫_ℝ * c j = 0 := by
      simpa [hT_apply, c] using hz
    have hw₀ : 2 * ⟪w₀, w₀⟫_ℝ = 0 := by
      rw [← hz', hw₀_def]
      simp_rw [sum_inner, inner_smul_left, conj_trivial, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    exact (inner_self_eq_zero (𝕜 := ℝ)).mp (by linarith)
  refine ⟨s, p, c, B, hp_range, hB_pos, hc_sum, hc_bary, fun {E} _ _ x hx ↦ ?_⟩
  have hnorm_eq : ∀ j k : Fin s, ‖x j - x k‖ = ‖p j - p k‖ := fun j k ↦ by
    simpa [dist_eq_norm] using hx j k
  have hx_bary : ∑ j : Fin s, c j • x j = 0 := by
    have hd₁ := double_sum_sq_norm_sub_eq hc_sum x
    have hd₂ := double_sum_sq_norm_sub_eq hc_sum p
    simp_rw [hnorm_eq] at hd₁
    rw [hc_bary, norm_zero] at hd₂
    have hsq0 : ‖∑ j : Fin s, c j • x j‖ ^ 2 = 0 := by linarith
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
  calc
    ∑ j : Fin s, c j * ‖x j‖ ^ 2
        = ∑ j : Fin s, c j * ‖x j - x j₀‖ ^ 2 :=
          (weighted_sq_norm_sub_anchor_eq hc_sum hx_bary j₀).symm
    _ = ∑ j : Fin s, c j * ‖p j - p j₀‖ ^ 2 := by simp_rw [hnorm_eq]
    _ = ∑ j : Fin s, c j * ‖p j‖ ^ 2 := weighted_sq_norm_sub_anchor_eq hc_sum hc_bary j₀
    _ = B := hB_sum

/-- Congruence-level form of the Erdős–Graham–Montgomery–Rothschild–Spencer–Straus quadratic
invariant across congruent subsets `Y ⊆ E` in any real inner product space `E`. -/
theorem exists_zeroSum_sq_norm_areCongruent_of_not_cospherical {d : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin d))} (hfin : X.Finite) (hns : ¬ Cospherical X) :
    ∃ (s : ℕ) (p : Fin s ↪ EuclideanSpace ℝ (Fin d)) (c : Fin s → ℝ) (B : ℝ),
      Set.range p = X ∧ 0 < B ∧ (∑ j : Fin s, c j = 0) ∧ (∑ j : Fin s, c j • p j = 0) ∧
      ∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {Y : Set E},
        X.AreCongruent Y →
          ∃ x : Fin s ↪ E, Set.range x = Y ∧
            (∀ j k : Fin s, dist (x j) (x k) = dist (p j) (p k)) ∧
            ∑ j : Fin s, c j * ‖x j‖ ^ 2 = B := by
  obtain ⟨s, p, c, B, hp, hB, hcsum, hcbary, hinv⟩ :=
    exists_zeroSum_sq_norm_invariant_of_not_cospherical hfin hns
  refine ⟨s, p, c, B, hp, hB, hcsum, hcbary, fun hXY ↦ ?_⟩
  obtain ⟨x, hx_range, hx_dist⟩ := hXY.exists_embedding_dist_eq hp
  exact ⟨x, hx_range, hx_dist, hinv x hx_dist⟩

/-- Converse obstruction: if `p` enumerates `X` and zero-sum weights `c` assign a nonzero constant
`B ≠ 0` to `∑ j, c j * ‖x j‖ ^ 2` on every isometric copy `x` in `𝔼^d`, then `X` is not
cospherical. -/
theorem not_cospherical_of_zeroSum_sq_norm_invariant {d s : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin d))} {p : Fin s ↪ EuclideanSpace ℝ (Fin d)}
    {c : Fin s → ℝ} {B : ℝ} (hp : Set.range p = X) (hB : B ≠ 0) (hc : ∑ j : Fin s, c j = 0)
    (hinv : ∀ x : Fin s → EuclideanSpace ℝ (Fin d),
      (∀ j k : Fin s, dist (x j) (x k) = dist (p j) (p k)) → ∑ j : Fin s, c j * ‖x j‖ ^ 2 = B) :
    ¬ Cospherical X := by
  intro hsph
  rcases (cospherical_def X).mp hsph with ⟨q, r, hqr⟩
  let x : Fin s → EuclideanSpace ℝ (Fin d) := fun j ↦ p j - q
  have hdist : ∀ j k : Fin s, dist (x j) (x k) = dist (p j) (p k) := fun j k ↦ by
    simp [x, dist_eq_norm, sub_sub_sub_cancel_right]
  have hx_norm : ∀ j : Fin s, ‖x j‖ ^ 2 = r ^ 2 := fun j ↦ by
    rw [← dist_eq_norm, hqr (p j) (hp ▸ Set.mem_range_self j)]
  have hB0 : B = 0 := by
    rw [← hinv x hdist]
    simp_rw [hx_norm, ← Finset.sum_mul, hc, zero_mul]
  exact hB hB0

/-- Exact characterization of finite non-cospherical subsets of `EuclideanSpace ℝ (Fin d)` via the
copy-invariant zero-sum weighted squared-norm identity. -/
theorem not_cospherical_iff_exists_zeroSum_sq_norm_invariant {d : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin d))} (hfin : X.Finite) :
    ¬ Cospherical X ↔
      ∃ (s : ℕ) (p : Fin s ↪ EuclideanSpace ℝ (Fin d)) (c : Fin s → ℝ) (B : ℝ),
        Set.range p = X ∧ 0 < B ∧ (∑ j : Fin s, c j = 0) ∧ (∑ j : Fin s, c j • p j = 0) ∧
        ∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (x : Fin s → E),
          (∀ j k : Fin s, dist (x j) (x k) = dist (p j) (p k)) →
            ∑ j : Fin s, c j * ‖x j‖ ^ 2 = B := by
  refine ⟨exists_zeroSum_sq_norm_invariant_of_not_cospherical hfin, ?_⟩
  rintro ⟨s, p, c, B, hp, hB, hc, _, hinv⟩
  refine not_cospherical_of_zeroSum_sq_norm_invariant hp hB.ne' hc fun x hx ↦ ?_
  let liftIso := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.ulift (α := Fin d)).symm
  have hdist : ∀ j k : Fin s, dist (liftIso (x j)) (liftIso (x k)) = dist (p j) (p k) :=
    fun j k ↦ (liftIso.isometry.dist_eq (x j) (x k)).trans (hx j k)
  simpa [liftIso.norm_map] using hinv (fun j ↦ liftIso (x j)) hdist

end EuclideanGeometry

/-! ## Section 3: Euclidean Ramsey Arrow Predicates and Unit-Step Line Progressions -/

namespace Combinatorics

section IsometricCopies

/-- `S ⊆ F` contains an isometric copy of `X ⊆ E` if there exists `Y ⊆ S` congruent to `X`. -/
def HasIsometricCopyIn {E F : Type*} [PseudoMetricSpace E] [PseudoMetricSpace F]
    (X : Set E) (S : Set F) : Prop :=
  ∃ Y ⊆ S, X.AreCongruent Y

/-- Definitional equality for `Combinatorics.HasIsometricCopyIn`. -/
theorem hasIsometricCopyIn_def {E F : Type*} [PseudoMetricSpace E] [PseudoMetricSpace F]
    (X : Set E) (S : Set F) : HasIsometricCopyIn X S = (∃ Y ⊆ S, X.AreCongruent Y) := rfl

@[simp, grind =]
theorem hasIsometricCopyIn_iff {E F : Type*} [PseudoMetricSpace E] [PseudoMetricSpace F]
    {X : Set E} {S : Set F} : HasIsometricCopyIn X S ↔ ∃ Y ⊆ S, X.AreCongruent Y := Iff.rfl

/-- Equivalence between `HasIsometricCopyIn X S` and existence of an isometric map `X → F` into `S`
when `E` is a metric space. -/
theorem hasIsometricCopyIn_iff_exists_isometry {E F : Type*} [MetricSpace E]
    [PseudoMetricSpace F] {X : Set E} {S : Set F} :
    HasIsometricCopyIn X S ↔ ∃ f : X → F, Isometry f ∧ ∀ x : X, f x ∈ S := by
  rw [hasIsometricCopyIn_iff]
  constructor
  · rintro ⟨Y, hYS, hXY⟩
    obtain ⟨e, he⟩ := (Set.areCongruent_def X Y).mp hXY
    exact ⟨fun x ↦ (e x : F), fun x₁ x₂ ↦ (he x₁ x₂).symm, fun x ↦ hYS (e x).property⟩
  · rintro ⟨f, hf, hS⟩
    have hinj : Function.Injective f := fun x₁ x₂ hfx ↦
      edist_eq_zero.mp (by rw [← hf.edist_eq, hfx, edist_self])
    exact ⟨Set.range f, fun _ ⟨x, hx⟩ ↦ hx ▸ hS x,
      (Set.areCongruent_def _ _).mpr
        ⟨Equiv.ofInjective f hinj, fun x₁ x₂ ↦ (hf.edist_eq x₁ x₂).symm⟩⟩

end IsometricCopies

section EuclideanRamseyArrows

/-- Multicolor Euclidean Ramsey arrow `𝔼^n → (X₀, ..., X_{r-1})`. -/
def EuclideanRamseyArrow (n : ℕ) {r : ℕ} {d : Fin r → ℕ}
    (X : ∀ i : Fin r, Set (EuclideanSpace ℝ (Fin (d i)))) : Prop :=
  ∀ c : EuclideanSpace ℝ (Fin n) → Fin r,
    ∃ (i : Fin r) (Y : Set (EuclideanSpace ℝ (Fin n))),
      (X i).AreCongruent Y ∧ ∀ y ∈ Y, c y = i

/-- Definitional equality for `Combinatorics.EuclideanRamseyArrow`. -/
theorem euclideanRamseyArrow_def (n : ℕ) {r : ℕ} {d : Fin r → ℕ}
    (X : ∀ i : Fin r, Set (EuclideanSpace ℝ (Fin (d i)))) :
    EuclideanRamseyArrow n X =
      ∀ c : EuclideanSpace ℝ (Fin n) → Fin r,
        ∃ (i : Fin r) (Y : Set (EuclideanSpace ℝ (Fin n))),
          (X i).AreCongruent Y ∧ ∀ y ∈ Y, c y = i := rfl

@[simp, grind =]
theorem euclideanRamseyArrow_iff {n r : ℕ} {d : Fin r → ℕ}
    {X : ∀ i : Fin r, Set (EuclideanSpace ℝ (Fin (d i)))} :
    EuclideanRamseyArrow n X ↔
      ∀ c : EuclideanSpace ℝ (Fin n) → Fin r,
        ∃ (i : Fin r) (Y : Set (EuclideanSpace ℝ (Fin n))),
          (X i).AreCongruent Y ∧ ∀ y ∈ Y, c y = i := Iff.rfl

/-- Increasing ambient dimension `n₁ ≤ n₂` preserves `Combinatorics.EuclideanRamseyArrow`. -/
theorem EuclideanRamseyArrow.mono_dim {n₁ n₂ r : ℕ} {d : Fin r → ℕ}
    {X : ∀ i : Fin r, Set (EuclideanSpace ℝ (Fin (d i)))} (hn : n₁ ≤ n₂)
    (h : EuclideanRamseyArrow n₁ X) : EuclideanRamseyArrow n₂ X := fun c ↦ by
  let f := castDimEmbed hn
  have hf : Isometry f := isometry_castDimEmbed hn
  obtain ⟨i, Y₁, hY₁, hc₁⟩ := h (c ∘ f)
  exact ⟨i, f '' Y₁, hY₁.trans (Set.AreCongruent.of_isometry hf hf.injective),
    fun _ ⟨y, hy, hyf⟩ ↦ hyf ▸ hc₁ y hy⟩

/-- Shrinking target configurations to subsets preserves `Combinatorics.EuclideanRamseyArrow`. -/
theorem EuclideanRamseyArrow.mono_subset {n r : ℕ} {d : Fin r → ℕ}
    {X X' : ∀ i : Fin r, Set (EuclideanSpace ℝ (Fin (d i)))} (hsub : ∀ i, X' i ⊆ X i)
    (h : EuclideanRamseyArrow n X) : EuclideanRamseyArrow n X' := fun c ↦ by
  obtain ⟨i, Y, hY, hc⟩ := h c
  obtain ⟨Y', hY'Y, hY'⟩ := hY.exists_subset (hsub i)
  exact ⟨i, Y', hY', fun y hy ↦ hc y (hY'Y hy)⟩

/-- Congruence invariance of `Combinatorics.EuclideanRamseyArrow` across target families. -/
theorem EuclideanRamseyArrow.congr {n r : ℕ} {d₁ d₂ : Fin r → ℕ}
    {X₁ : ∀ i : Fin r, Set (EuclideanSpace ℝ (Fin (d₁ i)))}
    {X₂ : ∀ i : Fin r, Set (EuclideanSpace ℝ (Fin (d₂ i)))}
    (hX : ∀ i, (X₁ i).AreCongruent (X₂ i)) (h : EuclideanRamseyArrow n X₁) :
    EuclideanRamseyArrow n X₂ := fun c ↦
  let ⟨i, Y, hY, hc⟩ := h c; ⟨i, Y, (hX i).symm.trans hY, hc⟩

/-- Two-color Euclidean Ramsey arrow `𝔼^n → (X, Z)`. -/
def EuclideanRamseyArrow₂ (n : ℕ) {d₁ d₂ : ℕ}
    (X : Set (EuclideanSpace ℝ (Fin d₁))) (Z : Set (EuclideanSpace ℝ (Fin d₂))) : Prop :=
  ∀ c : EuclideanSpace ℝ (Fin n) → Fin 2,
    (∃ Y : Set (EuclideanSpace ℝ (Fin n)), X.AreCongruent Y ∧ ∀ y ∈ Y, c y = 0) ∨
    (∃ Y : Set (EuclideanSpace ℝ (Fin n)), Z.AreCongruent Y ∧ ∀ y ∈ Y, c y = 1)

/-- Definitional equality for `Combinatorics.EuclideanRamseyArrow₂`. -/
theorem euclideanRamseyArrow₂_def (n : ℕ) {d₁ d₂ : ℕ}
    (X : Set (EuclideanSpace ℝ (Fin d₁))) (Z : Set (EuclideanSpace ℝ (Fin d₂))) :
    EuclideanRamseyArrow₂ n X Z =
      ∀ c : EuclideanSpace ℝ (Fin n) → Fin 2,
        (∃ Y : Set (EuclideanSpace ℝ (Fin n)), X.AreCongruent Y ∧ ∀ y ∈ Y, c y = 0) ∨
        (∃ Y : Set (EuclideanSpace ℝ (Fin n)), Z.AreCongruent Y ∧ ∀ y ∈ Y, c y = 1) := rfl

@[simp, grind =]
theorem euclideanRamseyArrow₂_iff {n d₁ d₂ : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin d₁))} {Z : Set (EuclideanSpace ℝ (Fin d₂))} :
    EuclideanRamseyArrow₂ n X Z ↔
      ∀ c : EuclideanSpace ℝ (Fin n) → Fin 2,
        (∃ Y : Set (EuclideanSpace ℝ (Fin n)), X.AreCongruent Y ∧ ∀ y ∈ Y, c y = 0) ∨
        (∃ Y : Set (EuclideanSpace ℝ (Fin n)), Z.AreCongruent Y ∧ ∀ y ∈ Y, c y = 1) := Iff.rfl

/-- Equivalence between `EuclideanRamseyArrow₂` and the `Fin 2` specialization of
`EuclideanRamseyArrow`. -/
theorem euclideanRamseyArrow₂_iff_arrow (n : ℕ) {d₁ d₂ : ℕ}
    (X : Set (EuclideanSpace ℝ (Fin d₁))) (Z : Set (EuclideanSpace ℝ (Fin d₂))) :
    EuclideanRamseyArrow₂ n X Z ↔
      EuclideanRamseyArrow n (d := fun i : Fin 2 ↦ if (i : ℕ) = 0 then d₁ else d₂)
        (fun i : Fin 2 ↦ match i with | ⟨0, _⟩ => X | ⟨_ + 1, _⟩ => Z) := by
  constructor
  · intro h c
    rcases h c with ⟨Y, hY, hc⟩ | ⟨Y, hY, hc⟩
    · exact ⟨0, Y, hY, hc⟩
    · exact ⟨1, Y, hY, hc⟩
  · intro h c
    obtain ⟨⟨_ | _ | _, hi⟩, Y, hY, hc⟩ := h c
    · exact Or.inl ⟨Y, hY, hc⟩
    · exact Or.inr ⟨Y, hY, hc⟩
    · omega

/-- Symmetry of `Combinatorics.EuclideanRamseyArrow₂`. -/
theorem EuclideanRamseyArrow₂.symm {n d₁ d₂ : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin d₁))} {Z : Set (EuclideanSpace ℝ (Fin d₂))}
    (h : EuclideanRamseyArrow₂ n X Z) : EuclideanRamseyArrow₂ n Z X := fun c ↦ by
  let swap : Fin 2 → Fin 2 := fun i ↦ if i = 0 then 1 else 0
  have hswap : ∀ u : Fin 2, (swap u = 0 ↔ u = 1) ∧ (swap u = 1 ↔ u = 0) := by decide
  rcases h (swap ∘ c) with ⟨Y, hY, hc⟩ | ⟨Y, hY, hc⟩
  · exact Or.inr ⟨Y, hY, fun y hy ↦ (hswap (c y)).1.mp (hc y hy)⟩
  · exact Or.inl ⟨Y, hY, fun y hy ↦ (hswap (c y)).2.mp (hc y hy)⟩

/-- Commutativity equivalence for `Combinatorics.EuclideanRamseyArrow₂`. -/
theorem euclideanRamseyArrow₂_comm {n d₁ d₂ : ℕ}
    (X : Set (EuclideanSpace ℝ (Fin d₁))) (Z : Set (EuclideanSpace ℝ (Fin d₂))) :
    EuclideanRamseyArrow₂ n X Z ↔ EuclideanRamseyArrow₂ n Z X :=
  ⟨EuclideanRamseyArrow₂.symm, EuclideanRamseyArrow₂.symm⟩

/-- Ambient dimension monotonicity for `Combinatorics.EuclideanRamseyArrow₂`. -/
theorem EuclideanRamseyArrow₂.mono_dim {n₁ n₂ d₁ d₂ : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin d₁))} {Z : Set (EuclideanSpace ℝ (Fin d₂))}
    (hn : n₁ ≤ n₂) (h : EuclideanRamseyArrow₂ n₁ X Z) : EuclideanRamseyArrow₂ n₂ X Z := by
  rw [euclideanRamseyArrow₂_iff_arrow] at h ⊢
  exact h.mono_dim hn

/-- Target subset monotonicity in both arguments of `Combinatorics.EuclideanRamseyArrow₂`. -/
theorem EuclideanRamseyArrow₂.mono_subset {n d₁ d₂ : ℕ}
    {X X' : Set (EuclideanSpace ℝ (Fin d₁))} {Z Z' : Set (EuclideanSpace ℝ (Fin d₂))}
    (hX : X' ⊆ X) (hZ : Z' ⊆ Z) (h : EuclideanRamseyArrow₂ n X Z) :
    EuclideanRamseyArrow₂ n X' Z' := fun c ↦ by
  rcases h c with ⟨Y, hY, hc⟩ | ⟨Y, hY, hc⟩
  · obtain ⟨Y', hY'Y, hY'⟩ := hY.exists_subset hX
    exact Or.inl ⟨Y', hY', fun y hy ↦ hc y (hY'Y hy)⟩
  · obtain ⟨Y', hY'Y, hY'⟩ := hY.exists_subset hZ
    exact Or.inr ⟨Y', hY', fun y hy ↦ hc y (hY'Y hy)⟩

/-- Congruence invariance of `Combinatorics.EuclideanRamseyArrow₂`. -/
theorem euclideanRamseyArrow₂_congr_iff {n d₁ d₁' d₂ d₂' : ℕ}
    {X₁ : Set (EuclideanSpace ℝ (Fin d₁))} {X₂ : Set (EuclideanSpace ℝ (Fin d₁'))}
    {Z₁ : Set (EuclideanSpace ℝ (Fin d₂))} {Z₂ : Set (EuclideanSpace ℝ (Fin d₂'))}
    (hX : X₁.AreCongruent X₂) (hZ : Z₁.AreCongruent Z₂) :
    EuclideanRamseyArrow₂ n X₁ Z₁ ↔ EuclideanRamseyArrow₂ n X₂ Z₂ :=
  ⟨fun h c ↦ (h c).imp (fun ⟨Y, hY, hc⟩ ↦ ⟨Y, hX.symm.trans hY, hc⟩)
      (fun ⟨Y, hY, hc⟩ ↦ ⟨Y, hZ.symm.trans hY, hc⟩),
    fun h c ↦ (h c).imp (fun ⟨Y, hY, hc⟩ ↦ ⟨Y, hX.trans hY, hc⟩)
      (fun ⟨Y, hY, hc⟩ ↦ ⟨Y, hZ.trans hY, hc⟩)⟩

/-- Diagonal Euclidean Ramsey arrow `𝔼^n → (X)_r`. -/
def EuclideanRamseyDiag (n r : ℕ) {d : ℕ} (X : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  EuclideanRamseyArrow n (fun _ : Fin r ↦ X)

/-- Definitional equality for `Combinatorics.EuclideanRamseyDiag`. -/
theorem euclideanRamseyDiag_def (n r : ℕ) {d : ℕ} (X : Set (EuclideanSpace ℝ (Fin d))) :
    EuclideanRamseyDiag n r X = EuclideanRamseyArrow n (fun _ : Fin r ↦ X) := rfl

@[simp, grind =]
theorem euclideanRamseyDiag_iff {n r d : ℕ} {X : Set (EuclideanSpace ℝ (Fin d))} :
    EuclideanRamseyDiag n r X ↔
      ∀ c : EuclideanSpace ℝ (Fin n) → Fin r,
        ∃ (i : Fin r) (Y : Set (EuclideanSpace ℝ (Fin n))),
          X.AreCongruent Y ∧ ∀ y ∈ Y, c y = i := Iff.rfl

/-- A configuration `X ⊆ EuclideanSpace ℝ (Fin d)` is **Euclidean Ramsey** if for every `r : ℕ`
there exists `n : ℕ` such that `𝔼^n → (X)_r`. -/
def IsEuclideanRamsey {d : ℕ} (X : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∀ r : ℕ, ∃ n : ℕ, EuclideanRamseyDiag n r X

/-- Definitional equality for `Combinatorics.IsEuclideanRamsey`. -/
theorem isEuclideanRamsey_def {d : ℕ} (X : Set (EuclideanSpace ℝ (Fin d))) :
    IsEuclideanRamsey X = ∀ r : ℕ, ∃ n : ℕ, EuclideanRamseyDiag n r X := rfl

@[simp, grind =]
theorem isEuclideanRamsey_iff {d : ℕ} {X : Set (EuclideanSpace ℝ (Fin d))} :
    IsEuclideanRamsey X ↔ ∀ r : ℕ, ∃ n : ℕ, EuclideanRamseyDiag n r X := Iff.rfl

/-- Quantifying over `1 ≤ r` is equivalent to `Combinatorics.IsEuclideanRamsey`. -/
theorem isEuclideanRamsey_iff_one_le {d : ℕ} (X : Set (EuclideanSpace ℝ (Fin d))) :
    IsEuclideanRamsey X ↔ ∀ r : ℕ, 1 ≤ r → ∃ n : ℕ, EuclideanRamseyDiag n r X := by
  refine ⟨fun h r _ ↦ h r, fun h r ↦ ?_⟩
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · exact ⟨0, fun c ↦ Fin.elim0 (c 0)⟩
  · exact h r hr

/-- Congruence invariance of `Combinatorics.IsEuclideanRamsey`. -/
theorem isEuclideanRamsey_congr_iff {d₁ d₂ : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin d₁))} {Y : Set (EuclideanSpace ℝ (Fin d₂))}
    (h : X.AreCongruent Y) : IsEuclideanRamsey X ↔ IsEuclideanRamsey Y :=
  ⟨fun hX r ↦ let ⟨n, hn⟩ := hX r; ⟨n, hn.congr fun _ ↦ h⟩,
    fun hY r ↦ let ⟨n, hn⟩ := hY r; ⟨n, hn.congr fun _ ↦ h.symm⟩⟩

/-- Subset heredity of `Combinatorics.IsEuclideanRamsey`. -/
theorem IsEuclideanRamsey.subset {d : ℕ} {X X' : Set (EuclideanSpace ℝ (Fin d))}
    (hsub : X' ⊆ X) (h : IsEuclideanRamsey X) : IsEuclideanRamsey X' := fun r ↦
  let ⟨n, hn⟩ := h r; ⟨n, hn.mono_subset fun _ ↦ hsub⟩

/-- The empty configuration in `EuclideanSpace ℝ (Fin d)` is Euclidean Ramsey. -/
theorem isEuclideanRamsey_empty (d : ℕ) :
    IsEuclideanRamsey (∅ : Set (EuclideanSpace ℝ (Fin d))) :=
  (isEuclideanRamsey_iff_one_le _).mpr fun _ hr ↦
    ⟨0, fun _ ↦ ⟨⟨0, hr⟩, ∅, Set.areCongruent_empty, fun _ hy ↦ hy.elim⟩⟩

/-- Every singleton `{x}` in `EuclideanSpace ℝ (Fin d)` is Euclidean Ramsey. -/
theorem isEuclideanRamsey_singleton {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    IsEuclideanRamsey ({x} : Set (EuclideanSpace ℝ (Fin d))) :=
  (isEuclideanRamsey_iff_one_le _).mpr fun _ _ ↦
    ⟨0, fun c ↦ ⟨c 0, {(0 : EuclideanSpace ℝ (Fin 0))}, Set.areCongruent_singleton x 0,
      by rintro _ rfl; rfl⟩⟩

/-- Every two-point set `{x₀, x₁}` in `EuclideanSpace ℝ (Fin d)` is Euclidean Ramsey, witnessed in
`EuclideanSpace ℝ (Fin (r + 1))` by a regular `r`-simplex of side length `dist x₀ x₁`. -/
theorem isEuclideanRamsey_pair {d : ℕ} (x₀ x₁ : EuclideanSpace ℝ (Fin d)) :
    IsEuclideanRamsey ({x₀, x₁} : Set (EuclideanSpace ℝ (Fin d))) := by
  by_cases hxx : x₀ = x₁
  · subst hxx
    simpa using isEuclideanRamsey_singleton x₀
  · rw [isEuclideanRamsey_iff_one_le]
    intro r _
    let δ : ℝ := dist x₀ x₁
    have hδ : 0 < δ := dist_pos.mpr hxx
    let v : Fin (r + 1) → EuclideanSpace ℝ (Fin (r + 1)) :=
      fun k ↦ (δ / Real.sqrt 2) • EuclideanSpace.single k 1
    refine ⟨r + 1, fun c ↦ ?_⟩
    obtain ⟨k₁, k₂, hk_ne, hck⟩ := Fintype.exists_ne_map_eq_of_card_lt (c ∘ v) (by simp)
    have hdist_single :
        ‖EuclideanSpace.single k₁ (1 : ℝ) - EuclideanSpace.single k₂ (1 : ℝ)‖ ^ 2 = 2 := by
      rw [norm_sub_sq_real, EuclideanSpace.orthonormal_single.1 k₁,
        EuclideanSpace.orthonormal_single.1 k₂, EuclideanSpace.orthonormal_single.2 hk_ne]
      norm_num
    have hdist_v : dist (v k₁) (v k₂) = δ := by
      have hsq : ‖v k₁ - v k₂‖ ^ 2 = δ ^ 2 := by
        dsimp only [v]
        rw [← smul_sub, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hdist_single, div_pow,
          Real.sq_sqrt (by positivity), div_mul_cancel₀ _ (by positivity)]
      rw [dist_eq_norm]
      exact (sq_eq_sq₀ (norm_nonneg _) hδ.le).mp hsq
    refine ⟨c (v k₁), {v k₁, v k₂}, Set.areCongruent_pair_of_dist_eq hdist_v.symm, ?_⟩
    rintro y (rfl | rfl)
    · rfl
    · exact hck.symm

end EuclideanRamseyArrows

section LineProgressions

/-- The **unit-step line progression** `ℓ_m ⊆ EuclideanSpace ℝ (Fin 1)` (`{1, ..., m}`). -/
noncomputable def euclideanLineProg (m : ℕ) : Set (EuclideanSpace ℝ (Fin 1)) :=
  (fun j : ℕ ↦ EuclideanSpace.single (0 : Fin 1) (j : ℝ)) '' (Finset.Icc 1 m : Set ℕ)

/-- Definitional equality for `Combinatorics.euclideanLineProg`. -/
theorem euclideanLineProg_def (m : ℕ) :
    euclideanLineProg m =
      (fun j : ℕ ↦ EuclideanSpace.single (0 : Fin 1) (j : ℝ)) '' (Finset.Icc 1 m : Set ℕ) := rfl

private lemma dist_single_fin1 (a b : ℝ) :
    dist (EuclideanSpace.single (0 : Fin 1) a) (EuclideanSpace.single (0 : Fin 1) b) = |a - b| := by
  rw [dist_eq_norm, ← sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _), EuclideanSpace.real_norm_sq_eq,
    sq_abs]
  simp

private lemma single_fin1_nat_injective :
    Function.Injective (fun j : ℕ ↦ EuclideanSpace.single (0 : Fin 1) (j : ℝ)) := fun j k hjk ↦ by
  have hd := congrArg (dist (EuclideanSpace.single (0 : Fin 1) (j : ℝ))) hjk
  rwa [dist_self, dist_single_fin1, eq_comm, abs_eq_zero, sub_eq_zero, Nat.cast_inj] at hd

/-- `Combinatorics.euclideanLineProg m` is finite for every `m : ℕ`. -/
theorem finite_euclideanLineProg (m : ℕ) : (euclideanLineProg m).Finite :=
  (Finset.finite_toSet (Finset.Icc 1 m)).image _

/-- `Combinatorics.euclideanLineProg m` has cardinality `m`. -/
@[simp]
theorem ncard_euclideanLineProg (m : ℕ) : (euclideanLineProg m).ncard = m := by
  rw [euclideanLineProg_def, Set.ncard_image_of_injective _ single_fin1_nat_injective,
    Set.ncard_coe_finset, Nat.card_Icc]
  omega

/-- At length `0`, `Combinatorics.euclideanLineProg 0 = ∅`. -/
@[simp]
theorem euclideanLineProg_zero : euclideanLineProg 0 = ∅ := by simp [euclideanLineProg_def]

/-- For `m ≤ 2`, `Combinatorics.euclideanLineProg m` is cospherical. -/
theorem cospherical_euclideanLineProg_of_le_two {m : ℕ} (hm : m ≤ 2) :
    EuclideanGeometry.Cospherical (euclideanLineProg m) := by
  rcases m with _ | _ | _ | m
  · simp [EuclideanGeometry.cospherical_empty]
  · rw [euclideanLineProg_def, show Finset.Icc 1 1 = {1} by decide]
    simpa using EuclideanGeometry.cospherical_singleton _
  · rw [euclideanLineProg_def, show Finset.Icc 1 2 = {1, 2} by decide]
    simpa using EuclideanGeometry.cospherical_pair _ _
  · omega

/-- For `3 ≤ m`, `Combinatorics.euclideanLineProg m` is not cospherical. -/
theorem not_cospherical_euclideanLineProg {m : ℕ} (hm : 3 ≤ m) :
    ¬ EuclideanGeometry.Cospherical (euclideanLineProg m) := by
  rw [EuclideanGeometry.cospherical_def]
  rintro ⟨q, r, hqr⟩
  have hmem : ∀ j : ℕ, 1 ≤ j → j ≤ m →
      dist (EuclideanSpace.single (0 : Fin 1) (j : ℝ)) q = r := fun j hj1 hjm ↦
    hqr _ ⟨j, Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨hj1, hjm⟩), rfl⟩
  have hq_eq : q = EuclideanSpace.single (0 : Fin 1) (q 0) := by
    ext i; fin_cases i; simp
  have hd1 := hmem 1 le_rfl (by omega)
  have hd2 := hmem 2 (by omega) (by omega)
  have hd3 := hmem 3 (by omega) hm
  rw [hq_eq, dist_single_fin1] at hd1 hd2 hd3
  norm_num at hd1 hd2 hd3
  have h12 : ((1 : ℝ) - q 0) ^ 2 = ((2 : ℝ) - q 0) ^ 2 := by
    rw [← sq_abs, ← sq_abs ((2 : ℝ) - q 0), hd1, hd2]
  have h23 : ((2 : ℝ) - q 0) ^ 2 = ((3 : ℝ) - q 0) ^ 2 := by
    rw [← sq_abs, ← sq_abs ((3 : ℝ) - q 0), hd2, hd3]
  linarith

/-- The `3`-term unit-step line progression `ℓ_3` is not cospherical. -/
theorem not_cospherical_euclideanLineProg_three :
    ¬ EuclideanGeometry.Cospherical (euclideanLineProg 3) :=
  not_cospherical_euclideanLineProg le_rfl

/-- **Conlon–Wu quadratic squared-norm parameterization**: every congruent copy `Y ⊆ E` of
`euclideanLineProg m` in a real inner product space `E` admits `w '' {1, ..., m} = Y` with
`dist (w j) (w k) = |j - k|` and `‖w j‖ ^ 2 = j ^ 2 + β * j + γ` for `1 ≤ j ≤ m`. -/
theorem exists_sq_norm_eq_quadratic_of_areCongruent_lineProg
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {m : ℕ} {Y : Set E}
    (hY : (euclideanLineProg m).AreCongruent Y) :
    ∃ (w : ℕ → E) (β γ : ℝ),
      w '' (Finset.Icc 1 m : Set ℕ) = Y ∧
      (∀ j ∈ Finset.Icc 1 m, ∀ k ∈ Finset.Icc 1 m, dist (w j) (w k) = |(j : ℝ) - (k : ℝ)|) ∧
      (∀ j ∈ Finset.Icc 1 m, ‖w j‖ ^ 2 = (j : ℝ) ^ 2 + β * (j : ℝ) + γ) := by
  classical
  obtain ⟨e, he⟩ := (Set.areCongruent_def _ Y).mp hY
  let pt : ∀ j : ℕ, j ∈ Finset.Icc 1 m → euclideanLineProg m := fun j hj ↦
    ⟨EuclideanSpace.single (0 : Fin 1) (j : ℝ), ⟨j, Finset.mem_coe.mpr hj, rfl⟩⟩
  let w : ℕ → E := fun j ↦ if hj : j ∈ Finset.Icc 1 m then (e (pt j hj) : E) else 0
  have hw_apply {j : ℕ} (hj : j ∈ Finset.Icc 1 m) : w j = (e (pt j hj) : E) := by
    dsimp only [w]; split_ifs; rfl
  have hw_img : w '' (Finset.Icc 1 m : Set ℕ) = Y := by
    ext y
    simp only [Set.mem_image, Finset.mem_coe]
    constructor
    · rintro ⟨j, hj, rfl⟩
      rw [hw_apply hj]
      exact (e (pt j hj)).property
    · intro hy
      obtain ⟨j, hj_coe, hpt⟩ := (e.symm ⟨y, hy⟩).property
      have hj : j ∈ Finset.Icc 1 m := Finset.mem_coe.mp hj_coe
      have heq : pt j hj = e.symm ⟨y, hy⟩ := Subtype.ext hpt
      refine ⟨j, hj, ?_⟩
      rw [hw_apply hj, heq, e.apply_symm_apply]
  have hw_dist : ∀ j ∈ Finset.Icc 1 m, ∀ k ∈ Finset.Icc 1 m,
      dist (w j) (w k) = |(j : ℝ) - (k : ℝ)| := fun j hj k hk ↦ by
    rw [hw_apply hj, hw_apply hk]
    simpa [pt, Real.dist_eq] using (he.dist_eq (pt j hj) (pt k hk)).symm
  rcases m with _ | _ | m'
  · exact ⟨w, 0, 0, hw_img, hw_dist, by simp⟩
  · refine ⟨w, 0, ‖w 1‖ ^ 2 - 1, hw_img, hw_dist, fun j hj ↦ ?_⟩
    have hj1 : j = 1 := by rw [Finset.mem_Icc] at hj; omega
    subst hj1; norm_num
  · let m := m' + 2
    have h1 : 1 ∈ Finset.Icc 1 m := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
    have h2 : 2 ∈ Finset.Icc 1 m := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    let v : E := w 2 - w 1
    have hv_norm : ‖v‖ ^ 2 = 1 := by
      have hd12 := hw_dist 2 h2 1 h1
      rw [dist_eq_norm] at hd12
      rw [show v = w 2 - w 1 from rfl, hd12]
      norm_num
    let u₀ : E := w 1 - v
    refine ⟨w, 2 * ⟪u₀, v⟫_ℝ, ‖u₀‖ ^ 2, hw_img, hw_dist, fun j hj ↦ ?_⟩
    have hj1_norm : ‖w j - w 1‖ ^ 2 = ((j : ℝ) - 1) ^ 2 := by
      simp [← dist_eq_norm, hw_dist j hj 1 h1]
    have hj2_norm : ‖w j - w 2‖ ^ 2 = ((j : ℝ) - 2) ^ 2 := by
      simp [← dist_eq_norm, hw_dist j hj 2 h2]
    have hinner : ⟪w j - w 1, v⟫_ℝ = (j : ℝ) - 1 := by
      have hsub := norm_sub_sq_real (w j - w 1) v
      rw [show (w j - w 1) - v = w j - w 2 by dsimp only [v]; abel,
        hj2_norm, hj1_norm, hv_norm] at hsub
      linarith
    have hwj_diff : w j - w 1 = ((j : ℝ) - 1) • v := by
      have hzero : ‖(w j - w 1) - ((j : ℝ) - 1) • v‖ ^ 2 = 0 := by
        rw [norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
          hj1_norm, hinner, hv_norm]
        ring
      exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hzero))
    have hwj_eq : w j = u₀ + (j : ℝ) • v := by
      have hstep : w j = ((j : ℝ) - 1) • v + w 1 := eq_add_of_sub_eq hwj_diff
      rw [hstep, sub_smul, one_smul]
      dsimp only [u₀]
      abel
    rw [hwj_eq, norm_add_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow,
      sq_abs, hv_norm]
    ring

end LineProgressions

/-! ## Section 4: Necessity of Sphericity, Szlam's Lemma, Subtransitivity, and Conjectures -/

section NecessityAndSzlam

private lemma exists_int_zeroSum_decomp {s : ℕ} {c : Fin s → ℝ} (hc_sum : ∑ j : Fin s, c j = 0) :
    ∃ (t D : ℕ) (b : Fin t → ℝ) (q : Fin s → Fin t → ℤ),
      0 < D ∧ (∀ k : Fin t, ∑ j : Fin s, q j k = 0) ∧
      ∀ j : Fin s, (D : ℝ) * c j = ∑ k : Fin t, (q j k : ℝ) * b k := by
  classical
  let V : Submodule ℚ ℝ := Submodule.span ℚ (Set.range c)
  have : Module.Finite ℚ V := Module.Finite.iff_fg.mpr (Submodule.fg_span (Set.finite_range c))
  let t : ℕ := Module.finrank ℚ V
  let bV : Module.Basis (Fin t) ℚ V := Module.finBasis ℚ V
  let b : Fin t → ℝ := fun k ↦ (bV k : ℝ)
  let cV : Fin s → V := fun j ↦ ⟨c j, Submodule.subset_span (Set.mem_range_self j)⟩
  let rCoord : Fin s → Fin t → ℚ := fun j k ↦ bV.repr (cV j) k
  have hc_decomp : ∀ j : Fin s, c j = ∑ k : Fin t, (rCoord j k : ℝ) * b k := fun j ↦ by
    have hj : V.subtype (∑ k : Fin t, rCoord j k • bV k) = c j :=
      congrArg Subtype.val (bV.sum_repr (cV j))
    rw [← hj, map_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by simp [b, Rat.smul_def]
  have hr_sum : ∀ k : Fin t, ∑ j : Fin s, rCoord j k = 0 := fun k ↦ by
    have hsumV : ∑ j : Fin s, cV j = 0 := Subtype.ext (by simpa [cV] using hc_sum)
    have hrepr := congrArg (fun f : Fin t →₀ ℚ ↦ f k) (map_sum bV.repr cV Finset.univ)
    rw [hsumV, map_zero, zero_apply] at hrepr
    simpa [rCoord, Finsupp.sum_fintype] using hrepr.symm
  let D : ℕ := ∏ j : Fin s, ∏ k : Fin t, (rCoord j k).den
  have hD_pos : 0 < D :=
    Finset.prod_pos fun j _ ↦ Finset.prod_pos fun k _ ↦ Rat.den_pos (rCoord j k)
  let q : Fin s → Fin t → ℤ := fun j k ↦ (rCoord j k).num * ((D / (rCoord j k).den : ℕ) : ℤ)
  have hq_rat : ∀ j : Fin s, ∀ k : Fin t, (q j k : ℚ) = (D : ℚ) * rCoord j k := fun j k ↦ by
    have hdvd₁ : (rCoord j k).den ∣ ∏ k' : Fin t, (rCoord j k').den :=
      Finset.dvd_prod_of_mem (fun k' ↦ (rCoord j k').den) (Finset.mem_univ k)
    have hdvd₂ : (∏ k' : Fin t, (rCoord j k').den) ∣ D :=
      Finset.dvd_prod_of_mem (fun j' ↦ ∏ k' : Fin t, (rCoord j' k').den) (Finset.mem_univ j)
    have hdvd : (rCoord j k).den ∣ D := dvd_trans hdvd₁ hdvd₂
    have hmul : ((rCoord j k).den : ℚ) * ((D / (rCoord j k).den : ℕ) : ℚ) = (D : ℚ) := by
      exact_mod_cast Nat.mul_div_cancel' hdvd
    calc
      (q j k : ℚ) = ((rCoord j k).num : ℚ) * ((D / (rCoord j k).den : ℕ) : ℚ) := by
            simp only [q, Int.cast_mul, Int.cast_natCast]
      _ = (rCoord j k * ((rCoord j k).den : ℚ)) * ((D / (rCoord j k).den : ℕ) : ℚ) := by
            rw [Rat.mul_den_eq_num]
      _ = rCoord j k * (((rCoord j k).den : ℚ) * ((D / (rCoord j k).den : ℕ) : ℚ)) :=
            mul_assoc _ _ _
      _ = (D : ℚ) * rCoord j k := by rw [hmul, mul_comm]
  have hq_real : ∀ j : Fin s, ∀ k : Fin t, (q j k : ℝ) = (D : ℝ) * (rCoord j k : ℝ) :=
    fun j k ↦ by exact_mod_cast hq_rat j k
  have hq_sum : ∀ k : Fin t, ∑ j : Fin s, q j k = 0 := fun k ↦ by
    apply Int.cast_eq_zero (α := ℚ).mp
    push_cast
    simp_rw [hq_rat, ← Finset.mul_sum, hr_sum k, mul_zero]
  refine ⟨t, D, b, q, hD_pos, hq_sum, fun j ↦ ?_⟩
  rw [hc_decomp j, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [← mul_assoc, ← hq_real j k]

/-- **Erdős–Graham–Montgomery–Rothschild–Spencer–Straus Theorem**: every finite Euclidean Ramsey
set `X ⊆ EuclideanSpace ℝ (Fin d)` is cospherical. -/
theorem IsEuclideanRamsey.cospherical {d : ℕ} {X : Set (EuclideanSpace ℝ (Fin d))}
    (hfin : X.Finite) (hR : IsEuclideanRamsey X) :
    EuclideanGeometry.Cospherical X := by
  classical
  by_contra hns
  obtain ⟨s, p, c, B, _, hB_pos, hc_sum, _, hcopy⟩ :=
    EuclideanGeometry.exists_zeroSum_sq_norm_areCongruent_of_not_cospherical.{0} hfin hns
  obtain ⟨t, D, b, q, hD_pos, hq_sum, hc_decomp⟩ := exists_int_zeroSum_decomp hc_sum
  let Q : ℤ := ∑ j : Fin s, ∑ k : Fin t, |q j k|
  have hDB_pos : 0 < (D : ℝ) * B := mul_pos (Nat.cast_pos.mpr hD_pos) hB_pos
  obtain ⟨M, hM_gt⟩ := exists_nat_gt (max 0 ((Q : ℝ) / ((D : ℝ) * B)))
  have hM_pos : 0 < (M : ℝ) := lt_of_le_of_lt (le_max_left _ _) hM_gt
  have hQ_lt : (Q : ℝ) < (M : ℝ) * ((D : ℝ) * B) :=
    (div_lt_iff₀ hDB_pos).mp (lt_of_le_of_lt (le_max_right _ _) hM_gt)
  let a : Fin t → ℝ := fun k ↦ (M : ℝ) * b k
  let B' : ℝ := (M : ℝ) * ((D : ℝ) * B)
  have hB'_pos : 0 < B' := mul_pos hM_pos hDB_pos
  obtain ⟨pMod, hpMod_gt⟩ := exists_nat_gt (2 * B')
  have hpMod_pos : 0 < pMod := Nat.cast_pos (α := ℝ).mp (by linarith)
  have hpMod_zpos : (0 : ℤ) < (pMod : ℤ) := Nat.cast_pos.mpr hpMod_pos
  have hpMod_zgt : 2 * B' < ((pMod : ℤ) : ℝ) := by exact_mod_cast hpMod_gt
  obtain ⟨n, hn⟩ := hR (pMod ^ t)
  let eCol : (Fin t → Fin pMod) ≃ Fin (pMod ^ t) := Fintype.equivFinOfCardEq (by simp)
  let colTuple : EuclideanSpace ℝ (Fin n) → Fin t → Fin pMod := fun y k ↦
    ⟨(⌊a k * ‖y‖ ^ 2⌋ % (pMod : ℤ)).toNat,
      (Int.toNat_lt (Int.emod_nonneg _ hpMod_zpos.ne')).mpr (Int.emod_lt_of_pos _ hpMod_zpos)⟩
  obtain ⟨i, Y, hXY, hcY⟩ := hn (eCol ∘ colTuple)
  obtain ⟨x, hx_range, _, hx_sum⟩ := hcopy hXY
  have hx_eq_B' : ∑ j : Fin s, ∑ k : Fin t, (q j k : ℝ) * (a k * ‖x j‖ ^ 2) = B' := by
    calc
      ∑ j : Fin s, ∑ k : Fin t, (q j k : ℝ) * (a k * ‖x j‖ ^ 2)
          = ∑ j : Fin s, (M : ℝ) * ((D : ℝ) * c j) * ‖x j‖ ^ 2 := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [hc_decomp j, Finset.mul_sum, Finset.sum_mul]
            exact Finset.sum_congr rfl fun k _ ↦ by dsimp only [a]; ring
      _ = (M : ℝ) * ((D : ℝ) * ∑ j : Fin s, c j * ‖x j‖ ^ 2) := by
            rw [Finset.mul_sum, Finset.mul_sum]
            exact Finset.sum_congr rfl fun j _ ↦ by ring
      _ = B' := by rw [hx_sum]
  have hq_exists_ne : ∃ j₀ : Fin s, ∃ k₀ : Fin t, q j₀ k₀ ≠ 0 := by
    by_contra hzero
    push Not at hzero
    have h0 : B' = 0 := by rw [← hx_eq_B']; simp [hzero]
    linarith
  obtain ⟨j₀, k₀, hqj₀k₀⟩ := hq_exists_ne
  let uRes : Fin t → ℤ := fun k ↦ ((eCol.symm i k).val : ℤ)
  have hmod_eq : ∀ j : Fin s, ∀ k : Fin t, ⌊a k * ‖x j‖ ^ 2⌋ % (pMod : ℤ) = uRes k :=
    fun j k ↦ by
      have hxj : x j ∈ Y := hx_range ▸ Set.mem_range_self j
      have hci : colTuple (x j) = eCol.symm i := by simpa using congrArg eCol.symm (hcY (x j) hxj)
      have hck := congrArg (fun m : Fin pMod ↦ (m.val : ℤ)) (congrFun hci k)
      have h0 : 0 ≤ ⌊a k * ‖x j‖ ^ 2⌋ % (pMod : ℤ) := Int.emod_nonneg _ hpMod_zpos.ne'
      simpa [colTuple, Int.toNat_of_nonneg h0] using hck
  let S : ℤ := ∑ j : Fin s, ∑ k : Fin t, q j k * ⌊a k * ‖x j‖ ^ 2⌋
  have hdvd_S : (pMod : ℤ) ∣ S := by
    let quotFloor : Fin s → Fin t → ℤ := fun j k ↦ ⌊a k * ‖x j‖ ^ 2⌋ / (pMod : ℤ)
    have hfloor_eq : ∀ j k, ⌊a k * ‖x j‖ ^ 2⌋ = (pMod : ℤ) * quotFloor j k + uRes k :=
      fun j k ↦ by
        have hm := hmod_eq j k
        rw [Int.emod_def] at hm
        dsimp only [quotFloor]
        linarith
    have hS_rw : S = (pMod : ℤ) * (∑ j : Fin s, ∑ k : Fin t, q j k * quotFloor j k) +
        ∑ k : Fin t, (∑ j : Fin s, q j k) * uRes k := by
      have hstep : S = ∑ j : Fin s, ∑ k : Fin t,
          (q j k * ((pMod : ℤ) * quotFloor j k) + q j k * uRes k) :=
        Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by
          rw [hfloor_eq j k, mul_add]
      rw [hstep]
      simp_rw [Finset.sum_add_distrib]
      congr 1
      · simp_rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
      · rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun k _ ↦ (Finset.sum_mul _ _ _).symm
    simp_rw [hq_sum, zero_mul, Finset.sum_const_zero, add_zero] at hS_rw
    exact ⟨_, hS_rw⟩
  let θ : Fin s → Fin t → ℝ := fun j k ↦ a k * ‖x j‖ ^ 2 - (⌊a k * ‖x j‖ ^ 2⌋ : ℝ)
  have hθ_nonneg : ∀ j k, 0 ≤ θ j k := fun j k ↦ sub_nonneg.mpr (Int.floor_le _)
  have hθ_lt_one : ∀ j k, θ j k < 1 := fun j k ↦ by
    dsimp only [θ]; linarith [Int.lt_floor_add_one (a k * ‖x j‖ ^ 2)]
  have hdiff_lt : |B' - (S : ℝ)| < B' := by
    have hdiff_eq : B' - (S : ℝ) = ∑ j : Fin s, ∑ k : Fin t, (q j k : ℝ) * θ j k := by
      rw [← hx_eq_B']; dsimp only [S, θ]; push_cast
      simp_rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
    have htri : |B' - (S : ℝ)| ≤ ∑ j : Fin s, ∑ k : Fin t, |(q j k : ℝ)| * θ j k := by
      rw [hdiff_eq]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
      rw [abs_mul, abs_of_nonneg (hθ_nonneg j k)]
    have hstrict : (∑ j : Fin s, ∑ k : Fin t, |(q j k : ℝ)| * θ j k) <
        ∑ j : Fin s, ∑ k : Fin t, |(q j k : ℝ)| := by
      refine Finset.sum_lt_sum (fun j _ ↦ Finset.sum_le_sum fun k _ ↦
        mul_le_of_le_one_right (abs_nonneg _) (hθ_lt_one j k).le) ⟨j₀, Finset.mem_univ j₀, ?_⟩
      refine Finset.sum_lt_sum (fun k _ ↦
        mul_le_of_le_one_right (abs_nonneg _) (hθ_lt_one j₀ k).le) ⟨k₀, Finset.mem_univ k₀, ?_⟩
      exact mul_lt_of_lt_one_right (abs_pos.mpr (Int.cast_ne_zero.mpr hqj₀k₀)) (hθ_lt_one j₀ k₀)
    have hQ_cast : (∑ j : Fin s, ∑ k : Fin t, |(q j k : ℝ)|) = (Q : ℝ) := by
      dsimp [Q]; push_cast; rfl
    exact (htri.trans_lt (hQ_cast ▸ hstrict)).trans hQ_lt
  obtain ⟨hlow, hhigh⟩ := abs_lt.mp hdiff_lt
  have hS_pos : 0 < S := Int.cast_pos (R := ℝ).mp (by linarith)
  have hS_lt_p : S < (pMod : ℤ) := Int.cast_lt (R := ℝ).mp (by linarith)
  exact not_le_of_gt hS_lt_p (Int.le_of_dvd hS_pos hdvd_S)

/-- For `3 ≤ m`, the unit-step line progression `ℓ_m` is not Euclidean Ramsey. -/
theorem not_isEuclideanRamsey_euclideanLineProg {m : ℕ} (hm : 3 ≤ m) :
    ¬ IsEuclideanRamsey (euclideanLineProg m) := fun hR ↦
  not_cospherical_euclideanLineProg hm (hR.cospherical (finite_euclideanLineProg m))

/-- **Szlam's orthogonal-product lemma**: if `X` is Euclidean Ramsey and `K` is finite, then there
exists `n : ℕ` such that `𝔼^n → (X, K)`. -/
theorem IsEuclideanRamsey.exists_euclideanRamseyArrow₂ {d₁ d₂ : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin d₁))} {K : Set (EuclideanSpace ℝ (Fin d₂))}
    (hX : IsEuclideanRamsey X) (hK : K.Finite) :
    ∃ n : ℕ, EuclideanRamseyArrow₂ n X K := by
  classical
  rcases K.eq_empty_or_nonempty with rfl | _
  · exact ⟨0, fun _ ↦ Or.inr ⟨∅, Set.areCongruent_empty, fun _ hy ↦ hy.elim⟩⟩
  · let FK : Finset (EuclideanSpace ℝ (Fin d₂)) := hK.toFinset
    let m : ℕ := FK.card
    let eK : Fin m ≃ FK := FK.equivFin.symm
    let z : Fin m → EuclideanSpace ℝ (Fin d₂) := fun j ↦ (eK j).val
    obtain ⟨n₀, hn₀⟩ := hX m
    refine ⟨n₀ + d₂, fun c ↦ ?_⟩
    by_cases hslice : ∃ u : EuclideanSpace ℝ (Fin n₀), ∀ j : Fin m, c (orthPair u (z j)) = 1
    · obtain ⟨u, hu⟩ := hslice
      let f := fun v : EuclideanSpace ℝ (Fin d₂) ↦ orthPair u v
      have hf : Isometry f := isometry_orthPair_right u
      refine Or.inr ⟨f '' K, Set.AreCongruent.of_isometry hf hf.injective, ?_⟩
      rintro _ ⟨v, hv, rfl⟩
      let j : Fin m := eK.symm ⟨v, hK.mem_toFinset.mpr hv⟩
      have hj : z j = v := congrArg Subtype.val (eK.apply_symm_apply _)
      simpa [f, hj] using hu j
    · push Not at hslice
      have h0 : ∀ u : EuclideanSpace ℝ (Fin n₀), ∃ j : Fin m, c (orthPair u (z j)) = 0 := by
        intro u
        obtain ⟨j, hj⟩ := hslice u
        exact ⟨j, by omega⟩
      choose c₀ hc₀ using h0
      obtain ⟨j₀, Y₀, hXY₀, hcY₀⟩ := hn₀ c₀
      let g := fun u : EuclideanSpace ℝ (Fin n₀) ↦ orthPair u (z j₀)
      have hg : Isometry g := isometry_orthPair_left (z j₀)
      refine Or.inl ⟨g '' Y₀, hXY₀.trans (Set.AreCongruent.of_isometry hg hg.injective), ?_⟩
      rintro _ ⟨u, hu, rfl⟩
      simpa [g, hcY₀ u hu] using hc₀ u

/-- Unconditional forward direction of the Conlon–Wu conjecture: if `X` is Euclidean Ramsey, then
for every `m : ℕ` there exists `n : ℕ` with `𝔼^n → (X, ℓ_m)`. -/
theorem IsEuclideanRamsey.forall_exists_euclideanRamseyArrow₂_lineProg {d : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin d))} (hX : IsEuclideanRamsey X) (m : ℕ) :
    ∃ n : ℕ, EuclideanRamseyArrow₂ n X (euclideanLineProg m) :=
  hX.exists_euclideanRamseyArrow₂ (finite_euclideanLineProg m)

end NecessityAndSzlam

section SubtransitivityAndConjectures

/-- A subset `T ⊆ EuclideanSpace ℝ (Fin N)` is **transitive** if ambient Euclidean isometries
stabilizing `T` act transitively on `T`. -/
def IsTransitiveEuclideanSet {N : ℕ} (T : Set (EuclideanSpace ℝ (Fin N))) : Prop :=
  ∀ x ∈ T, ∀ y ∈ T, ∃ g : EuclideanSpace ℝ (Fin N) ≃ᵢ EuclideanSpace ℝ (Fin N),
    g '' T = T ∧ g x = y

/-- Definitional equality for `Combinatorics.IsTransitiveEuclideanSet`. -/
theorem isTransitiveEuclideanSet_def {N : ℕ} (T : Set (EuclideanSpace ℝ (Fin N))) :
    IsTransitiveEuclideanSet T =
      ∀ x ∈ T, ∀ y ∈ T, ∃ g : EuclideanSpace ℝ (Fin N) ≃ᵢ EuclideanSpace ℝ (Fin N),
        g '' T = T ∧ g x = y := rfl

@[simp, grind =]
theorem isTransitiveEuclideanSet_iff {N : ℕ} {T : Set (EuclideanSpace ℝ (Fin N))} :
    IsTransitiveEuclideanSet T ↔
      ∀ x ∈ T, ∀ y ∈ T, ∃ g : EuclideanSpace ℝ (Fin N) ≃ᵢ EuclideanSpace ℝ (Fin N),
        g '' T = T ∧ g x = y := Iff.rfl

/-- `X ⊆ EuclideanSpace ℝ (Fin d)` is **subtransitive** if it is congruent to a subset of a finite
transitive Euclidean set in some ambient dimension `N`. -/
def IsSubtransitive {d : ℕ} (X : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∃ (N : ℕ) (T Y : Set (EuclideanSpace ℝ (Fin N))),
    T.Finite ∧ IsTransitiveEuclideanSet T ∧ Y ⊆ T ∧ X.AreCongruent Y

/-- Definitional equality for `Combinatorics.IsSubtransitive`. -/
theorem isSubtransitive_def {d : ℕ} (X : Set (EuclideanSpace ℝ (Fin d))) :
    IsSubtransitive X =
      ∃ (N : ℕ) (T Y : Set (EuclideanSpace ℝ (Fin N))),
        T.Finite ∧ IsTransitiveEuclideanSet T ∧ Y ⊆ T ∧ X.AreCongruent Y := rfl

@[simp, grind =]
theorem isSubtransitive_iff {d : ℕ} {X : Set (EuclideanSpace ℝ (Fin d))} :
    IsSubtransitive X ↔
      ∃ (N : ℕ) (T Y : Set (EuclideanSpace ℝ (Fin N))),
        T.Finite ∧ IsTransitiveEuclideanSet T ∧ Y ⊆ T ∧ X.AreCongruent Y := Iff.rfl

/-- Every finite transitive subset of `EuclideanSpace ℝ (Fin N)` is cospherical around its
centroid. -/
theorem IsTransitiveEuclideanSet.cospherical {N : ℕ} {T : Set (EuclideanSpace ℝ (Fin N))}
    (hfin : T.Finite) (hT : IsTransitiveEuclideanSet T) :
    EuclideanGeometry.Cospherical T := by
  classical
  rcases T.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · exact EuclideanGeometry.cospherical_empty
  · let FT : Finset (EuclideanSpace ℝ (Fin N)) := hfin.toFinset
    have hx₀_FT : x₀ ∈ FT := hfin.mem_toFinset.mpr hx₀
    have hcard_pos : 0 < (FT.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨x₀, hx₀_FT⟩)
    let q : EuclideanSpace ℝ (Fin N) := (FT.card : ℝ)⁻¹ • ∑ z ∈ FT, z
    have hcent_zero : ∑ z ∈ FT, (z - q) = 0 := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ]
      dsimp only [q]
      rw [smul_smul, mul_inv_cancel₀ hcard_pos.ne', one_smul, sub_self]
    have hident : ∀ x : EuclideanSpace ℝ (Fin N),
        ∑ z ∈ FT, ‖x - z‖ ^ 2 = (FT.card : ℝ) * ‖x - q‖ ^ 2 + ∑ z ∈ FT, ‖z - q‖ ^ 2 := fun x ↦ by
      have horth : ∑ z ∈ FT, ⟪x - q, z - q⟫_ℝ = 0 := by
        rw [← inner_sum, hcent_zero, inner_zero_right]
      calc
        ∑ z ∈ FT, ‖x - z‖ ^ 2
            = ∑ z ∈ FT, (‖x - q‖ ^ 2 - 2 * ⟪x - q, z - q⟫_ℝ + ‖z - q‖ ^ 2) :=
                Finset.sum_congr rfl fun z _ ↦ by
                  rw [← sub_sub_sub_cancel_right x z q, norm_sub_sq_real]
        _ = (∑ _ ∈ FT, ‖x - q‖ ^ 2) - 2 * (∑ z ∈ FT, ⟪x - q, z - q⟫_ℝ) +
              ∑ z ∈ FT, ‖z - q‖ ^ 2 := by
              rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
        _ = (FT.card : ℝ) * ‖x - q‖ ^ 2 + ∑ z ∈ FT, ‖z - q‖ ^ 2 := by
              rw [Finset.sum_const, nsmul_eq_mul, horth]; ring
    rw [EuclideanGeometry.cospherical_iff_isSpherical, Set.isSpherical_def]
    refine ⟨q, ‖x₀ - q‖ ^ 2, (Set.isSphericalOn_def T q _).mpr fun x hx ↦ ?_⟩
    obtain ⟨g, hgT, hgx₀⟩ := hT x₀ hx₀ x hx
    have hmap_FT : FT.map g.toEquiv.toEmbedding = FT := by
      ext z
      simp only [Finset.mem_map, Equiv.coe_toEmbedding]
      constructor
      · rintro ⟨w, hw, rfl⟩
        have hwT : w ∈ T := hfin.mem_toFinset.mp hw
        exact hfin.mem_toFinset.mpr (hgT ▸ ⟨w, hwT, rfl⟩)
      · intro hz
        have hz' : z ∈ g '' T := hgT.symm ▸ hfin.mem_toFinset.mp hz
        rcases hz' with ⟨w, hwT, rfl⟩
        exact ⟨w, hfin.mem_toFinset.mpr hwT, rfl⟩
    have hsum_eq : ∑ z ∈ FT, ‖x - z‖ ^ 2 = ∑ w ∈ FT, ‖x₀ - w‖ ^ 2 := by
      calc
        ∑ z ∈ FT, ‖x - z‖ ^ 2
            = ∑ z ∈ FT.map g.toEquiv.toEmbedding, ‖g x₀ - z‖ ^ 2 := by rw [hmap_FT, hgx₀]
        _ = ∑ w ∈ FT, ‖g x₀ - g w‖ ^ 2 := by simp
        _ = ∑ w ∈ FT, ‖x₀ - w‖ ^ 2 := Finset.sum_congr rfl fun w _ ↦ by
              rw [← dist_eq_norm, ← dist_eq_norm, g.dist_eq]
    have hlin := (hident x).symm.trans (hsum_eq.trans (hident x₀))
    exact mul_left_cancel₀ hcard_pos.ne' (by linarith)

/-- Every subtransitive Euclidean configuration is cospherical. -/
theorem IsSubtransitive.cospherical {d : ℕ} {X : Set (EuclideanSpace ℝ (Fin d))}
    (hX : IsSubtransitive X) : EuclideanGeometry.Cospherical X := by
  rcases hX with ⟨N, T, Y, hfin, hT, hYT, hXY⟩
  exact hXY.cospherical_iff.mpr ((hT.cospherical hfin).subset hYT)

/-- Congruence invariance of `Combinatorics.IsSubtransitive`. -/
theorem isSubtransitive_congr_iff {d₁ d₂ : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin d₁))} {Y : Set (EuclideanSpace ℝ (Fin d₂))}
    (h : X.AreCongruent Y) : IsSubtransitive X ↔ IsSubtransitive Y :=
  ⟨fun ⟨N, T, Z, hfin, hT, hZT, hXZ⟩ ↦ ⟨N, T, Z, hfin, hT, hZT, h.symm.trans hXZ⟩,
    fun ⟨N, T, Z, hfin, hT, hZT, hYZ⟩ ↦ ⟨N, T, Z, hfin, hT, hZT, h.trans hYZ⟩⟩

/-- Subset heredity of `Combinatorics.IsSubtransitive`. -/
theorem IsSubtransitive.subset {d : ℕ} {X X' : Set (EuclideanSpace ℝ (Fin d))}
    (hsub : X' ⊆ X) (h : IsSubtransitive X) : IsSubtransitive X' := by
  rcases h with ⟨N, T, Y, hfin, hT, hYT, hXY⟩
  obtain ⟨Y', hY'Y, hX'Y'⟩ := hXY.exists_subset hsub
  exact ⟨N, T, Y', hfin, hT, hY'Y.trans hYT, hX'Y'⟩

/-- For `3 ≤ m`, the unit-step line progression `ℓ_m` is not subtransitive. -/
theorem not_isSubtransitive_euclideanLineProg {m : ℕ} (hm : 3 ≤ m) :
    ¬ IsSubtransitive (euclideanLineProg m) := fun hsub ↦
  not_cospherical_euclideanLineProg hm hsub.cospherical

/-- **Spherical sets conjecture** (Erdős–Graham–Montgomery–Rothschild–Spencer–Straus, open): a
finite `X ⊆ EuclideanSpace ℝ (Fin d)` is Euclidean Ramsey if and only if it is cospherical. -/
def SphericalSetsRamseyConjecture : Prop :=
  ∀ (d : ℕ) (X : Set (EuclideanSpace ℝ (Fin d))),
    X.Finite → (IsEuclideanRamsey X ↔ EuclideanGeometry.Cospherical X)

/-- Definitional equality for `Combinatorics.SphericalSetsRamseyConjecture`. -/
theorem sphericalSetsRamseyConjecture_def :
    SphericalSetsRamseyConjecture =
      ∀ (d : ℕ) (X : Set (EuclideanSpace ℝ (Fin d))),
        X.Finite → (IsEuclideanRamsey X ↔ EuclideanGeometry.Cospherical X) := rfl

/-- Equivalence reducing `Combinatorics.SphericalSetsRamseyConjecture` to sufficiency of
cosphericality, using `Combinatorics.IsEuclideanRamsey.cospherical` for necessity. -/
theorem sphericalSetsRamseyConjecture_iff :
    SphericalSetsRamseyConjecture ↔
      ∀ (d : ℕ) (X : Set (EuclideanSpace ℝ (Fin d))),
        X.Finite → EuclideanGeometry.Cospherical X → IsEuclideanRamsey X :=
  ⟨fun h d X hfin hsph ↦ (h d X hfin).mpr hsph,
    fun h d X hfin ↦ ⟨fun hR ↦ hR.cospherical hfin, h d X hfin⟩⟩

/-- **Subtransitive sets conjecture** (Leader–Russell–Walters, open): a finite configuration
`X ⊆ EuclideanSpace ℝ (Fin d)` is Euclidean Ramsey if and only if it is subtransitive. -/
def SubtransitiveRamseyConjecture : Prop :=
  ∀ (d : ℕ) (X : Set (EuclideanSpace ℝ (Fin d))),
    X.Finite → (IsEuclideanRamsey X ↔ IsSubtransitive X)

/-- Definitional equality for `Combinatorics.SubtransitiveRamseyConjecture`. -/
theorem subtransitiveRamseyConjecture_def :
    SubtransitiveRamseyConjecture =
      ∀ (d : ℕ) (X : Set (EuclideanSpace ℝ (Fin d))),
        X.Finite → (IsEuclideanRamsey X ↔ IsSubtransitive X) := rfl

/-- Equivalence characterization of `Combinatorics.SubtransitiveRamseyConjecture`. -/
@[simp, grind =]
theorem subtransitiveRamseyConjecture_iff :
    SubtransitiveRamseyConjecture ↔
      ∀ (d : ℕ) (X : Set (EuclideanSpace ℝ (Fin d))),
        X.Finite → (IsEuclideanRamsey X ↔ IsSubtransitive X) := Iff.rfl

/-- **Conlon–Wu line-progression Ramsey conjecture** (open): a finite configuration
`X ⊆ EuclideanSpace ℝ (Fin d)` is Euclidean Ramsey if and only if for every `m : ℕ` there exists
`n : ℕ` such that `𝔼^n → (X, ℓ_m)`. -/
def ConlonWuLineRamseyConjecture : Prop :=
  ∀ (d : ℕ) (X : Set (EuclideanSpace ℝ (Fin d))),
    X.Finite →
      (IsEuclideanRamsey X ↔ ∀ m : ℕ, ∃ n : ℕ, EuclideanRamseyArrow₂ n X (euclideanLineProg m))

/-- Definitional equality for `Combinatorics.ConlonWuLineRamseyConjecture`. -/
theorem conlonWuLineRamseyConjecture_def :
    ConlonWuLineRamseyConjecture =
      ∀ (d : ℕ) (X : Set (EuclideanSpace ℝ (Fin d))),
        X.Finite →
          (IsEuclideanRamsey X ↔
            ∀ m : ℕ, ∃ n : ℕ, EuclideanRamseyArrow₂ n X (euclideanLineProg m)) := rfl

/-- Equivalence reducing `Combinatorics.ConlonWuLineRamseyConjecture` to its reverse implication,
using Szlam's product lemma for the forward direction. -/
theorem conlonWuLineRamseyConjecture_iff :
    ConlonWuLineRamseyConjecture ↔
      ∀ (d : ℕ) (X : Set (EuclideanSpace ℝ (Fin d))),
        X.Finite →
          (∀ m : ℕ, ∃ n : ℕ, EuclideanRamseyArrow₂ n X (euclideanLineProg m)) →
            IsEuclideanRamsey X :=
  ⟨fun h d X hfin hline ↦ (h d X hfin).mpr hline,
    fun h d X hfin ↦ ⟨IsEuclideanRamsey.forall_exists_euclideanRamseyArrow₂_lineProg, h d X hfin⟩⟩

/-- Conditional consequence: under `Combinatorics.ConlonWuLineRamseyConjecture`, every finite
non-cospherical set `X` admits `m : ℕ` such that `𝔼^n ↛ (X, ℓ_m)` for all `n : ℕ`. -/
theorem exists_not_euclideanRamseyArrow₂_lineProg_of_conlonWu
    (hCW : ConlonWuLineRamseyConjecture) {d : ℕ} {X : Set (EuclideanSpace ℝ (Fin d))}
    (hfin : X.Finite) (hns : ¬ EuclideanGeometry.Cospherical X) :
    ∃ m : ℕ, ∀ n : ℕ, ¬ EuclideanRamseyArrow₂ n X (euclideanLineProg m) := by
  have hnotR : ¬ IsEuclideanRamsey X := fun hR ↦ hns (hR.cospherical hfin)
  have hnotLine : ¬ ∀ m : ℕ, ∃ n : ℕ, EuclideanRamseyArrow₂ n X (euclideanLineProg m) :=
    fun hline ↦ hnotR ((hCW d X hfin).mpr hline)
  push Not at hnotLine
  exact hnotLine

/-- The empty configuration in `EuclideanSpace ℝ (Fin d)` is subtransitive. -/
theorem isSubtransitive_empty (d : ℕ) :
    IsSubtransitive (∅ : Set (EuclideanSpace ℝ (Fin d))) :=
  ⟨0, ∅, ∅, Set.finite_empty, fun _ hx ↦ hx.elim, Set.Subset.rfl, Set.areCongruent_empty⟩

private lemma image_isometryEquiv_refl {E : Type*} [PseudoEMetricSpace E] (S : Set E) :
    (IsometryEquiv.refl E) '' S = S := by
  ext y
  exact ⟨fun ⟨x, hx, hxy⟩ ↦ hxy ▸ hx, fun hy ↦ ⟨y, hy, rfl⟩⟩

/-- Every singleton `{x}` in `EuclideanSpace ℝ (Fin d)` is subtransitive. -/
theorem isSubtransitive_singleton {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    IsSubtransitive ({x} : Set (EuclideanSpace ℝ (Fin d))) :=
  ⟨0, {0}, {0}, Set.finite_singleton 0,
    fun _ hu _ hv ↦ ⟨IsometryEquiv.refl _, image_isometryEquiv_refl _,
      (Set.mem_singleton_iff.mp hu).trans (Set.mem_singleton_iff.mp hv).symm⟩,
    Set.Subset.rfl, Set.areCongruent_singleton x 0⟩

/-- Every two-point configuration `{x₀, x₁}` in `EuclideanSpace ℝ (Fin d)` is subtransitive,
witnessed in `EuclideanSpace ℝ (Fin 1)` via reflection swapping `0` and `dist x₀ x₁`. -/
theorem isSubtransitive_pair {d : ℕ} (x₀ x₁ : EuclideanSpace ℝ (Fin d)) :
    IsSubtransitive ({x₀, x₁} : Set (EuclideanSpace ℝ (Fin d))) := by
  by_cases hxx : x₀ = x₁
  · subst hxx; simpa using isSubtransitive_singleton x₀
  · let p₁ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (dist x₀ x₁)
    let T : Set (EuclideanSpace ℝ (Fin 1)) := {0, p₁}
    let reflIso : EuclideanSpace ℝ (Fin 1) ≃ᵢ EuclideanSpace ℝ (Fin 1) :=
      (IsometryEquiv.neg (EuclideanSpace ℝ (Fin 1))).trans (IsometryEquiv.vaddConst p₁)
    have hrefl_apply (z : EuclideanSpace ℝ (Fin 1)) : reflIso z = p₁ - z := by
      simp [reflIso, sub_eq_add_neg, add_comm]
    have hrefl_T : reflIso '' T = T := by
      simp [T, hrefl_apply, Set.pair_comm]
    have hT_trans : IsTransitiveEuclideanSet T := by
      rintro u (rfl | rfl) v (rfl | rfl)
      · exact ⟨IsometryEquiv.refl _, image_isometryEquiv_refl _, rfl⟩
      · exact ⟨reflIso, hrefl_T, by simp [hrefl_apply]⟩
      · exact ⟨reflIso, hrefl_T, by simp [hrefl_apply]⟩
      · exact ⟨IsometryEquiv.refl _, image_isometryEquiv_refl _, rfl⟩
    have hd : dist x₀ x₁ = dist (0 : EuclideanSpace ℝ (Fin 1)) p₁ := by
      have h0 : (0 : EuclideanSpace ℝ (Fin 1)) = EuclideanSpace.single 0 0 := by ext i; simp
      rw [h0, dist_single_fin1, zero_sub, abs_neg, abs_of_nonneg dist_nonneg]
    exact ⟨1, T, T, (Set.finite_singleton p₁).insert 0, hT_trans, Set.Subset.rfl,
      Set.areCongruent_pair_of_dist_eq hd⟩

end SubtransitivityAndConjectures

end Combinatorics
