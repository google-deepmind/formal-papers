module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.lpSpace

import Mathlib.Analysis.Normed.Module.DoubleDual

/-!
# The 4-Ball Intersection Property and Canonical `ℓ^∞` Embeddings

This module develops the finite ball intersection property
(`PaperLib.Analysis.Normed.L1Predual.HasBallIntersectionProperty`), Lindenstrauss's 4-ball
intersection property (`PaperLib.Analysis.Normed.L1Predual.HasFourBallIntersectionProperty`), and
the canonical isometric embedding of any real seminormed space into an `ℓ^∞` space over its dual
unit ball (`PaperLib.Analysis.Normed.L1Predual.evalLpInftyLi`).

Using the coordinate supremum-of-left-endpoints formula `i ↦ sup_k (x_k i - r_k)`, we prove under
standard Lean axioms that `ℝ`, finite supremum spaces `PiLp ∞ (fun _: α ↦ ℝ)`, and arbitrary real
sequence spaces `lp (fun _: α ↦ ℝ) ⊤` satisfy the $n$-ball intersection property for every
`n: ℕ` (and in particular `HasFourBallIntersectionProperty`). We also exhibit two `[Nontrivial]`
counterexamples: the Euclidean plane `EuclideanSpace ℝ (Fin 2)` and the zero-sum hyperplane inside
`PiLp ∞ (Fin 3)` (showing that closed subspaces of an $L_1$-predual need not inherit the 4-ball
intersection property).

## Main definitions

* `PaperLib.Analysis.Normed.L1Predual.HasBallIntersectionProperty`: the $n$-ball intersection
  property on pseudometric spaces.
* `PaperLib.Analysis.Normed.L1Predual.HasFourBallIntersectionProperty`: Lindenstrauss's 4-ball
  intersection property on pseudometric spaces.
* `PaperLib.Analysis.Normed.L1Predual.evalLpInftyLi`: canonical linear isometry from any real
  seminormed space `X` into `lp (fun _: Metric.closedBall (0: StrongDual ℝ X) 1 ↦ ℝ) ⊤`.

## Main results

* `PaperLib.Analysis.Normed.L1Predual.hasBallIntersectionProperty_def`,
  `PaperLib.Analysis.Normed.L1Predual.hasFourBallIntersectionProperty_def`,
  `PaperLib.Analysis.Normed.L1Predual.hasBallIntersectionProperty_four_iff`,
  `PaperLib.Analysis.Normed.L1Predual.hasFourBallIntersectionProperty_iff_forall_pos`: equational,
  positivity, and 4-ball equivalences.
* `PaperLib.Analysis.Normed.L1Predual.HasBallIntersectionProperty.of_isometry_surjective`,
  `PaperLib.Analysis.Normed.L1Predual.HasFourBallIntersectionProperty.of_isometry_surjective`,
  `PaperLib.Analysis.Normed.L1Predual.hasFourBallIntersectionProperty_congr_isometric`,
  `PaperLib.Analysis.Normed.L1Predual.hasFourBallIntersectionProperty_congr_linearIsometryEquiv`:
  invariance under surjective isometries and linear isometric equivalences across universes.
* `PaperLib.Analysis.Normed.L1Predual.real_hasBallIntersectionProperty`,
  `PaperLib.Analysis.Normed.L1Predual.real_hasFourBallIntersectionProperty`,
  `PaperLib.Analysis.Normed.L1Predual.lp_hasBallIntersectionProperty_top`,
  `PaperLib.Analysis.Normed.L1Predual.lp_hasFourBallIntersectionProperty_top`,
  `PaperLib.Analysis.Normed.L1Predual.piLp_hasBallIntersectionProperty_top`,
  `PaperLib.Analysis.Normed.L1Predual.piLp_hasFourBallIntersectionProperty_top`: positive witnesses
  for `ℝ`, `lp _ ⊤`, and `PiLp ∞`.
* `PaperLib.Analysis.Normed.L1Predual.evalLpInftyLi_apply`: pointwise evaluation of the canonical
  `ℓ^∞` embedding.
* `PaperLib.Analysis.Normed.L1Predual.not_hasFourBallIntersectionProperty_euclidean_two`,
  `PaperLib.Analysis.Normed.L1Predual.not_hasFourBallIntersectionProperty_ker_sum_piLp_top`:
  `[Nontrivial]` negative witnesses.

## Source correspondence

* —
  `PaperLib.Analysis.Normed.L1Predual.HasFourBallIntersectionProperty`,
  `PaperLib.Analysis.Normed.L1Predual.lp_hasFourBallIntersectionProperty_top`,
  `PaperLib.Analysis.Normed.L1Predual.evalLpInftyLi`.
* — `PaperLib.Analysis.Normed.L1Predual.HasBallIntersectionProperty`,
  `PaperLib.Analysis.Normed.L1Predual.HasFourBallIntersectionProperty`,
  `PaperLib.Analysis.Normed.L1Predual.hasBallIntersectionProperty_four_iff`,
  `PaperLib.Analysis.Normed.L1Predual.hasFourBallIntersectionProperty_iff_forall_pos`.
* —
  `PaperLib.Analysis.Normed.L1Predual.real_hasFourBallIntersectionProperty`,
  `PaperLib.Analysis.Normed.L1Predual.lp_hasFourBallIntersectionProperty_top`,
  `PaperLib.Analysis.Normed.L1Predual.piLp_hasFourBallIntersectionProperty_top`,
  `PaperLib.Analysis.Normed.L1Predual.evalLpInftyLi`.
* —
  `PaperLib.Analysis.Normed.L1Predual.not_hasFourBallIntersectionProperty_euclidean_two`,
  `PaperLib.Analysis.Normed.L1Predual.not_hasFourBallIntersectionProperty_ker_sum_piLp_top`.

## References

* J. Lindenstrauss, *Extension of compact operators*, Mem. Amer. Math. Soc. **48** (1964),
  DOI: `10.1090/memo/0048`.
* A. J. Lazar and J. Lindenstrauss, *Banach spaces whose duals are $L_1$ spaces and their
  representing matrices*, Acta Math. **126** (1971), 165–193, DOI: `10.1007/bf02392030`.
* H. E. Lacey, *The Isometric Theory of Classical Banach Spaces*, Grundlehren **208**,
  Springer (1974), DOI: `10.1007/978-3-642-65762-7`.
* Å. Lima, *Intersection properties of balls and subspaces in Banach spaces*,
  Trans. Amer. Math. Soc. **227** (1977), 1–62, DOI: `10.1090/s0002-9947-1977-0430747-4`.
* J. Lindenstrauss and L. Tzafriri, *Classical Banach Spaces I*, Ergebnisse **92**,
  Springer (1977), DOI: `10.1007/978-3-642-66557-8`.
* P. Harmand, D. Werner, and W. Werner, *M-Ideals in Banach Spaces and Banach Algebras*,
  Lecture Notes in Math. **1547**, Springer (1993), DOI: `10.1007/bfb0084355`.
* Abraham Rueda Zoca, *A characterisation of $L_1$-preduals in terms of extending Lipschitz
  maps*, arXiv:2104.06738 (2021) (source licensed under CC BY 4.0).
-/

public section

open Metric Set
open scoped ENNReal Finset

namespace PaperLib.Analysis.Normed.L1Predual

section DefinitionsAndAPI

/-- A pseudometric space `X` satisfies the *`n`-ball intersection property* if every family of
`n` pairwise intersecting closed balls of nonnegative radii has nonempty total intersection. -/
@[expose] def HasBallIntersectionProperty (X : Type*) [PseudoMetricSpace X] (n : ℕ) : Prop :=
  ∀ (x : Fin n → X) (r : Fin n → ℝ),
    (∀ i : Fin n, 0 ≤ r i) →
    (∀ i j : Fin n, i ≠ j → (closedBall (x i) (r i) ∩ closedBall (x j) (r j)).Nonempty) →
    (⋂ i : Fin n, closedBall (x i) (r i)).Nonempty

/-- Explicit equational unfolding of
`PaperLib.Analysis.Normed.L1Predual.HasBallIntersectionProperty`. -/
lemma hasBallIntersectionProperty_def (X : Type*) [PseudoMetricSpace X] (n : ℕ) :
    HasBallIntersectionProperty X n =
      (∀ (x : Fin n → X) (r : Fin n → ℝ),
        (∀ i : Fin n, 0 ≤ r i) →
        (∀ i j : Fin n, i ≠ j → (closedBall (x i) (r i) ∩ closedBall (x j) (r j)).Nonempty) →
        (⋂ i : Fin n, closedBall (x i) (r i)).Nonempty) :=
  rfl

/-- A pseudometric space `X` satisfies the *4-ball intersection property* (Lindenstrauss) if every
family of four pairwise intersecting closed balls in `X` has nonempty total intersection. -/
@[expose] def HasFourBallIntersectionProperty (X : Type*) [PseudoMetricSpace X] : Prop :=
  ∀ (x : Fin 4 → X) (r : Fin 4 → ℝ),
    (∀ i j : Fin 4, i ≠ j → (closedBall (x i) (r i) ∩ closedBall (x j) (r j)).Nonempty) →
    (⋂ i : Fin 4, closedBall (x i) (r i)).Nonempty

/-- Explicit equational unfolding of
`PaperLib.Analysis.Normed.L1Predual.HasFourBallIntersectionProperty`. -/
lemma hasFourBallIntersectionProperty_def (X : Type*) [PseudoMetricSpace X] :
    HasFourBallIntersectionProperty X =
      (∀ (x : Fin 4 → X) (r : Fin 4 → ℝ),
        (∀ i j : Fin 4, i ≠ j → (closedBall (x i) (r i) ∩ closedBall (x j) (r j)).Nonempty) →
        (⋂ i : Fin 4, closedBall (x i) (r i)).Nonempty) :=
  rfl

/-- For `n = 4`, `HasBallIntersectionProperty X 4` is equivalent to
`HasFourBallIntersectionProperty X`: pairwise intersection already forces all four radii to be
nonnegative. -/
theorem hasBallIntersectionProperty_four_iff (X : Type*) [PseudoMetricSpace X] :
    HasBallIntersectionProperty X 4 ↔ HasFourBallIntersectionProperty X := by
  constructor
  · intro h x r hpair
    refine h x r (fun i ↦ ?_) hpair
    let j : Fin 4 := ⟨(i.val + 1) % 4, Nat.mod_lt _ (by omega)⟩
    have hij : i ≠ j := by
      intro heq
      have hval := congrArg Fin.val heq
      dsimp [j] at hval
      omega
    obtain ⟨y, hy, -⟩ := hpair i j hij
    exact dist_nonneg.trans (mem_closedBall.mp hy)
  · intro h x r _ hpair
    exact h x r hpair

/-- On a metric space `X`, `HasFourBallIntersectionProperty X` is equivalent to checking only
four-tuples of pairwise intersecting closed balls with strictly positive radii. -/
theorem hasFourBallIntersectionProperty_iff_forall_pos (X : Type*) [MetricSpace X] :
    HasFourBallIntersectionProperty X ↔
      ∀ (x : Fin 4 → X) (r : Fin 4 → ℝ),
        (∀ i : Fin 4, 0 < r i) →
        (∀ i j : Fin 4, i ≠ j → (closedBall (x i) (r i) ∩ closedBall (x j) (r j)).Nonempty) →
        (⋂ i : Fin 4, closedBall (x i) (r i)).Nonempty := by
  constructor
  · intro h x r _ hpair
    exact h x r hpair
  · intro h x r hpair
    by_cases hpos : ∀ i : Fin 4, 0 < r i
    · exact h x r hpos hpair
    · push Not at hpos
      obtain ⟨i₀, hi₀⟩ := hpos
      have hr0 : r i₀ = 0 := by
        let j : Fin 4 := ⟨(i₀.val + 1) % 4, Nat.mod_lt _ (by omega)⟩
        have hij : i₀ ≠ j := by
          intro heq
          have hval := congrArg Fin.val heq
          dsimp [j] at hval
          omega
        obtain ⟨y, hy, -⟩ := hpair i₀ j hij
        exact le_antisymm hi₀ (dist_nonneg.trans (mem_closedBall.mp hy))
      refine ⟨x i₀, mem_iInter.mpr fun j ↦ ?_⟩
      by_cases hij : j = i₀
      · subst hij
        simp [hr0]
      · obtain ⟨y, hyi, hyj⟩ := hpair i₀ j (Ne.symm hij)
        rw [hr0, closedBall_zero, mem_singleton_iff] at hyi
        subst hyi
        exact hyj

end DefinitionsAndAPI

section IsometryInvariance

/-- A surjective isometry preserves `HasBallIntersectionProperty X n` across arbitrary
universes. -/
theorem HasBallIntersectionProperty.of_isometry_surjective {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] {f : X → Y} {n : ℕ} (hX : HasBallIntersectionProperty X n)
    (hf : Isometry f) (hsurj : Function.Surjective f) : HasBallIntersectionProperty Y n := by
  intro y r hr hpair
  choose x hx using fun i ↦ hsurj (y i)
  have hpairX : ∀ i j : Fin n, i ≠ j →
      (closedBall (x i) (r i) ∩ closedBall (x j) (r j)).Nonempty := by
    intro i j hij
    obtain ⟨w, hwi, hwj⟩ := hpair i j hij
    obtain ⟨z, rfl⟩ := hsurj w
    refine ⟨z, ?_, ?_⟩
    · change dist z (x i) ≤ r i
      simpa only [← hf.dist_eq, hx i] using mem_closedBall.mp hwi
    · change dist z (x j) ≤ r j
      simpa only [← hf.dist_eq, hx j] using mem_closedBall.mp hwj
  obtain ⟨z, hz⟩ := hX x r hr hpairX
  refine ⟨f z, mem_iInter.mpr fun i ↦ ?_⟩
  rw [mem_closedBall, ← hx i, hf.dist_eq]
  exact mem_closedBall.mp (mem_iInter.mp hz i)

/-- A surjective isometry preserves `HasFourBallIntersectionProperty` across arbitrary
universes. -/
theorem HasFourBallIntersectionProperty.of_isometry_surjective {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] {f : X → Y} (hX : HasFourBallIntersectionProperty X)
    (hf : Isometry f) (hsurj : Function.Surjective f) :
    HasFourBallIntersectionProperty Y := by
  rw [← hasBallIntersectionProperty_four_iff] at hX ⊢
  exact hX.of_isometry_surjective hf hsurj

/-- Isometric pseudometric spaces simultaneously satisfy or fail
`HasFourBallIntersectionProperty`. -/
theorem hasFourBallIntersectionProperty_congr_isometric {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] (e : X ≃ᵢ Y) :
    HasFourBallIntersectionProperty X ↔ HasFourBallIntersectionProperty Y :=
  ⟨fun hX ↦ hX.of_isometry_surjective e.isometry e.surjective,
    fun hY ↦ hY.of_isometry_surjective e.symm.isometry e.symm.surjective⟩

/-- Linearly isometric real normed spaces simultaneously satisfy or fail
`HasFourBallIntersectionProperty`. -/
theorem hasFourBallIntersectionProperty_congr_linearIsometryEquiv {X Y : Type*}
    [SeminormedAddCommGroup X] [NormedSpace ℝ X] [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    (e : X ≃ₗᵢ[ℝ] Y) :
    HasFourBallIntersectionProperty X ↔ HasFourBallIntersectionProperty Y :=
  ⟨fun hX ↦ hX.of_isometry_surjective e.isometry e.surjective,
    fun hY ↦ hY.of_isometry_surjective e.symm.isometry e.symm.surjective⟩

end IsometryInvariance

section PositiveWitnesses

private lemma real_closedBall_pair_le {a b ra rb : ℝ}
    (h : (closedBall a ra ∩ closedBall b rb).Nonempty) : a - ra ≤ b + rb := by
  obtain ⟨w, hwa, hwb⟩ := h
  rw [mem_closedBall, Real.dist_eq, abs_sub_le_iff] at hwa hwb
  linarith

/-- `ℝ` satisfies `HasBallIntersectionProperty ℝ n` for every `n : ℕ`. -/
theorem real_hasBallIntersectionProperty (n : ℕ) : HasBallIntersectionProperty ℝ n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · intro x r _ _
    refine ⟨0, mem_iInter.mpr fun i ↦ Fin.elim0 i⟩
  · intro x r hr hpair
    have hne : (Finset.univ : Finset (Fin n)).Nonempty :=
      ⟨⟨0, hn⟩, Finset.mem_univ _⟩
    let z : ℝ := Finset.univ.sup' hne (fun i ↦ x i - r i)
    refine ⟨z, mem_iInter.mpr fun j ↦ ?_⟩
    rw [mem_closedBall, Real.dist_eq, abs_sub_le_iff]
    constructor
    · have hle : z ≤ x j + r j := by
        refine Finset.sup'_le hne _ fun i _ ↦ ?_
        by_cases hij : i = j
        · subst hij
          linarith [hr i]
        · exact real_closedBall_pair_le (hpair i j hij)
      linarith
    · have hle : x j - r j ≤ z := Finset.le_sup' (fun i ↦ x i - r i) (Finset.mem_univ j)
      linarith

/-- `ℝ` satisfies the 4-ball intersection property. -/
theorem real_hasFourBallIntersectionProperty : HasFourBallIntersectionProperty ℝ :=
  (hasBallIntersectionProperty_four_iff ℝ).mp (real_hasBallIntersectionProperty 4)

/-- Every real supremum sequence space `lp (fun _ : α ↦ ℝ) ⊤` satisfies
`HasBallIntersectionProperty _ n` for every `n : ℕ`. -/
theorem lp_hasBallIntersectionProperty_top (α : Type*) (n : ℕ) :
    HasBallIntersectionProperty (lp (fun _ : α ↦ ℝ) ⊤) n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · intro x r _ _
    refine ⟨0, mem_iInter.mpr fun i ↦ Fin.elim0 i⟩
  · intro x r hr hpair
    have hne : (Finset.univ : Finset (Fin n)).Nonempty :=
      ⟨⟨0, hn⟩, Finset.mem_univ _⟩
    let i₀ : Fin n := ⟨0, hn⟩
    let zFun : α → ℝ := fun γ ↦ Finset.univ.sup' hne (fun i ↦ x i γ - r i)
    have hcoord_pair : ∀ (i j : Fin n) (γ : α), x i γ - r i ≤ x j γ + r j := by
      intro i j γ
      by_cases hij : i = j
      · subst hij
        linarith [hr i]
      · obtain ⟨w, hwi, hwj⟩ := hpair i j hij
        have hwiγ : |w γ - x i γ| ≤ r i := by
          have h := lp.norm_apply_le_norm ENNReal.top_ne_zero (w - x i) γ
          rw [FunLike.coe_sub, Pi.sub_apply, Real.norm_eq_abs, ← dist_eq_norm] at h
          exact h.trans (mem_closedBall.mp hwi)
        have hwjγ : |w γ - x j γ| ≤ r j := by
          have h := lp.norm_apply_le_norm ENNReal.top_ne_zero (w - x j) γ
          rw [FunLike.coe_sub, Pi.sub_apply, Real.norm_eq_abs, ← dist_eq_norm] at h
          exact h.trans (mem_closedBall.mp hwj)
        rw [abs_sub_le_iff] at hwiγ hwjγ
        linarith
    have hcoord_le : ∀ (j : Fin n) (γ : α), |zFun γ - x j γ| ≤ r j := by
      intro j γ
      refine abs_sub_le_iff.mpr ⟨?_, ?_⟩
      · have hle : zFun γ ≤ x j γ + r j :=
          Finset.sup'_le hne _ fun i _ ↦ hcoord_pair i j γ
        linarith
      · have hge : x j γ - r j ≤ zFun γ :=
          Finset.le_sup' (fun i ↦ x i γ - r i) (Finset.mem_univ j)
        linarith
    have hmem : Memℓp zFun ⊤ := by
      refine memℓp_infty ⟨‖x i₀‖ + r i₀, ?_⟩
      rintro _ ⟨γ, rfl⟩
      have hsub := hcoord_le i₀ γ
      have hxi : |x i₀ γ| ≤ ‖x i₀‖ := by
        simpa only [Real.norm_eq_abs] using lp.norm_apply_le_norm ENNReal.top_ne_zero (x i₀) γ
      have htri : |zFun γ| ≤ |zFun γ - x i₀ γ| + |x i₀ γ| := by
        simpa only [sub_add_cancel] using abs_add_le (zFun γ - x i₀ γ) (x i₀ γ)
      calc ‖zFun γ‖
        _ = |zFun γ| := Real.norm_eq_abs _
        _ ≤ |zFun γ - x i₀ γ| + |x i₀ γ| := htri
        _ ≤ r i₀ + ‖x i₀‖ := add_le_add hsub hxi
        _ = ‖x i₀‖ + r i₀ := add_comm _ _
    let z : lp (fun _ : α ↦ ℝ) ⊤ := ⟨zFun, hmem⟩
    refine ⟨z, mem_iInter.mpr fun j ↦ ?_⟩
    rw [mem_closedBall, dist_eq_norm]
    refine lp.norm_le_of_forall_le (hr j) fun γ ↦ ?_
    simpa only [FunLike.coe_sub, Pi.sub_apply, Real.norm_eq_abs, z, lp.coe_mk] using
      hcoord_le j γ

/-- Every real supremum sequence space `lp (fun _ : α ↦ ℝ) ⊤` satisfies the 4-ball intersection
property. -/
theorem lp_hasFourBallIntersectionProperty_top (α : Type*) :
    HasFourBallIntersectionProperty (lp (fun _ : α ↦ ℝ) ⊤) :=
  (hasBallIntersectionProperty_four_iff _).mp (lp_hasBallIntersectionProperty_top α 4)

/-- Every finite real supremum space `PiLp ∞ (fun _ : α ↦ ℝ)` satisfies
`HasBallIntersectionProperty _ n` for every `n : ℕ`. -/
theorem piLp_hasBallIntersectionProperty_top (α : Type*) [Fintype α] (n : ℕ) :
    HasBallIntersectionProperty (PiLp ∞ (fun _ : α ↦ ℝ)) n := by
  let g : lp (fun _ : α ↦ ℝ) ⊤ → PiLp ∞ (fun _ : α ↦ ℝ) :=
    fun x ↦ WithLp.toLp ∞ (x : α → ℝ)
  have hg_iso : Isometry g := by
    refine Isometry.of_dist_eq fun x y ↦ ?_
    rw [dist_eq_norm, dist_eq_norm, PiLp.norm_eq_ciSup, lp.norm_eq_ciSup]
    rfl
  have hsurj : Function.Surjective g := fun x ↦ by
    refine ⟨⟨x.ofLp, Memℓp.all (p := ∞) (E := fun _ : α ↦ ℝ) x.ofLp⟩, rfl⟩
  exact (lp_hasBallIntersectionProperty_top α n).of_isometry_surjective hg_iso hsurj

/-- Every finite real supremum space `PiLp ∞ (fun _ : α ↦ ℝ)` satisfies the 4-ball intersection
property. -/
theorem piLp_hasFourBallIntersectionProperty_top (α : Type*) [Fintype α] :
    HasFourBallIntersectionProperty (PiLp ∞ (fun _ : α ↦ ℝ)) :=
  (hasBallIntersectionProperty_four_iff _).mp (piLp_hasBallIntersectionProperty_top α 4)

end PositiveWitnesses

section CanonicalEmbedding

/-- Canonical linear isometric embedding of a real seminormed space `X` into
`ℓ^∞(B_{X*})`, sending `x : X` to evaluation `(f ↦ f x)` on the closed dual unit ball. -/
noncomputable def evalLpInftyLi (X : Type*) [SeminormedAddCommGroup X] [NormedSpace ℝ X] :
    X →ₗᵢ[ℝ] lp (fun _ : closedBall (0 : StrongDual ℝ X) 1 ↦ ℝ) ⊤ where
  toFun x := ⟨fun f ↦ f.val x, memℓp_infty ⟨‖x‖, by
    rintro _ ⟨f, rfl⟩
    calc ‖f.val x‖
      _ ≤ ‖f.val‖ * ‖x‖ := f.val.le_opNorm x
      _ ≤ 1 * ‖x‖ := mul_le_mul_of_nonneg_right (mem_closedBall_zero_iff.mp f.property)
        (norm_nonneg x)
      _ = ‖x‖ := one_mul _⟩⟩
  map_add' x y := by
    ext f
    exact map_add f.val x y
  map_smul' c x := by
    ext f
    exact map_smul f.val c x
  norm_map' x := by
    refine le_antisymm ?_ ?_
    · refine lp.norm_le_of_forall_le (norm_nonneg x) fun f ↦ ?_
      calc ‖f.val x‖
        _ ≤ ‖f.val‖ * ‖x‖ := f.val.le_opNorm x
        _ ≤ 1 * ‖x‖ := mul_le_mul_of_nonneg_right (mem_closedBall_zero_iff.mp f.property)
          (norm_nonneg x)
        _ = ‖x‖ := one_mul _
    · obtain ⟨g, hg_norm, hg_val⟩ := exists_dual_vector'' ℝ x
      have hg_mem : g ∈ closedBall (0 : StrongDual ℝ X) 1 := mem_closedBall_zero_iff.mpr hg_norm
      have hgx : g x = ‖x‖ := hg_val
      let F : lp (fun _ : closedBall (0 : StrongDual ℝ X) 1 ↦ ℝ) ⊤ :=
        ⟨fun f ↦ f.val x, memℓp_infty ⟨‖x‖, by
          rintro _ ⟨f, rfl⟩
          calc ‖f.val x‖
            _ ≤ ‖f.val‖ * ‖x‖ := f.val.le_opNorm x
            _ ≤ 1 * ‖x‖ :=
              mul_le_mul_of_nonneg_right (mem_closedBall_zero_iff.mp f.property) (norm_nonneg x)
            _ = ‖x‖ := one_mul _⟩⟩
      calc ‖x‖
        _ = |‖x‖| := (abs_of_nonneg (norm_nonneg x)).symm
        _ = |g x| := by rw [hgx]
        _ = ‖F ⟨g, hg_mem⟩‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖F‖ := lp.norm_apply_le_norm ENNReal.top_ne_zero F ⟨g, hg_mem⟩

/-- Pointwise evaluation of `evalLpInftyLi X x` at a dual functional `f` in the closed unit ball. -/
@[simp]
lemma evalLpInftyLi_apply {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X] (x : X)
    (f : closedBall (0 : StrongDual ℝ X) 1) :
    evalLpInftyLi X x f = f.val x := by
  unfold evalLpInftyLi
  rfl

end CanonicalEmbedding

section NegativeWitnesses

/-- Negative `[Nontrivial]` witness: the Euclidean plane `EuclideanSpace ℝ (Fin 2)` does not
satisfy the 4-ball intersection property (three unit balls at the vertices of an equilateral
triangle of side `2` intersect pairwise at midpoints, yet have empty triple intersection). -/
theorem not_hasFourBallIntersectionProperty_euclidean_two :
    ¬ HasFourBallIntersectionProperty (EuclideanSpace ℝ (Fin 2)) := by
  intro h
  let p₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 0]
  let p₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 0]
  let p₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, Real.sqrt 3]
  let x : Fin 4 → EuclideanSpace ℝ (Fin 2) := ![p₀, p₁, p₂, p₀]
  let r : Fin 4 → ℝ := fun _ ↦ 1
  have hsq3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsq4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hdist01 : dist p₀ p₁ = 2 := by
    rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
    simp only [p₀, p₁, Matrix.cons_val_zero, Matrix.cons_val_one, Real.dist_eq]
    norm_num [hsq4]
  have hdist02 : dist p₀ p₂ = 2 := by
    rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
    simp only [p₀, p₂, Matrix.cons_val_zero, Matrix.cons_val_one, Real.dist_eq]
    rw [show |(0 : ℝ) - 1| ^ 2 + |(0 : ℝ) - Real.sqrt 3| ^ 2 = 1 + (Real.sqrt 3) ^ 2 by
      simp [sq_abs]]
    rw [hsq3]
    norm_num [hsq4]
  have hdist12 : dist p₁ p₂ = 2 := by
    rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
    simp only [p₁, p₂, Matrix.cons_val_zero, Matrix.cons_val_one, Real.dist_eq]
    rw [show |(2 : ℝ) - 1| ^ 2 + |(0 : ℝ) - Real.sqrt 3| ^ 2 = 1 + (Real.sqrt 3) ^ 2 by
      simp [sq_abs]; norm_num]
    rw [hsq3]
    norm_num [hsq4]
  have hpair_aux : ∀ a b : EuclideanSpace ℝ (Fin 2), dist a b ≤ 2 →
      (closedBall a 1 ∩ closedBall b 1).Nonempty := by
    intro a b hab
    refine ⟨((1 / 2 : ℝ) • (a + b)), ?_, ?_⟩
    · rw [mem_closedBall, dist_eq_norm]
      have heq : (1 / 2 : ℝ) • (a + b) - a = (1 / 2 : ℝ) • (b - a) := by module
      rw [heq, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num), ← dist_eq_norm, dist_comm]
      linarith
    · rw [mem_closedBall, dist_eq_norm]
      have heq : (1 / 2 : ℝ) • (a + b) - b = (1 / 2 : ℝ) • (a - b) := by module
      rw [heq, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num), ← dist_eq_norm]
      linarith
  have hx_mem : ∀ i : Fin 4, x i = p₀ ∨ x i = p₁ ∨ x i = p₂ := by
    intro i
    fin_cases i <;> simp [x]
  have hpair : ∀ i j : Fin 4, i ≠ j →
      (closedBall (x i) (r i) ∩ closedBall (x j) (r j)).Nonempty := by
    intro i j _
    change (closedBall (x i) 1 ∩ closedBall (x j) 1).Nonempty
    rcases hx_mem i with hi | hi | hi <;> rcases hx_mem j with hj | hj | hj <;> rw [hi, hj]
    · exact ⟨p₀, mem_closedBall_self zero_le_one, mem_closedBall_self zero_le_one⟩
    · exact hpair_aux p₀ p₁ hdist01.le
    · exact hpair_aux p₀ p₂ hdist02.le
    · exact hpair_aux p₁ p₀ (by rw [dist_comm]; exact hdist01.le)
    · exact ⟨p₁, mem_closedBall_self zero_le_one, mem_closedBall_self zero_le_one⟩
    · exact hpair_aux p₁ p₂ hdist12.le
    · exact hpair_aux p₂ p₀ (by rw [dist_comm]; exact hdist02.le)
    · exact hpair_aux p₂ p₁ (by rw [dist_comm]; exact hdist12.le)
    · exact ⟨p₂, mem_closedBall_self zero_le_one, mem_closedBall_self zero_le_one⟩
  obtain ⟨z, hz⟩ := h x r hpair
  have hz0 : dist z p₀ ≤ 1 := by
    simpa [x, r] using mem_closedBall.mp (mem_iInter.mp hz 0)
  have hz1 : dist z p₁ ≤ 1 := by
    simpa [x, r] using mem_closedBall.mp (mem_iInter.mp hz 1)
  have hz2 : dist z p₂ ≤ 1 := by
    simpa [x, r] using mem_closedBall.mp (mem_iInter.mp hz 2)
  have hsq_bound : ∀ a b : EuclideanSpace ℝ (Fin 2), dist a b ≤ 1 → (dist a b) ^ 2 ≤ 1 := by
    intro a b hab
    nlinarith [dist_nonneg (x := a) (y := b)]
  have hs0 : (z.ofLp 0) ^ 2 + (z.ofLp 1) ^ 2 ≤ 1 := by
    have h0 := hsq_bound z p₀ hz0
    rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two] at h0
    simpa [p₀, Real.dist_eq] using h0
  have hs1 : (z.ofLp 0 - 2) ^ 2 + (z.ofLp 1) ^ 2 ≤ 1 := by
    have h1 := hsq_bound z p₁ hz1
    rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two] at h1
    simpa [p₁, Real.dist_eq] using h1
  have hs2 : (z.ofLp 0 - 1) ^ 2 + (z.ofLp 1 - Real.sqrt 3) ^ 2 ≤ 1 := by
    have h2 := hsq_bound z p₂ hz2
    rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two] at h2
    simpa [p₂, Real.dist_eq] using h2
  have hz_x : z.ofLp 0 = 1 := by nlinarith
  have hz_y : z.ofLp 1 = 0 := by nlinarith
  rw [hz_x, hz_y, sub_self, zero_pow two_ne_zero, zero_add, zero_sub, neg_sq, hsq3] at hs2
  linarith

/-- Sharpness witness for subspaces without local complementation: inside the `L₁`-predual space
`PiLp ∞ (fun _ : Fin 3 ↦ ℝ)` (which satisfies `HasFourBallIntersectionProperty`), the closed
zero-sum hyperplane `ker (x₀ + x₁ + x₂)` is nontrivial yet *fails*
`HasFourBallIntersectionProperty`. -/
theorem not_hasFourBallIntersectionProperty_ker_sum_piLp_top :
    let φ_base : (Fin 3 → ℝ) →ₗ[ℝ] ℝ :=
      { toFun := fun x ↦ x 0 + x 1 + x 2
        map_add' := fun x y ↦ by dsimp; ring
        map_smul' := fun r x ↦ by dsimp; ring }
    let H : Submodule ℝ (PiLp ∞ (fun _ : Fin 3 ↦ ℝ)) :=
      LinearMap.ker (φ_base.comp (WithLp.linearEquiv ∞ ℝ (Fin 3 → ℝ)).toLinearMap)
    Nontrivial H ∧ ¬ HasFourBallIntersectionProperty H := by
  intro φ_base H
  have hmem (u : PiLp ∞ (fun _ : Fin 3 ↦ ℝ)) : u ∈ H ↔ u.ofLp 0 + u.ofLp 1 + u.ofLp 2 = 0 :=
    Iff.rfl
  let v₀ : PiLp ∞ (fun _ : Fin 3 ↦ ℝ) := WithLp.toLp ∞ ![1, -1, 0]
  have hv₀ : v₀ ∈ H := by rw [hmem]; norm_num [v₀]
  have hnt : Nontrivial H := ⟨⟨0, ⟨v₀, hv₀⟩, fun h ↦ by
    have := congrArg (fun z : H ↦ z.val.ofLp 0) h
    norm_num [v₀] at this⟩⟩
  refine ⟨hnt, fun h4 ↦ ?_⟩
  let p₀ : H := ⟨WithLp.toLp ∞ ![2, -1, -1], by rw [hmem]; norm_num⟩
  let p₁ : H := ⟨WithLp.toLp ∞ ![-1, 2, -1], by rw [hmem]; norm_num⟩
  let p₂ : H := ⟨WithLp.toLp ∞ ![-1, -1, 2], by rw [hmem]; norm_num⟩
  let x : Fin 4 → H := ![p₀, p₁, p₂, p₀]
  let r : Fin 4 → ℝ := fun _ ↦ 3 / 2
  have hdist_le : ∀ a b : H, ‖a.val - b.val‖ ≤ 3 →
      (closedBall a (3 / 2) ∩ closedBall b (3 / 2)).Nonempty := by
    intro a b hab
    refine ⟨((1 / 2 : ℝ) • (a + b)), ?_, ?_⟩
    · rw [mem_closedBall, dist_eq_norm]
      change ‖((1 / 2 : ℝ) • (a + b) : H).val - a.val‖ ≤ 3 / 2
      have heq : ((1 / 2 : ℝ) • (a + b) : H).val - a.val = (1 / 2 : ℝ) • (b.val - a.val) := by
        simp only [Submodule.coe_smul, Submodule.coe_add]
        module
      rw [heq, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num), norm_sub_rev]
      linarith
    · rw [mem_closedBall, dist_eq_norm]
      change ‖((1 / 2 : ℝ) • (a + b) : H).val - b.val‖ ≤ 3 / 2
      have heq : ((1 / 2 : ℝ) • (a + b) : H).val - b.val = (1 / 2 : ℝ) • (a.val - b.val) := by
        simp only [Submodule.coe_smul, Submodule.coe_add]
        module
      rw [heq, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num)]
      linarith
  have h01 : ‖p₀.val - p₁.val‖ ≤ 3 := by
    rw [PiLp.norm_eq_ciSup]
    refine ciSup_le fun i ↦ ?_
    fin_cases i <;> norm_num [p₀, p₁]
  have h02 : ‖p₀.val - p₂.val‖ ≤ 3 := by
    rw [PiLp.norm_eq_ciSup]
    refine ciSup_le fun i ↦ ?_
    fin_cases i <;> norm_num [p₀, p₂]
  have h12 : ‖p₁.val - p₂.val‖ ≤ 3 := by
    rw [PiLp.norm_eq_ciSup]
    refine ciSup_le fun i ↦ ?_
    fin_cases i <;> norm_num [p₁, p₂]
  have hx_mem : ∀ i : Fin 4, x i = p₀ ∨ x i = p₁ ∨ x i = p₂ := by
    intro i
    fin_cases i <;> simp [x]
  have hpair : ∀ i j : Fin 4, i ≠ j →
      (closedBall (x i) (r i) ∩ closedBall (x j) (r j)).Nonempty := by
    intro i j _
    change (closedBall (x i) (3 / 2) ∩ closedBall (x j) (3 / 2)).Nonempty
    rcases hx_mem i with hi | hi | hi <;> rcases hx_mem j with hj | hj | hj <;> rw [hi, hj]
    · exact ⟨p₀, mem_closedBall_self (by norm_num), mem_closedBall_self (by norm_num)⟩
    · exact hdist_le p₀ p₁ h01
    · exact hdist_le p₀ p₂ h02
    · exact hdist_le p₁ p₀ (by rw [norm_sub_rev]; exact h01)
    · exact ⟨p₁, mem_closedBall_self (by norm_num), mem_closedBall_self (by norm_num)⟩
    · exact hdist_le p₁ p₂ h12
    · exact hdist_le p₂ p₀ (by rw [norm_sub_rev]; exact h02)
    · exact hdist_le p₂ p₁ (by rw [norm_sub_rev]; exact h12)
    · exact ⟨p₂, mem_closedBall_self (by norm_num), mem_closedBall_self (by norm_num)⟩
  obtain ⟨z, hz⟩ := h4 x r hpair
  have hz0 : ‖z.val - p₀.val‖ ≤ 3 / 2 := by
    simpa [x, r, dist_eq_norm] using mem_closedBall.mp (mem_iInter.mp hz 0)
  have hz1 : ‖z.val - p₁.val‖ ≤ 3 / 2 := by
    simpa [x, r, dist_eq_norm] using mem_closedBall.mp (mem_iInter.mp hz 1)
  have hz2 : ‖z.val - p₂.val‖ ≤ 3 / 2 := by
    simpa [x, r, dist_eq_norm] using mem_closedBall.mp (mem_iInter.mp hz 2)
  have hc0 : |z.val.ofLp 0 - 2| ≤ 3 / 2 := by
    simpa [p₀, Real.norm_eq_abs] using (PiLp.norm_apply_le (z.val - p₀.val) 0).trans hz0
  have hc1 : |z.val.ofLp 1 - 2| ≤ 3 / 2 := by
    simpa [p₁, Real.norm_eq_abs] using (PiLp.norm_apply_le (z.val - p₁.val) 1).trans hz1
  have hc2 : |z.val.ofLp 2 - 2| ≤ 3 / 2 := by
    simpa [p₂, Real.norm_eq_abs] using (PiLp.norm_apply_le (z.val - p₂.val) 2).trans hz2
  rw [abs_sub_le_iff] at hc0 hc1 hc2
  have hsum := (hmem z.val).1 z.property
  linarith

end NegativeWitnesses

end PaperLib.Analysis.Normed.L1Predual
