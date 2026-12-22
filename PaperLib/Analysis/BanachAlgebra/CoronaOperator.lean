/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.BanachAlgebra.StableRank
public import Mathlib.Analysis.CStarAlgebra.GelfandDuality
public import Mathlib.Data.List.TFAE

import PaperLib.Analysis.CoronaCauchyBeltrami.CoronaAlgebra

/-!
# Corona Operator, Abstract Corona Property, and Schark's Cluster Value Theorem

General commutative Banach-algebraic theory of the corona problem under standard Lean axioms:
Arens's joint-zero
criterion for finitely generated ideals via Gelfand characters, the bounded linear Krantz–Li corona
multiplication operator $S_f : A^m \to A$ and its perturbations $T_g = S_{f - g}$, the abstract
corona property `BanachAlgebra.HasCoronaProperty` with its four-way equivalence (reusing
`Complex.denseRange_eval_iff_corona_bezout` and `Ring.IsUnimodularTuple`), and Schark's cluster
value theorem identifying cluster sets with Gelfand-transform images of character fibers (plus
sequential cluster sets on first-countable base spaces), accompanied by nontrivial witnesses under
standard Lean axioms and sharpness counterexamples on $\mathbb{C} \times \mathbb{C}$.

## Main declarations

* `BanachAlgebra.ideal_span_ne_top_iff_exists_character_apply_eq_zero`,
  `BanachAlgebra.ideal_span_eq_top_iff_forall_character_exists_ne_zero`,
  `BanachAlgebra.isUnimodularTuple_iff_forall_character_exists_ne_zero`: Arens's joint-zero
  criterion and unimodularity characterization in commutative complex Banach algebras.
* `BanachAlgebra.coronaOp`, `BanachAlgebra.norm_coronaOp_le`, `BanachAlgebra.perturbedCoronaOp`,
  `BanachAlgebra.perturbedCoronaOp_zero`, `BanachAlgebra.perturbedCoronaOp_eq_sub`,
  `BanachAlgebra.norm_perturbedCoronaOp_sub_coronaOp_le`: the Krantz–Li corona operator
  $S_f : A^m \to A$ and its perturbations $S_{f - g}$.
* `BanachAlgebra.surjective_coronaOp_tfae`, `BanachAlgebra.surjective_coronaOp_iff_one_mem_range`,
  `BanachAlgebra.surjective_coronaOp_iff_isUnimodularTuple`,
  `BanachAlgebra.surjective_coronaOp_iff_ideal_span_eq_top`,
  `BanachAlgebra.surjective_coronaOp_iff_forall_character_exists_ne_zero`,
  `BanachAlgebra.exists_pos_lt_sum_norm_iff_exists_pos_le_norm`: six-way surjectivity TFAE for
  $S_f$ and equivalence of $\ell^1$ and $\ell^\infty$ uniform lower bounds.
* `BanachAlgebra.HasCoronaProperty`, `BanachAlgebra.hasCoronaProperty_tfae`,
  `BanachAlgebra.hasCoronaProperty_iff_forall_surjective_coronaOp`,
  `BanachAlgebra.hasCoronaProperty_iff_forall_isUnimodularTuple`,
  `BanachAlgebra.hasCoronaProperty_iff_forall_ideal_span_eq_top`: abstract corona property and
  its four-way equivalence.
* `BanachAlgebra.characterFiber`, `BanachAlgebra.clusterSet`, `BanachAlgebra.seqClusterSet`,
  `BanachAlgebra.mem_clusterSet_iff_mem_closure_range`,
  `BanachAlgebra.seqClusterSet_subset_clusterSet`, `BanachAlgebra.seqClusterSet_eq_clusterSet`,
  `BanachAlgebra.clusterSet_subset_image_characterFiber`,
  `BanachAlgebra.image_characterFiber_subset_clusterSet_of_hasCoronaProperty`,
  `BanachAlgebra.clusterSet_eq_image_characterFiber_of_hasCoronaProperty`,
  `BanachAlgebra.seqClusterSet_eq_image_characterFiber_of_hasCoronaProperty`,
  `BanachAlgebra.HasScharkClusterValueProperty`, `BanachAlgebra.HasSeqScharkClusterValueProperty`,
  `BanachAlgebra.HasCoronaProperty.hasScharkClusterValueProperty`,
  `BanachAlgebra.HasCoronaProperty.hasSeqScharkClusterValueProperty`: general Schark cluster value
  theorem for commutative complex Banach algebras.
* `BanachAlgebra.prodComplexFstCharacter`, `BanachAlgebra.prodComplexSndCharacter`,
  `BanachAlgebra.prodComplexEvalBool`, `BanachAlgebra.prodComplexEvalUnit`,
  `BanachAlgebra.hasCoronaProperty_prodComplexEvalBool`,
  `BanachAlgebra.hasScharkClusterValueProperty_prodComplexEvalBool`,
  `BanachAlgebra.surjective_coronaOp_prodComplex_basis`,
  `BanachAlgebra.not_surjective_coronaOp_prodComplex_fst`,
  `BanachAlgebra.not_hasCoronaProperty_prodComplexEvalBool_sub`,
  `BanachAlgebra.not_hasCoronaProperty_prodComplexEvalUnit`,
  `BanachAlgebra.not_hasScharkClusterValueProperty_prodComplexEvalBool_sub`,
  `BanachAlgebra.not_hasScharkClusterValueProperty_prodComplexEvalUnit`: proved in Lean with
  standard axioms, non-vacuity and
  sharpness witnesses on $\mathbb{C} \times \mathbb{C}$.
-/

@[expose] public section

open Filter Topology

namespace BanachAlgebra

/-! ### Arens's joint-zero criterion in commutative complex Banach algebras -/

section ArensJointZero

variable {A : Type*} [NormedCommRing A] [NormedAlgebra ℂ A] [CompleteSpace A]

/-- Arens's joint-zero criterion: in a commutative complex Banach algebra $A$, the ideal generated
by $f_1, \dots, f_m \in A$ is proper iff some $\varphi \in \mathfrak{M}(A)$ annihilates every
coordinate $f_j$. -/
theorem ideal_span_ne_top_iff_exists_character_apply_eq_zero {m : ℕ} (f : Fin m → A) :
    Ideal.span (Set.range f) ≠ ⊤ ↔
      ∃ φ : WeakDual.characterSpace ℂ A, ∀ j : Fin m, φ (f j) = 0 := by
  refine ⟨fun hne ↦ ?_, fun ⟨φ, hφ⟩ htop ↦ ?_⟩
  · obtain ⟨M, _, hsub⟩ := (Ideal.span (Set.range f)).exists_le_maximal hne
    exact ⟨M.toCharacterSpace, fun j ↦
      M.toCharacterSpace_apply_eq_zero_of_mem (hsub (Ideal.subset_span ⟨j, rfl⟩))⟩
  · obtain ⟨g, hg⟩ := Ring.isUnimodularTuple_iff_ideal_span_eq_top.mpr htop
    have h1 : φ (∑ j : Fin m, g j * f j) = 1 := by rw [hg, map_one]
    have h0 : φ (∑ j : Fin m, g j * f j) = 0 := by
      rw [map_sum]; exact Finset.sum_eq_zero fun j _ ↦ by rw [map_mul, hφ j, mul_zero]
    exact one_ne_zero (h1.symm.trans h0)

/-- In a commutative complex Banach algebra $A$, $f_1, \dots, f_m \in A$ generate $\top$ iff they
have no common zero on the Gelfand character space $\mathfrak{M}(A)$. -/
theorem ideal_span_eq_top_iff_forall_character_exists_ne_zero {m : ℕ} (f : Fin m → A) :
    Ideal.span (Set.range f) = ⊤ ↔
      ∀ φ : WeakDual.characterSpace ℂ A, ∃ j : Fin m, φ (f j) ≠ 0 := by
  rw [← not_iff_not, ← ne_eq, ideal_span_ne_top_iff_exists_character_apply_eq_zero]; push Not; rfl

/-- In a commutative complex Banach algebra $A$, a tuple $f : \mathrm{Fin}\,m \to A$ is unimodular
iff no Gelfand character $\varphi \in \mathfrak{M}(A)$ annihilates every entry $f_j$. -/
theorem isUnimodularTuple_iff_forall_character_exists_ne_zero {m : ℕ} (f : Fin m → A) :
    Ring.IsUnimodularTuple f ↔
      ∀ φ : WeakDual.characterSpace ℂ A, ∃ j : Fin m, φ (f j) ≠ 0 :=
  Ring.isUnimodularTuple_iff_ideal_span_eq_top.trans
    (ideal_span_eq_top_iff_forall_character_exists_ne_zero f)

end ArensJointZero

/-! ### Krantz–Li corona multiplication operator and perturbations -/

section CoronaOperatorDef

variable {A : Type*} [NormedCommRing A] [NormedAlgebra ℂ A]

/-- The bounded linear Krantz–Li corona multiplication operator $S_f : A^m \to A$ sending
$h \mapsto \sum_{j=1}^m f_j h_j$ in a commutative complex normed algebra $A$. -/
noncomputable def coronaOp {m : ℕ} (f : Fin m → A) : (Fin m → A) →L[ℂ] A :=
  LinearMap.mkContinuous
    { toFun := fun h ↦ ∑ j : Fin m, f j * h j
      map_add' := fun _ _ ↦ by simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := fun _ _ ↦ by
        simp only [Pi.smul_apply, mul_smul_comm, Finset.smul_sum, RingHom.id_apply] }
    (∑ j : Fin m, ‖f j‖) fun h ↦ by
      calc ‖∑ j : Fin m, f j * h j‖
          ≤ ∑ j : Fin m, ‖f j * h j‖ := norm_sum_le _ _
        _ ≤ ∑ j : Fin m, ‖f j‖ * ‖h j‖ := Finset.sum_le_sum fun j _ ↦ norm_mul_le _ _
        _ ≤ ∑ j : Fin m, ‖f j‖ * ‖h‖ := Finset.sum_le_sum fun j _ ↦
              mul_le_mul_of_nonneg_left (norm_le_pi_norm h j) (norm_nonneg _)
        _ = (∑ j : Fin m, ‖f j‖) * ‖h‖ := (Finset.sum_mul _ _ _).symm

lemma coronaOp_def {m : ℕ} (f : Fin m → A) :
    (coronaOp f : (Fin m → A) → A) = fun h ↦ ∑ j : Fin m, f j * h j := rfl

@[simp, grind =]
lemma coronaOp_apply {m : ℕ} (f : Fin m → A) (h : Fin m → A) :
    coronaOp f h = ∑ j : Fin m, f j * h j := rfl

/-- Operator norm bound for the Krantz–Li corona operator: $\|S_f\| \le \sum_{j=1}^m \|f_j\|$. -/
theorem norm_coronaOp_le {m : ℕ} (f : Fin m → A) : ‖coronaOp f‖ ≤ ∑ j : Fin m, ‖f j‖ :=
  LinearMap.mkContinuous_norm_le _ (Finset.sum_nonneg fun j _ ↦ norm_nonneg (f j)) _

/-- The perturbed Krantz–Li corona operator $T_g = S_{f - g} : A^m \to A$. -/
noncomputable def perturbedCoronaOp {m : ℕ} (f g : Fin m → A) : (Fin m → A) →L[ℂ] A :=
  coronaOp (fun j ↦ f j - g j)

lemma perturbedCoronaOp_def {m : ℕ} (f g : Fin m → A) :
    perturbedCoronaOp f g = coronaOp (fun j ↦ f j - g j) := rfl

@[simp, grind =]
lemma perturbedCoronaOp_apply {m : ℕ} (f g h : Fin m → A) :
    perturbedCoronaOp f g h = ∑ j : Fin m, (f j - g j) * h j := rfl

@[simp, grind =]
lemma perturbedCoronaOp_zero {m : ℕ} (f : Fin m → A) :
    perturbedCoronaOp f 0 = coronaOp f := by
  ext h; simp only [perturbedCoronaOp_apply, Pi.zero_apply, sub_zero, coronaOp_apply]

/-- Difference identity for the perturbed corona operator: $S_{f - g} = S_f - S_g$. -/
theorem perturbedCoronaOp_eq_sub {m : ℕ} (f g : Fin m → A) :
    perturbedCoronaOp f g = coronaOp f - coronaOp g := by
  ext h; simp only [perturbedCoronaOp_apply, sub_apply, coronaOp_apply, sub_mul,
    Finset.sum_sub_distrib]

/-- Operator-norm perturbation bound: $\|S_{f - g} - S_f\| \le \sum_{j=1}^m \|g_j\|$. -/
theorem norm_perturbedCoronaOp_sub_coronaOp_le {m : ℕ} (f g : Fin m → A) :
    ‖perturbedCoronaOp f g - coronaOp f‖ ≤ ∑ j : Fin m, ‖g j‖ := by
  rw [perturbedCoronaOp_eq_sub, sub_sub_cancel_left, norm_neg]; exact norm_coronaOp_le g

/-- Surjectivity of $S_f : A^m \to A$ is equivalent to $1 \in \mathrm{range}(S_f)$. -/
theorem surjective_coronaOp_iff_one_mem_range {m : ℕ} (f : Fin m → A) :
    Function.Surjective (coronaOp f) ↔ 1 ∈ Set.range (coronaOp f) := by
  refine ⟨fun hsurj ↦ hsurj 1, fun ⟨h, hh⟩ y ↦ ⟨fun j ↦ h j * y, ?_⟩⟩
  calc coronaOp f (fun j ↦ h j * y)
      = (∑ j : Fin m, f j * h j) * y := by simp only [coronaOp_apply, mul_assoc, Finset.sum_mul]
    _ = y := by rw [← coronaOp_apply f h, hh, one_mul]

/-- Surjectivity of $S_f : A^m \to A$ is equivalent to unimodularity of the tuple $f$. -/
theorem surjective_coronaOp_iff_isUnimodularTuple {m : ℕ} (f : Fin m → A) :
    Function.Surjective (coronaOp f) ↔ Ring.IsUnimodularTuple f := by
  rw [surjective_coronaOp_iff_one_mem_range, Ring.isUnimodularTuple_iff]
  exact ⟨fun ⟨h, hh⟩ ↦ ⟨h, by simpa only [coronaOp_apply, mul_comm] using hh⟩,
    fun ⟨g, hg⟩ ↦ ⟨g, by simpa only [coronaOp_apply, mul_comm] using hg⟩⟩

/-- Surjectivity of $S_f : A^m \to A$ is equivalent to $\mathrm{span}(\mathrm{range}\,f) = \top$. -/
theorem surjective_coronaOp_iff_ideal_span_eq_top {m : ℕ} (f : Fin m → A) :
    Function.Surjective (coronaOp f) ↔ Ideal.span (Set.range f) = ⊤ :=
  (surjective_coronaOp_iff_isUnimodularTuple f).trans Ring.isUnimodularTuple_iff_ideal_span_eq_top

/-- Equivalence of uniform $\ell^1$-sum and coordinatewise $\ell^\infty$ positive lower bounds
for a nonempty finite tuple evaluated along $\mathrm{ev} : X \to \mathfrak{M}(A)$. -/
theorem exists_pos_lt_sum_norm_iff_exists_pos_le_norm {X : Type*} {m : ℕ} (hm : 0 < m)
    (ev : X → WeakDual.characterSpace ℂ A) (f : Fin m → A) :
    (∃ ε > 0, ∀ x : X, ε < ∑ j : Fin m, ‖ev x (f j)‖) ↔
      (∃ δ > 0, ∀ x : X, ∃ j : Fin m, δ ≤ ‖ev x (f j)‖) := by
  refine ⟨fun ⟨ε, hε, hsum⟩ ↦ ?_, fun ⟨δ, hδ, hmax⟩ ↦ ?_⟩
  · have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    refine ⟨ε / m, div_pos hε hm_pos, fun x ↦ ?_⟩
    by_contra! hall
    refine (hsum x).not_ge ((Finset.sum_le_sum fun j _ ↦ (hall j).le).trans_eq ?_)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_div_cancel₀ _ hm_pos.ne']
  · refine ⟨δ / 2, half_pos hδ, fun x ↦ ?_⟩
    obtain ⟨j, hj⟩ := hmax x
    exact (half_lt_self hδ).trans_le
      (hj.trans (Finset.single_le_sum (fun k _ ↦ norm_nonneg (ev x (f k))) (Finset.mem_univ j)))

end CoronaOperatorDef

section CoronaOperatorTFAE

variable {A : Type*} [NormedCommRing A] [NormedAlgebra ℂ A] [CompleteSpace A]

/-- Six-way characterization of surjectivity of the Krantz–Li corona operator $S_f : A^m \to A$
in a commutative complex Banach algebra $A$. -/
theorem surjective_coronaOp_tfae {m : ℕ} (f : Fin m → A) :
    [ Function.Surjective (coronaOp f),
      1 ∈ Set.range (coronaOp f),
      Ring.IsUnimodularTuple f,
      Ideal.span (Set.range f) = ⊤,
      ∀ M : Ideal A, M.IsMaximal → ¬ Ideal.span (Set.range f) ≤ M,
      ∀ φ : WeakDual.characterSpace ℂ A, ∃ j : Fin m, φ (f j) ≠ 0 ].TFAE := by
  tfae_have 1 ↔ 2 := surjective_coronaOp_iff_one_mem_range f
  tfae_have 1 ↔ 3 := surjective_coronaOp_iff_isUnimodularTuple f
  tfae_have 3 ↔ 4 := Ring.isUnimodularTuple_iff_ideal_span_eq_top
  tfae_have 4 ↔ 5 := by
    refine ⟨fun htop M hM hle ↦ hM.ne_top (top_le_iff.mp (htop ▸ hle)), fun hno ↦ ?_⟩
    by_contra hne
    obtain ⟨M, hM, hle⟩ := (Ideal.span (Set.range f)).exists_le_maximal hne
    exact hno M hM hle
  tfae_have 4 ↔ 6 := ideal_span_eq_top_iff_forall_character_exists_ne_zero f
  tfae_finish

/-- Surjectivity of $S_f : A^m \to A$ in a commutative complex Banach algebra $A$ is equivalent
to the nonexistence of a common Gelfand character zero for the coordinates of $f$. -/
theorem surjective_coronaOp_iff_forall_character_exists_ne_zero {m : ℕ} (f : Fin m → A) :
    Function.Surjective (coronaOp f) ↔
      ∀ φ : WeakDual.characterSpace ℂ A, ∃ j : Fin m, φ (f j) ≠ 0 :=
  (surjective_coronaOp_tfae f).out 1 6

end CoronaOperatorTFAE

/-! ### Abstract corona property and four-way equivalence -/

section HasCoronaPropertySection

/-- An evaluation map $\mathrm{ev} : X \to \mathfrak{M}(A)$ into the character space of a
commutative complex normed algebra $A$ satisfies the *corona property* if $\mathrm{ev}(X)$ is
weak-$*$ dense in $\mathfrak{M}(A)$. -/
def HasCoronaProperty {A : Type*} [NormedCommRing A] [NormedAlgebra ℂ A] {X : Type*}
    (ev : X → WeakDual.characterSpace ℂ A) : Prop := DenseRange ev

lemma hasCoronaProperty_def {A : Type*} [NormedCommRing A] [NormedAlgebra ℂ A] {X : Type*}
    (ev : X → WeakDual.characterSpace ℂ A) : HasCoronaProperty ev = DenseRange ev := rfl

@[simp, grind =]
lemma hasCoronaProperty_iff {A : Type*} [NormedCommRing A] [NormedAlgebra ℂ A] {X : Type*}
    {ev : X → WeakDual.characterSpace ℂ A} : HasCoronaProperty ev ↔ DenseRange ev := Iff.rfl

variable {A : Type*} [NormedCommRing A] [NormedAlgebra ℂ A] [CompleteSpace A]

/-- Four-way equivalence for the corona property of $\mathrm{ev} : X \to \mathfrak{M}(A)$ in a
commutative complex Banach algebra $A$: weak-$*$ density of $\mathrm{ev}(X)$ is equivalent to
surjectivity of $S_f$, unimodularity of $f$, and unit-ideal generation for all nonempty finite
tuples uniformly bounded below in $\ell^1$ norm along $\mathrm{ev}$. -/
theorem hasCoronaProperty_tfae {X : Type*} (ev : X → WeakDual.characterSpace ℂ A) :
    [ HasCoronaProperty ev,
      ∀ (m : ℕ), 0 < m → ∀ (f : Fin m → A),
        (∃ ε > 0, ∀ x : X, ε < ∑ j : Fin m, ‖ev x (f j)‖) → Function.Surjective (coronaOp f),
      ∀ (m : ℕ), 0 < m → ∀ (f : Fin m → A),
        (∃ ε > 0, ∀ x : X, ε < ∑ j : Fin m, ‖ev x (f j)‖) → Ring.IsUnimodularTuple f,
      ∀ (m : ℕ), 0 < m → ∀ (f : Fin m → A),
        (∃ ε > 0, ∀ x : X, ε < ∑ j : Fin m, ‖ev x (f j)‖) →
        Ideal.span (Set.range f) = ⊤ ].TFAE := by
  tfae_have 1 ↔ 3 := by
    rw [hasCoronaProperty_iff, Complex.denseRange_eval_iff_corona_bezout ev]
    refine ⟨fun hbez m hm f hlow ↦ ?_, fun huni m hm f δ hδ hmax ↦ ?_⟩
    · obtain ⟨δ, hδ, hmax⟩ := (exists_pos_lt_sum_norm_iff_exists_pos_le_norm hm ev f).mp hlow
      obtain ⟨g, hg⟩ := hbez m hm f δ hδ hmax
      exact Ring.isUnimodularTuple_iff.mpr ⟨g, by simpa only [mul_comm] using hg⟩
    · have hlow := (exists_pos_lt_sum_norm_iff_exists_pos_le_norm hm ev f).mpr ⟨δ, hδ, hmax⟩
      obtain ⟨g, hg⟩ := Ring.isUnimodularTuple_iff.mp (huni m hm f hlow)
      exact ⟨g, by simpa only [mul_comm] using hg⟩
  tfae_have 2 ↔ 3 := forall₄_congr fun _ _ f _ ↦ surjective_coronaOp_iff_isUnimodularTuple f
  tfae_have 3 ↔ 4 := forall₄_congr fun _ _ _ _ ↦ Ring.isUnimodularTuple_iff_ideal_span_eq_top
  tfae_finish

/-- The corona property holds iff every nonempty finite tuple uniformly bounded below in $\ell^1$
norm along $\mathrm{ev}$ has a surjective Krantz–Li corona operator $S_f$. -/
theorem hasCoronaProperty_iff_forall_surjective_coronaOp {X : Type*}
    (ev : X → WeakDual.characterSpace ℂ A) :
    HasCoronaProperty ev ↔ ∀ (m : ℕ), 0 < m → ∀ (f : Fin m → A),
      (∃ ε > 0, ∀ x : X, ε < ∑ j : Fin m, ‖ev x (f j)‖) → Function.Surjective (coronaOp f) :=
  (hasCoronaProperty_tfae ev).out 1 2

/-- The corona property holds iff every nonempty finite tuple uniformly bounded below in $\ell^1$
norm along $\mathrm{ev}$ is unimodular. -/
theorem hasCoronaProperty_iff_forall_isUnimodularTuple {X : Type*}
    (ev : X → WeakDual.characterSpace ℂ A) :
    HasCoronaProperty ev ↔ ∀ (m : ℕ), 0 < m → ∀ (f : Fin m → A),
      (∃ ε > 0, ∀ x : X, ε < ∑ j : Fin m, ‖ev x (f j)‖) → Ring.IsUnimodularTuple f :=
  (hasCoronaProperty_tfae ev).out 1 3

/-- The corona property holds iff every nonempty finite tuple uniformly bounded below in $\ell^1$
norm along $\mathrm{ev}$ generates the unit ideal. -/
theorem hasCoronaProperty_iff_forall_ideal_span_eq_top {X : Type*}
    (ev : X → WeakDual.characterSpace ℂ A) :
    HasCoronaProperty ev ↔ ∀ (m : ℕ), 0 < m → ∀ (f : Fin m → A),
      (∃ ε > 0, ∀ x : X, ε < ∑ j : Fin m, ‖ev x (f j)‖) → Ideal.span (Set.range f) = ⊤ :=
  (hasCoronaProperty_tfae ev).out 1 4

end HasCoronaPropertySection

/-! ### Character fibers, cluster sets, and Schark's Cluster Value Theorem -/

section CharacterFiberSection

variable {A : Type*} [NormedCommRing A] [NormedAlgebra ℂ A] {Y : Type*}

/-- The fiber $\pi^{-1}(\{x\}) \subseteq \mathfrak{M}(A)$ of the Gelfand character space over
$x \in Y$ along $\pi : \mathfrak{M}(A) \to Y$. -/
def characterFiber (π : WeakDual.characterSpace ℂ A → Y) (x : Y) :
    Set (WeakDual.characterSpace ℂ A) := π ⁻¹' {x}

lemma characterFiber_def (π : WeakDual.characterSpace ℂ A → Y) (x : Y) :
    characterFiber π x = π ⁻¹' {x} := rfl

@[simp, grind =]
lemma mem_characterFiber_iff {π : WeakDual.characterSpace ℂ A → Y} {x : Y}
    {φ : WeakDual.characterSpace ℂ A} : φ ∈ characterFiber π x ↔ π φ = x := Iff.rfl

end CharacterFiberSection

section ClusterSetSection

variable {A : Type*} [NormedCommRing A] [NormedAlgebra ℂ A] {X Y : Type*} [TopologicalSpace Y]

/-- The filter cluster set $\mathrm{Cl}(f, x)$ of $f \in A$ at $x \in Y$ along
$\mathrm{ev} : X \to \mathfrak{M}(A)$ and $\pi : \mathfrak{M}(A) \to Y$. -/
def clusterSet (π : WeakDual.characterSpace ℂ A → Y) (ev : X → WeakDual.characterSpace ℂ A)
    (f : A) (x : Y) : Set ℂ :=
  {w : ℂ | ∃ (l : Filter X), l.NeBot ∧
    Filter.Tendsto (fun z ↦ π (ev z)) l (𝓝 x) ∧ Filter.Tendsto (fun z ↦ ev z f) l (𝓝 w)}

lemma clusterSet_def (π : WeakDual.characterSpace ℂ A → Y)
    (ev : X → WeakDual.characterSpace ℂ A) (f : A) (x : Y) :
    clusterSet π ev f x = {w : ℂ | ∃ (l : Filter X), l.NeBot ∧
      Filter.Tendsto (fun z ↦ π (ev z)) l (𝓝 x) ∧
      Filter.Tendsto (fun z ↦ ev z f) l (𝓝 w)} := rfl

@[simp, grind =]
lemma mem_clusterSet_iff {π : WeakDual.characterSpace ℂ A → Y}
    {ev : X → WeakDual.characterSpace ℂ A} {f : A} {x : Y} {w : ℂ} :
    w ∈ clusterSet π ev f x ↔ ∃ (l : Filter X), l.NeBot ∧
      Filter.Tendsto (fun z ↦ π (ev z)) l (𝓝 x) ∧
      Filter.Tendsto (fun z ↦ ev z f) l (𝓝 w) := Iff.rfl

/-- The sequential cluster set of $f \in A$ at $x \in Y$ along
$\mathrm{ev} : X \to \mathfrak{M}(A)$ and $\pi : \mathfrak{M}(A) \to Y$. -/
def seqClusterSet (π : WeakDual.characterSpace ℂ A → Y)
    (ev : X → WeakDual.characterSpace ℂ A) (f : A) (x : Y) : Set ℂ :=
  {w : ℂ | ∃ u : ℕ → X,
    Filter.Tendsto (fun k ↦ π (ev (u k))) Filter.atTop (𝓝 x) ∧
    Filter.Tendsto (fun k ↦ ev (u k) f) Filter.atTop (𝓝 w)}

lemma seqClusterSet_def (π : WeakDual.characterSpace ℂ A → Y)
    (ev : X → WeakDual.characterSpace ℂ A) (f : A) (x : Y) :
    seqClusterSet π ev f x = {w : ℂ | ∃ u : ℕ → X,
      Filter.Tendsto (fun k ↦ π (ev (u k))) Filter.atTop (𝓝 x) ∧
      Filter.Tendsto (fun k ↦ ev (u k) f) Filter.atTop (𝓝 w)} := rfl

@[simp, grind =]
lemma mem_seqClusterSet_iff {π : WeakDual.characterSpace ℂ A → Y}
    {ev : X → WeakDual.characterSpace ℂ A} {f : A} {x : Y} {w : ℂ} :
    w ∈ seqClusterSet π ev f x ↔ ∃ u : ℕ → X,
      Filter.Tendsto (fun k ↦ π (ev (u k))) Filter.atTop (𝓝 x) ∧
      Filter.Tendsto (fun k ↦ ev (u k) f) Filter.atTop (𝓝 w) := Iff.rfl

/-- Graph-closure characterization: $w \in \mathrm{Cl}(f, x)$ iff $(x, w)$ lies in the closure of
$\{(\pi(\mathrm{ev}(z)), \mathrm{ev}(z)(f)) : z \in X\}$ in $Y \times \mathbb{C}$. -/
theorem mem_clusterSet_iff_mem_closure_range (π : WeakDual.characterSpace ℂ A → Y)
    (ev : X → WeakDual.characterSpace ℂ A) (f : A) (x : Y) (w : ℂ) :
    w ∈ clusterSet π ev f x ↔
      (x, w) ∈ closure (Set.range fun z : X ↦ (π (ev z), ev z f)) := by
  let F : X → Y × ℂ := fun z ↦ (π (ev z), ev z f)
  refine ⟨fun ⟨l, hl, hπ, hf⟩ ↦ mem_closure_iff_nhds.mpr fun U hU ↦ ?_, fun hcl ↦ ?_⟩
  · obtain ⟨z, hz⟩ := hl.nonempty_of_mem ((hπ.prodMk_nhds hf) hU)
    exact ⟨F z, hz, z, rfl⟩
  · refine ⟨Filter.comap F (𝓝 (x, w)), Filter.comap_neBot_iff.mpr fun U hU ↦ ?_,
      (continuous_fst.tendsto (x, w)).comp Filter.tendsto_comap,
      (continuous_snd.tendsto (x, w)).comp Filter.tendsto_comap⟩
    obtain ⟨_, hyU, z, rfl⟩ := mem_closure_iff_nhds.mp hcl U hU
    exact ⟨z, hyU⟩

/-- Every sequential cluster value is a filter cluster value. -/
theorem seqClusterSet_subset_clusterSet (π : WeakDual.characterSpace ℂ A → Y)
    (ev : X → WeakDual.characterSpace ℂ A) (f : A) (x : Y) :
    seqClusterSet π ev f x ⊆ clusterSet π ev f x := fun _ ⟨u, hπ, hf⟩ ↦
  ⟨Filter.map u Filter.atTop, inferInstance,
    Filter.tendsto_map'_iff.mpr hπ, Filter.tendsto_map'_iff.mpr hf⟩

/-- Over a first-countable base space $Y$, sequential and filter cluster sets coincide. -/
theorem seqClusterSet_eq_clusterSet [FirstCountableTopology Y]
    (π : WeakDual.characterSpace ℂ A → Y) (ev : X → WeakDual.characterSpace ℂ A)
    (f : A) (x : Y) : seqClusterSet π ev f x = clusterSet π ev f x := by
  refine Set.Subset.antisymm (seqClusterSet_subset_clusterSet π ev f x) fun w hw ↦ ?_
  rw [mem_clusterSet_iff_mem_closure_range, mem_closure_iff_seq_limit] at hw
  obtain ⟨p, hp_mem, hp_tend⟩ := hw
  choose u hu using hp_mem
  exact ⟨u,
    ((continuous_fst.tendsto (x, w)).comp hp_tend).congr fun k ↦ congrArg Prod.fst (hu k).symm,
    ((continuous_snd.tendsto (x, w)).comp hp_tend).congr fun k ↦ congrArg Prod.snd (hu k).symm⟩

/-- Under `HasCoronaProperty`, every Gelfand value on $\pi^{-1}(\{x\})$ lies in
$\mathrm{Cl}(f, x)$ whenever $\pi$ is continuous. -/
theorem image_characterFiber_subset_clusterSet_of_hasCoronaProperty
    {π : WeakDual.characterSpace ℂ A → Y} (hπ : Continuous π)
    {ev : X → WeakDual.characterSpace ℂ A} (hev : HasCoronaProperty ev) (f : A) (x : Y) :
    (fun φ ↦ φ f) '' characterFiber π x ⊆ clusterSet π ev f x := by
  rintro w ⟨φ, hφx, rfl⟩
  have heval : Continuous (fun ψ : WeakDual.characterSpace ℂ A ↦ ψ f) :=
    WeakDual.continuous_eval continuous_subtypeVal f
  refine ⟨Filter.comap ev (𝓝 φ),
    Filter.comap_neBot_iff.mpr fun _ hU ↦ (hasCoronaProperty_iff.mp hev).mem_nhds hU, ?_,
    (heval.tendsto φ).comp Filter.tendsto_comap⟩
  have hπφ : Filter.Tendsto π (𝓝 φ) (𝓝 x) := by
    simpa only [mem_characterFiber_iff.mp hφx] using hπ.tendsto φ
  exact hπφ.comp Filter.tendsto_comap

/-- The *Schark cluster value property* for $\pi : \mathfrak{M}(A) \to Y$ and
$\mathrm{ev} : X \to \mathfrak{M}(A)$: every cluster set equals the Gelfand-transform image of the
corresponding character fiber. -/
def HasScharkClusterValueProperty (π : WeakDual.characterSpace ℂ A → Y)
    (ev : X → WeakDual.characterSpace ℂ A) : Prop :=
  ∀ (f : A) (x : Y), clusterSet π ev f x = (fun φ ↦ φ f) '' characterFiber π x

lemma hasScharkClusterValueProperty_def (π : WeakDual.characterSpace ℂ A → Y)
    (ev : X → WeakDual.characterSpace ℂ A) :
    HasScharkClusterValueProperty π ev =
      ∀ (f : A) (x : Y), clusterSet π ev f x = (fun φ ↦ φ f) '' characterFiber π x := rfl

@[simp, grind =]
lemma hasScharkClusterValueProperty_iff {π : WeakDual.characterSpace ℂ A → Y}
    {ev : X → WeakDual.characterSpace ℂ A} :
    HasScharkClusterValueProperty π ev ↔
      ∀ (f : A) (x : Y), clusterSet π ev f x = (fun φ ↦ φ f) '' characterFiber π x := Iff.rfl

/-- The *sequential Schark cluster value property* for $\pi : \mathfrak{M}(A) \to Y$ and
$\mathrm{ev} : X \to \mathfrak{M}(A)$: every sequential cluster set equals the Gelfand-transform
image of the corresponding character fiber. -/
def HasSeqScharkClusterValueProperty (π : WeakDual.characterSpace ℂ A → Y)
    (ev : X → WeakDual.characterSpace ℂ A) : Prop :=
  ∀ (f : A) (x : Y), seqClusterSet π ev f x = (fun φ ↦ φ f) '' characterFiber π x

lemma hasSeqScharkClusterValueProperty_def (π : WeakDual.characterSpace ℂ A → Y)
    (ev : X → WeakDual.characterSpace ℂ A) :
    HasSeqScharkClusterValueProperty π ev =
      ∀ (f : A) (x : Y), seqClusterSet π ev f x = (fun φ ↦ φ f) '' characterFiber π x := rfl

@[simp, grind =]
lemma hasSeqScharkClusterValueProperty_iff {π : WeakDual.characterSpace ℂ A → Y}
    {ev : X → WeakDual.characterSpace ℂ A} :
    HasSeqScharkClusterValueProperty π ev ↔
      ∀ (f : A) (x : Y), seqClusterSet π ev f x = (fun φ ↦ φ f) '' characterFiber π x := Iff.rfl

/-- Over a first-countable base space $Y$, the sequential and filter Schark cluster value
properties are equivalent. -/
theorem hasSeqScharkClusterValueProperty_iff_hasScharkClusterValueProperty
    [FirstCountableTopology Y] (π : WeakDual.characterSpace ℂ A → Y)
    (ev : X → WeakDual.characterSpace ℂ A) :
    HasSeqScharkClusterValueProperty π ev ↔ HasScharkClusterValueProperty π ev := by
  simp only [hasSeqScharkClusterValueProperty_iff, hasScharkClusterValueProperty_iff,
    seqClusterSet_eq_clusterSet]

end ClusterSetSection

section ScharkClusterValueTheorem

variable {A : Type*} [NormedCommRing A] [NormedAlgebra ℂ A] [CompleteSpace A]
variable {X Y : Type*} [TopologicalSpace Y] [T2Space Y]

/-- General inclusion in Schark's Cluster Value Theorem: in a commutative complex Banach algebra
$A$ with continuous $\pi : \mathfrak{M}(A) \to Y$ into a Hausdorff space $Y$, every cluster value
of $f$ at $x$ lies in the Gelfand image of $\pi^{-1}(\{x\})$ (by Banach–Alaoglu compactness). -/
theorem clusterSet_subset_image_characterFiber {π : WeakDual.characterSpace ℂ A → Y}
    (hπ : Continuous π) (ev : X → WeakDual.characterSpace ℂ A) (f : A) (x : Y) :
    clusterSet π ev f x ⊆ (fun φ ↦ φ f) '' characterFiber π x := by
  rintro w ⟨l, hl, hπl, hfl⟩
  have hmap_ne : (Filter.map ev l).NeBot := hl.map ev
  obtain ⟨φ, hφ⟩ := exists_clusterPt_of_compactSpace (Filter.map ev l)
  have hμ_ne : (𝓝 φ ⊓ Filter.map ev l).NeBot := hφ
  have hπφ : π φ = x :=
    tendsto_nhds_unique ((hπ.tendsto φ).mono_left inf_le_left)
      ((Filter.tendsto_map'_iff.mpr hπl).mono_left inf_le_right)
  have heval : Continuous (fun ψ : WeakDual.characterSpace ℂ A ↦ ψ f) :=
    WeakDual.continuous_eval continuous_subtypeVal f
  exact ⟨φ, hπφ, tendsto_nhds_unique ((heval.tendsto φ).mono_left inf_le_left)
    ((Filter.tendsto_map'_iff.mpr hfl).mono_left inf_le_right)⟩

/-- Schark's Cluster Value Theorem: if $\mathrm{ev} : X \to \mathfrak{M}(A)$ satisfies
`HasCoronaProperty` and $\pi : \mathfrak{M}(A) \to Y$ is continuous into a Hausdorff space $Y$,
then $\mathrm{Cl}(f, x) = \{\varphi(f) : \varphi \in \pi^{-1}(\{x\})\}$ for all $f \in A$ and
$x \in Y$. -/
theorem clusterSet_eq_image_characterFiber_of_hasCoronaProperty
    {π : WeakDual.characterSpace ℂ A → Y} (hπ : Continuous π)
    {ev : X → WeakDual.characterSpace ℂ A} (hev : HasCoronaProperty ev) (f : A) (x : Y) :
    clusterSet π ev f x = (fun φ ↦ φ f) '' characterFiber π x :=
  Set.Subset.antisymm (clusterSet_subset_image_characterFiber hπ ev f x)
    (image_characterFiber_subset_clusterSet_of_hasCoronaProperty hπ hev f x)

/-- Sequential Schark Cluster Value Theorem over a first-countable Hausdorff base space $Y$. -/
theorem seqClusterSet_eq_image_characterFiber_of_hasCoronaProperty [FirstCountableTopology Y]
    {π : WeakDual.characterSpace ℂ A → Y} (hπ : Continuous π)
    {ev : X → WeakDual.characterSpace ℂ A} (hev : HasCoronaProperty ev) (f : A) (x : Y) :
    seqClusterSet π ev f x = (fun φ ↦ φ f) '' characterFiber π x :=
  (seqClusterSet_eq_clusterSet π ev f x).trans
    (clusterSet_eq_image_characterFiber_of_hasCoronaProperty hπ hev f x)

/-- `HasCoronaProperty` implies `HasScharkClusterValueProperty` for every continuous projection
into a Hausdorff space $Y$. -/
theorem HasCoronaProperty.hasScharkClusterValueProperty {ev : X → WeakDual.characterSpace ℂ A}
    (hev : HasCoronaProperty ev) {π : WeakDual.characterSpace ℂ A → Y} (hπ : Continuous π) :
    HasScharkClusterValueProperty π ev :=
  fun f x ↦ clusterSet_eq_image_characterFiber_of_hasCoronaProperty hπ hev f x

/-- `HasCoronaProperty` implies `HasSeqScharkClusterValueProperty` for every continuous projection
into a first-countable Hausdorff space $Y$. -/
theorem HasCoronaProperty.hasSeqScharkClusterValueProperty [FirstCountableTopology Y]
    {ev : X → WeakDual.characterSpace ℂ A} (hev : HasCoronaProperty ev)
    {π : WeakDual.characterSpace ℂ A → Y} (hπ : Continuous π) :
    HasSeqScharkClusterValueProperty π ev :=
  fun f x ↦ seqClusterSet_eq_image_characterFiber_of_hasCoronaProperty hπ hev f x

end ScharkClusterValueTheorem

/-! ### Under standard Lean axioms, non-vacuity and sharpness witnesses on $\mathbb{C} \times
\mathbb{C}$ -/

section ProductComplexWitnesses

/-- First-coordinate Gelfand character $(z, w) \mapsto z$ on $\mathbb{C} \times \mathbb{C}$. -/
noncomputable def prodComplexFstCharacter : WeakDual.characterSpace ℂ (ℂ × ℂ) :=
  ⟨ContinuousLinearMap.fst ℂ ℂ ℂ, by
    rw [WeakDual.CharacterSpace.eq_set_map_one_map_mul]; exact ⟨rfl, fun _ _ ↦ rfl⟩⟩

lemma prodComplexFstCharacter_def :
    (prodComplexFstCharacter : ℂ × ℂ → ℂ) = Prod.fst := rfl

@[simp, grind =]
lemma prodComplexFstCharacter_apply (p : ℂ × ℂ) : prodComplexFstCharacter p = p.1 := rfl

/-- Second-coordinate Gelfand character $(z, w) \mapsto w$ on $\mathbb{C} \times \mathbb{C}$. -/
noncomputable def prodComplexSndCharacter : WeakDual.characterSpace ℂ (ℂ × ℂ) :=
  ⟨ContinuousLinearMap.snd ℂ ℂ ℂ, by
    rw [WeakDual.CharacterSpace.eq_set_map_one_map_mul]; exact ⟨rfl, fun _ _ ↦ rfl⟩⟩

lemma prodComplexSndCharacter_def :
    (prodComplexSndCharacter : ℂ × ℂ → ℂ) = Prod.snd := rfl

@[simp, grind =]
lemma prodComplexSndCharacter_apply (p : ℂ × ℂ) : prodComplexSndCharacter p = p.2 := rfl

/-- Complete two-point evaluation map sending `false ↦ fst` and `true ↦ snd` on `ℂ × ℂ`. -/
noncomputable def prodComplexEvalBool (b : Bool) : WeakDual.characterSpace ℂ (ℂ × ℂ) :=
  if b then prodComplexSndCharacter else prodComplexFstCharacter

lemma prodComplexEvalBool_def :
    prodComplexEvalBool =
      fun b ↦ if b then prodComplexSndCharacter else prodComplexFstCharacter := rfl

@[simp, grind =]
lemma prodComplexEvalBool_false : prodComplexEvalBool false = prodComplexFstCharacter := rfl

@[simp, grind =]
lemma prodComplexEvalBool_true : prodComplexEvalBool true = prodComplexSndCharacter := rfl

/-- Proper one-point evaluation map on `ℂ × ℂ` evaluating only at the first coordinate. -/
noncomputable def prodComplexEvalUnit : Unit → WeakDual.characterSpace ℂ (ℂ × ℂ) :=
  Function.const Unit prodComplexFstCharacter

lemma prodComplexEvalUnit_def :
    prodComplexEvalUnit = Function.const Unit prodComplexFstCharacter := rfl

@[simp, grind =]
lemma prodComplexEvalUnit_apply (u : Unit) :
    prodComplexEvalUnit u = prodComplexFstCharacter := rfl

private lemma prodComplex_character_eq_fst_or_snd (φ : WeakDual.characterSpace ℂ (ℂ × ℂ)) :
    φ = prodComplexFstCharacter ∨ φ = prodComplexSndCharacter := by
  have hmul : φ (1, 0) * φ (0, 1) = 0 := by rw [← map_mul]; convert map_zero φ; ext <;> simp
  have hadd : φ (1, 0) + φ (0, 1) = 1 := by rw [← map_add]; convert map_one φ; ext <;> simp
  have hd : ∀ p : ℂ × ℂ, p = p.1 • ((1, 0) : ℂ × ℂ) + p.2 • ((0, 1) : ℂ × ℂ) := fun _ ↦ by
    ext <;> simp
  rcases mul_eq_zero.mp hmul with h1 | h2
  · refine .inr (by ext p; rw [hd p, map_add, map_smul, map_smul, h1,
      (by rwa [h1, zero_add] at hadd : φ (0, 1) = 1)]; simp)
  · refine .inl (by ext p; rw [hd p, map_add, map_smul, map_smul, h2,
      (by rwa [h2, add_zero] at hadd : φ (1, 0) = 1)]; simp)

/-- Under standard Lean axioms, non-vacuity witness: the two-point evaluation map on $\mathbb{C}
\times \mathbb{C}$
satisfies `HasCoronaProperty`. -/
theorem hasCoronaProperty_prodComplexEvalBool : HasCoronaProperty prodComplexEvalBool :=
  hasCoronaProperty_iff.mpr <| Function.Surjective.denseRange fun φ ↦
    (prodComplex_character_eq_fst_or_snd φ).elim (fun h ↦ ⟨false, h.symm⟩) fun h ↦ ⟨true, h.symm⟩

/-- Under standard Lean axioms, non-vacuity witness: `prodComplexEvalBool` satisfies
`HasScharkClusterValueProperty`
for the constant projection to $\mathbb{C}$. -/
theorem hasScharkClusterValueProperty_prodComplexEvalBool :
    HasScharkClusterValueProperty (fun _ ↦ (0 : ℂ)) prodComplexEvalBool :=
  hasCoronaProperty_prodComplexEvalBool.hasScharkClusterValueProperty continuous_const

/-- Under standard Lean axioms, witness of surjectivity of $S_f$ on $\mathbb{C} \times \mathbb{C}$
for the idempotent
basis tuple $((1, 0), (0, 1))$. -/
theorem surjective_coronaOp_prodComplex_basis :
    Function.Surjective (coronaOp ![((1 : ℂ), (0 : ℂ)), (0, 1)]) := by
  rw [surjective_coronaOp_iff_one_mem_range]
  refine ⟨![((1 : ℂ), (0 : ℂ)), (0, 1)], ?_⟩
  simp only [coronaOp_apply, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  ext <;> simp

/-- Under standard Lean axioms, witness of non-surjectivity of $S_f$ on $\mathbb{C} \times
\mathbb{C}$ for the
degenerate $1$-tuple $((1, 0))$. -/
theorem not_surjective_coronaOp_prodComplex_fst :
    ¬ Function.Surjective (coronaOp ![((1 : ℂ), (0 : ℂ))]) := by
  rw [surjective_coronaOp_iff_forall_character_exists_ne_zero]; push Not
  exact ⟨prodComplexSndCharacter, fun j ↦ by rw [Fin.eq_zero j]; simp⟩

private lemma not_hasCoronaProperty_const_fst {X : Type*} :
    ¬ HasCoronaProperty (fun _ : X ↦ prodComplexFstCharacter) := by
  rw [hasCoronaProperty_iff_forall_surjective_coronaOp]; intro hcor
  refine not_surjective_coronaOp_prodComplex_fst
    (hcor 1 Nat.one_pos ![((1 : ℂ), (0 : ℂ))] ⟨1 / 2, by norm_num, fun _ ↦ ?_⟩)
  simp only [Fin.sum_univ_one, Matrix.cons_val_zero, prodComplexFstCharacter_apply, norm_one]
  norm_num

private lemma not_hasScharkClusterValueProperty_const_fst {X : Type*} :
    ¬ HasScharkClusterValueProperty (fun _ ↦ (0 : ℂ)) (fun _ : X ↦ prodComplexFstCharacter) := by
  intro hschark
  have hmem : (1 : ℂ) ∈ (fun φ : WeakDual.characterSpace ℂ (ℂ × ℂ) ↦ φ (0, 1)) ''
      characterFiber (fun _ ↦ (0 : ℂ)) 0 := ⟨prodComplexSndCharacter, rfl, rfl⟩
  rw [← hschark (0, 1) 0] at hmem; rcases hmem with ⟨l, hl, _, hfl⟩
  exact zero_ne_one (tendsto_nhds_unique tendsto_const_nhds hfl)

/-- standard Lean axioms `[Nontrivial]`-domain sharpness witness: the constant first-coordinate
map on `Bool`
into $\mathfrak{M}(\mathbb{C} \times \mathbb{C})$ fails `HasCoronaProperty`. -/
theorem not_hasCoronaProperty_prodComplexEvalBool_sub :
    ¬ HasCoronaProperty (fun _ : Bool ↦ prodComplexFstCharacter) :=
  not_hasCoronaProperty_const_fst

/-- Sharpness (under standard Lean axioms) witness: `prodComplexEvalUnit` fails `HasCoronaProperty`.
-/
theorem not_hasCoronaProperty_prodComplexEvalUnit : ¬ HasCoronaProperty prodComplexEvalUnit :=
  not_hasCoronaProperty_const_fst

/-- standard Lean axioms `[Nontrivial]`-domain sharpness witness: dropping `HasCoronaProperty`
causes
`HasScharkClusterValueProperty` to fail for `Bool → characterSpace ℂ (ℂ × ℂ)`. -/
theorem not_hasScharkClusterValueProperty_prodComplexEvalBool_sub :
    ¬ HasScharkClusterValueProperty (fun _ ↦ (0 : ℂ)) (fun _ : Bool ↦ prodComplexFstCharacter) :=
  not_hasScharkClusterValueProperty_const_fst

/-- Sharpness (under standard Lean axioms) witness: dropping `HasCoronaProperty` causes
`HasScharkClusterValueProperty` to fail for `prodComplexEvalUnit`. -/
theorem not_hasScharkClusterValueProperty_prodComplexEvalUnit :
    ¬ HasScharkClusterValueProperty (fun _ ↦ (0 : ℂ)) prodComplexEvalUnit :=
  not_hasScharkClusterValueProperty_const_fst

end ProductComplexWitnesses

end BanachAlgebra
