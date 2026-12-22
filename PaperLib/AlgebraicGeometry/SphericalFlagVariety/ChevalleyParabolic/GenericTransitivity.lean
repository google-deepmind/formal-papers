/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.SphericalFlagVariety.ChevalleyParabolic.Basic

/-!
# Generic Transitivity, Dense Open Borel Orbits, and Double-Flag Sphericity on Chevalley Flags

This module develops, under standard Lean axioms, Zariski-topological generic multi-transitivity
(`IsGenericallyTransitiveOnFlag`, `flagGenericTransitivityDeg`), dense open Borel-orbit
predicates (`HasOpenBorelMultipleFlagOrbit`, `HasOpenBorelDoubleFlagOrbit`), and double-flag
sphericity (`IsSphericalDoubleFlag`) for split semisimple Chevalley groups
`TauCeti.DynkinType.ChevalleyDatum`, together with monotonicity, orbit-finiteness transfer
theorems, and finite-field Zariski discreteness pathology lemmas.

## Main definitions

All declarations below live in
`PaperLib.AlgebraicGeometry.SphericalFlagVariety.ChevalleyParabolic`:
- `IsGenericallyTransitiveOnFlag`: existence of a Zariski-open and dense diagonal $G(K)$-orbit on
  $(G(K) / P_J(K))^n$.
- `flagGenericTransitivityDeg`: generic transitivity degree $\mathrm{gtd}_K(G(K) / P_J(K))$ in
  $\mathbb{N}_\infty$.
- `HasOpenBorelMultipleFlagOrbit`, `HasOpenBorelDoubleFlagOrbit`: existence of a Zariski-open and
  dense diagonal $B(K)$-orbit on multiple and double flag spaces.
- `doubleFlagHomeomorphMultipleFlag`: canonical homeomorphism identifying $(G/P_I) \times (G/P_J)$
  with the 2-factor multiple flag space indexed by `![I, J]`.
- `IsSphericalDoubleFlag`: finiteness of diagonal $B(K)$-orbits on $(G/P_I) \times (G/P_J)$ over
  an infinite field $K$.

## Main results

- `isGenericallyTransitiveOnFlag_iff_exists_dense_isOpen_subset_orbit`
- `hasOpenBorelDoubleFlagOrbit_iff_multipleFlag`
- `isGenericallyTransitiveOnFlag_zero`, `isGenericallyTransitiveOnFlag_one`,
  `isGenericallyTransitiveOnFlag_mono_parabolic`, `isGenericallyTransitiveOnFlag_mono_nat`,
  `flagGenericTransitivityDeg_mono_parabolic`,
  `isGenericallyTransitiveOnFlag_iff_le_flagGenericTransitivityDeg`
- `isGenericallyTransitiveOnFlag_three_of_hasOpenBorelDoubleFlagOrbit`,
  `finite_flagProdOrbit_of_finite_borelOrbit`, `finite_tripleFlagOrbit_of_isSphericalDoubleFlag`
- Finite-field Zariski discreteness pathology lemmas:
  `multipleFlagTopology_eq_bot_of_finite`, `flagTupleTopology_eq_bot_of_finite`,
  `doubleFlagTopology_eq_bot_of_finite`.

## References

- M. Brion, *Quelques propriétés des espaces homogènes sphériques*, Manuscripta Math. 55 (1986),
  191–198, DOI: 10.1007/BF01168684.
- È. B. Vinberg, *Complexity of actions of reductive groups*, Funct. Anal. Appl. 20 (1986), 1–11,
  DOI: 10.1007/BF01077308.
- F. Knop, *On the set of orbits for a Borel subgroup*, Comment. Math. Helv. 70 (1995), 285–309,
  DOI: 10.1007/BF02566009.
- P. Magyar, J. Weyman, and A. Zelevinsky, *Multiple flag varieties of finite type*, Adv. Math.
  141 (1999), 97–118, DOI: 10.1006/aima.1998.1776.
- D. A. Timashev, *Homogeneous Spaces and Equivariant Embeddings*, Encyclopaedia Math. Sci. 138,
  Springer, Berlin, 2011, DOI: 10.1007/978-3-642-18399-7.
-/

public section

open scoped MatrixGroups
open TauCeti TauCeti.DynkinType

namespace PaperLib.AlgebraicGeometry.SphericalFlagVariety.ChevalleyParabolic

variable {t : DynkinType} {ht : t.Valid} (D : ChevalleyDatum t ht)

/-! ### Generic Transitivity, Dense Open Borel Orbits, and Double-Flag Sphericity -/

section Predicates

variable (K : Type*) [Field K]

/-- The group $D.\mathrm{points}(K)$ acts **generically transitively** on the $n$-fold flag tuple
$(G(K) / P_J(K))^n$ if there exists an $n$-tuple of flags whose diagonal $G(K)$-orbit is both
Zariski-open and dense in `flagTupleTopology`. -/
@[expose] def IsGenericallyTransitiveOnFlag (J : Set (Fin t.rank)) (n : ℕ) : Prop :=
  ∃ x : Fin n → D.points K ⧸ D.standardParabolic K J,
    @IsOpen _ (D.flagTupleTopology K J n) (MulAction.orbit (D.points K) x) ∧
      @Dense _ (D.flagTupleTopology K J n) (MulAction.orbit (D.points K) x)

/-- Generic $n$-transitivity on $(G(K) / P_J(K))^n$ holds if and only if some diagonal
$G(K)$-orbit contains a nonempty dense Zariski-open subset. -/
theorem isGenericallyTransitiveOnFlag_iff_exists_dense_isOpen_subset_orbit
    (J : Set (Fin t.rank)) (n : ℕ) :
    IsGenericallyTransitiveOnFlag D K J n ↔
      ∃ x : Fin n → D.points K ⧸ D.standardParabolic K J,
        ∃ U : Set (Fin n → D.points K ⧸ D.standardParabolic K J),
          @IsOpen _ (D.flagTupleTopology K J n) U ∧
            @Dense _ (D.flagTupleTopology K J n) U ∧
            U.Nonempty ∧
            U ⊆ MulAction.orbit (D.points K) x := by
  let _ : TopologicalSpace (Fin n → D.points K ⧸ D.standardParabolic K J) :=
    D.flagTupleTopology K J n
  constructor
  · rintro ⟨x, hx, hdx⟩
    exact ⟨x, MulAction.orbit (D.points K) x, hx, hdx,
      ⟨x, MulAction.mem_orbit_self x⟩, Set.Subset.rfl⟩
  · rintro ⟨x, U, hU, hUdense, ⟨y, hyU⟩, hUsub⟩
    refine ⟨x, ?_, hUdense.mono hUsub⟩
    have horb : MulAction.orbit (D.points K) x =
        ⋃ g : D.points K, (D.flagTupleLeftMulHomeomorph K J n g) '' U := by
      ext z
      simp only [Set.mem_iUnion, Set.mem_image, ChevalleyDatum.flagTupleLeftMulHomeomorph_apply]
      constructor
      · intro hz
        rw [← MulAction.orbit_eq_iff.mpr (hUsub hyU)] at hz
        rcases MulAction.mem_orbit_iff.mp hz with ⟨g, rfl⟩
        exact ⟨g, y, hyU, rfl⟩
      · rintro ⟨g, w, hwU, rfl⟩
        rcases MulAction.mem_orbit_iff.mp (hUsub hwU) with ⟨h, rfl⟩
        exact MulAction.mem_orbit_iff.mpr ⟨g * h, mul_smul g h x⟩
    rw [horb]
    exact isOpen_iUnion fun g ↦ (D.flagTupleLeftMulHomeomorph K J n g).isOpenMap U hU

/-- The **generic transitivity degree** of $G(K) / P_J(K)$: the supremum in $\mathbb{N}_\infty$
of all $n \in \mathbb{N}$ such that $G(K)$ acts generically transitively on $(G(K) / P_J(K))^n$. -/
@[expose] noncomputable def flagGenericTransitivityDeg (J : Set (Fin t.rank)) : ℕ∞ :=
  ⨆ (n : ℕ) (_ : IsGenericallyTransitiveOnFlag D K J n), (n : ℕ∞)

/-- Generic $n$-transitivity implies $n \le \mathrm{gtd}(G(K) / P_J(K))$. -/
theorem le_flagGenericTransitivityDeg {J : Set (Fin t.rank)} {n : ℕ}
    (h : IsGenericallyTransitiveOnFlag D K J n) :
    (n : ℕ∞) ≤ flagGenericTransitivityDeg D K J :=
  le_iSup₂ (f := fun (k : ℕ) (_ : IsGenericallyTransitiveOnFlag D K J k) ↦ (k : ℕ∞)) n h

/-- Upper-bound characterization of `flagGenericTransitivityDeg`:
$\mathrm{gtd}(G(K) / P_J(K)) \le d$ if and only if every generically transitive tuple length $n$
satisfies $n \le d$. -/
theorem flagGenericTransitivityDeg_le_iff {J : Set (Fin t.rank)} {d : ℕ∞} :
    flagGenericTransitivityDeg D K J ≤ d ↔
      ∀ n : ℕ, IsGenericallyTransitiveOnFlag D K J n → (n : ℕ∞) ≤ d := iSup₂_le_iff

/-- The Borel subgroup $B(K)$ has a **dense open diagonal orbit** on the multiple flag space
$\prod_{a \in \mathrm{Fin}\, m} G(K) / P_{J(a)}(K)$ in `multipleFlagTopology`. -/
@[expose] def HasOpenBorelMultipleFlagOrbit {m : ℕ} (J : Fin m → Set (Fin t.rank)) : Prop :=
  ∃ x : ∀ a : Fin m, D.points K ⧸ D.standardParabolic K (J a),
    @IsOpen _ (D.multipleFlagTopology K J) (MulAction.orbit (D.borelSubgroup K) x) ∧
      @Dense _ (D.multipleFlagTopology K J) (MulAction.orbit (D.borelSubgroup K) x)

/-- The Borel subgroup $B(K)$ has a **dense open diagonal orbit** on the double flag space
$(G(K) / P_I(K)) \times (G(K) / P_J(K))$ in `doubleFlagTopology`. -/
@[expose] def HasOpenBorelDoubleFlagOrbit (I J : Set (Fin t.rank)) : Prop :=
  ∃ x : (D.points K ⧸ D.standardParabolic K I) × (D.points K ⧸ D.standardParabolic K J),
    @IsOpen _ (D.doubleFlagTopology K I J) (MulAction.orbit (D.borelSubgroup K) x) ∧
      @Dense _ (D.doubleFlagTopology K I J) (MulAction.orbit (D.borelSubgroup K) x)

/-- Canonical homeomorphism identifying the double flag space $(G/P_I) \times (G/P_J)$ with the
2-factor multiple flag space indexed by `![I, J]`. -/
@[expose] noncomputable def doubleFlagHomeomorphMultipleFlag (I J : Set (Fin t.rank)) :
    @Homeomorph
      ((D.points K ⧸ D.standardParabolic K I) × (D.points K ⧸ D.standardParabolic K J))
      (∀ a : Fin 2, D.points K ⧸ D.standardParabolic K (![I, J] a))
      (D.doubleFlagTopology K I J) (D.multipleFlagTopology K ![I, J]) :=
  @Homeomorph.mk _ _ (D.doubleFlagTopology K I J) (D.multipleFlagTopology K ![I, J])
    { toFun := fun p a ↦ match a with | ⟨0, _⟩ => p.1 | ⟨1, _⟩ => p.2
      invFun := fun f ↦ (f 0, f 1)
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun f ↦ by ext a; fin_cases a <;> rfl }
    (by
      let _ : TopologicalSpace
          ((D.points K ⧸ D.standardParabolic K I) × (D.points K ⧸ D.standardParabolic K J)) :=
        D.doubleFlagTopology K I J
      let _ : TopologicalSpace
          (∀ a : Fin 2, D.points K ⧸ D.standardParabolic K (![I, J] a)) :=
        D.multipleFlagTopology K ![I, J]
      rw [continuous_def]
      intro U hU
      rw [ChevalleyDatum.isOpen_doubleFlagTopology_iff]
      rw [ChevalleyDatum.isOpen_multipleFlagTopology_iff] at hU
      have hpre : (fun g : Fin 2 → D.points K ↦
            ((g 0 : D.points K ⧸ D.standardParabolic K I),
             (g 1 : D.points K ⧸ D.standardParabolic K J))) ⁻¹'
            ((fun p a ↦ match a with | ⟨0, _⟩ => p.1 | ⟨1, _⟩ => p.2) ⁻¹' U) =
          (fun g : Fin 2 → D.points K ↦ fun a : Fin 2 ↦
            (g a : D.points K ⧸ D.standardParabolic K (![I, J] a))) ⁻¹' U := by
        ext g
        have heq : (fun a : Fin 2 ↦ match a with
            | ⟨0, _⟩ => (g 0 : D.points K ⧸ D.standardParabolic K I)
            | ⟨1, _⟩ => (g 1 : D.points K ⧸ D.standardParabolic K J)) =
          (fun a : Fin 2 ↦ (g a : D.points K ⧸ D.standardParabolic K (![I, J] a))) := by
          ext a; fin_cases a <;> rfl
        exact iff_of_eq (congrArg (· ∈ U) heq)
      rwa [hpre])
    (by
      let _ : TopologicalSpace
          ((D.points K ⧸ D.standardParabolic K I) × (D.points K ⧸ D.standardParabolic K J)) :=
        D.doubleFlagTopology K I J
      let _ : TopologicalSpace
          (∀ a : Fin 2, D.points K ⧸ D.standardParabolic K (![I, J] a)) :=
        D.multipleFlagTopology K ![I, J]
      rw [continuous_def]
      intro U hU
      rw [ChevalleyDatum.isOpen_multipleFlagTopology_iff]
      rw [ChevalleyDatum.isOpen_doubleFlagTopology_iff] at hU
      exact hU)

/-- Evaluation of `doubleFlagHomeomorphMultipleFlag` at index `0`. -/
@[simp]
theorem doubleFlagHomeomorphMultipleFlag_apply_zero (I J : Set (Fin t.rank))
    (p : (D.points K ⧸ D.standardParabolic K I) × (D.points K ⧸ D.standardParabolic K J)) :
    doubleFlagHomeomorphMultipleFlag D K I J p 0 = p.1 := rfl

/-- Evaluation of `doubleFlagHomeomorphMultipleFlag` at index `1`. -/
@[simp]
theorem doubleFlagHomeomorphMultipleFlag_apply_one (I J : Set (Fin t.rank))
    (p : (D.points K ⧸ D.standardParabolic K I) × (D.points K ⧸ D.standardParabolic K J)) :
    doubleFlagHomeomorphMultipleFlag D K I J p 1 = p.2 := rfl

/-- Evaluation formula for the inverse of `doubleFlagHomeomorphMultipleFlag`. -/
@[simp]
theorem doubleFlagHomeomorphMultipleFlag_symm_apply (I J : Set (Fin t.rank))
    (f : ∀ a : Fin 2, D.points K ⧸ D.standardParabolic K (![I, J] a)) :
    (@Homeomorph.symm _ _ (D.doubleFlagTopology K I J) (D.multipleFlagTopology K ![I, J])
      (doubleFlagHomeomorphMultipleFlag D K I J)) f = (f 0, f 1) := rfl

private theorem dense_image_of_continuous_surjective {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] {f : X → Y} (hf_cont : Continuous f)
    (hf_surj : Function.Surjective f) {s : Set X} (hs : Dense s) : Dense (f '' s) := by
  rw [dense_iff_closure_eq, Set.eq_univ_iff_forall]
  intro y
  obtain ⟨x, rfl⟩ := hf_surj y
  exact image_closure_subset_closure_image hf_cont ⟨x, hs.closure_eq ▸ Set.mem_univ x, rfl⟩

/-- Having a dense open $B(K)$-orbit on $(G/P_I) \times (G/P_J)$ is equivalent to having a dense
open $B(K)$-orbit on the 2-factor multiple flag space indexed by `![I, J]`. -/
theorem hasOpenBorelDoubleFlagOrbit_iff_multipleFlag (I J : Set (Fin t.rank)) :
    HasOpenBorelDoubleFlagOrbit D K I J ↔ HasOpenBorelMultipleFlagOrbit D K ![I, J] := by
  let _ : TopologicalSpace
      ((D.points K ⧸ D.standardParabolic K I) × (D.points K ⧸ D.standardParabolic K J)) :=
    D.doubleFlagTopology K I J
  let _ : TopologicalSpace (∀ a : Fin 2, D.points K ⧸ D.standardParabolic K (![I, J] a)) :=
    D.multipleFlagTopology K ![I, J]
  let smulF (S : Set (Fin t.rank)) :
      SMul (D.borelSubgroup K) (D.points K ⧸ D.standardParabolic K S) := inferInstance
  let _ : SMul (D.borelSubgroup K)
      (∀ a : Fin 2, D.points K ⧸ D.standardParabolic K (![I, J] a)) :=
    @Pi.instSMul _ _ _ (fun a ↦ smulF (![I, J] a))
  let e := doubleFlagHomeomorphMultipleFlag D K I J
  have he : ∀ (b : D.borelSubgroup K)
      (x : (D.points K ⧸ D.standardParabolic K I) × (D.points K ⧸ D.standardParabolic K J)),
      e (b • x) = b • e x := fun b x ↦ by ext a; fin_cases a <;> rfl
  have horb_eq : ∀ (x : (D.points K ⧸ D.standardParabolic K I) ×
      (D.points K ⧸ D.standardParabolic K J)),
      MulAction.orbit (D.borelSubgroup K) (e x) =
        e '' MulAction.orbit (D.borelSubgroup K) x := by
    intro x
    ext y
    exact ⟨fun ⟨b, hb⟩ ↦ ⟨b • x, ⟨b, rfl⟩, (he b x).trans hb⟩,
      fun ⟨_, ⟨b, rfl⟩, hy⟩ ↦ ⟨b, (he b x).symm.trans hy⟩⟩
  constructor
  · rintro ⟨x, hx, hdx⟩
    refine ⟨e x, ?_, ?_⟩
    · rw [horb_eq x]
      exact e.isOpenMap _ hx
    · rw [horb_eq x]
      exact dense_image_of_continuous_surjective e.continuous e.surjective hdx
  · rintro ⟨y, hy, hdy⟩
    have hpre : MulAction.orbit (D.borelSubgroup K) (e.symm y) =
        e.symm '' MulAction.orbit (D.borelSubgroup K) y := by
      have h := horb_eq (e.symm y)
      rw [e.apply_symm_apply] at h
      ext x
      simp only [h, Set.mem_image]
      exact ⟨fun hx ↦ ⟨e x, ⟨x, hx, rfl⟩, e.symm_apply_apply x⟩,
        fun ⟨_, ⟨z, hz, rfl⟩, hx⟩ ↦ by simpa [← hx, e.symm_apply_apply] using hz⟩
    refine ⟨e.symm y, ?_, ?_⟩
    · rw [hpre]
      exact e.symm.isOpenMap _ hy
    · rw [hpre]
      exact dense_image_of_continuous_surjective e.symm.continuous e.symm.surjective hdy

/-- Over an infinite field $K$, the double flag space $(G(K) / P_I(K)) \times (G(K) / P_J(K))$
is **spherical** if the Borel subgroup $B(K)$ has finitely many diagonal orbits on it. -/
@[expose]
def IsSphericalDoubleFlag (I J : Set (Fin t.rank)) : Prop :=
  Infinite K ∧
    Finite (MulAction.orbitRel.Quotient (D.borelSubgroup K)
      ((D.points K ⧸ D.standardParabolic K I) × (D.points K ⧸ D.standardParabolic K J)))

end Predicates

/-! ### Transfer Theorems -/

section TransferTheorems

/-- Every Chevalley flag space is generically $0$-transitive. -/
theorem isGenericallyTransitiveOnFlag_zero (K : Type*) [Field K] (J : Set (Fin t.rank)) :
    IsGenericallyTransitiveOnFlag D K J 0 := by
  let _ : TopologicalSpace (Fin 0 → D.points K ⧸ D.standardParabolic K J) :=
    D.flagTupleTopology K J 0
  have huniv : MulAction.orbit (D.points K) (Fin.elim0 : Fin 0 →
      D.points K ⧸ D.standardParabolic K J) = Set.univ := by
    ext x; exact ⟨fun _ ↦ trivial, fun _ ↦ ⟨1, Subsingleton.elim _ _⟩⟩
  refine ⟨Fin.elim0, ?_, ?_⟩
  · rw [huniv]; exact isOpen_univ
  · rw [huniv]; exact dense_univ

/-- Every Chevalley flag space is generically $1$-transitive (transitive on single flags). -/
theorem isGenericallyTransitiveOnFlag_one (K : Type*) [Field K] (J : Set (Fin t.rank)) :
    IsGenericallyTransitiveOnFlag D K J 1 := by
  let _ : TopologicalSpace (Fin 1 → D.points K ⧸ D.standardParabolic K J) :=
    D.flagTupleTopology K J 1
  have huniv : MulAction.orbit (D.points K)
      (fun _ : Fin 1 ↦ ((1 : D.points K) : D.points K ⧸ D.standardParabolic K J)) =
      Set.univ := by
    ext x
    simp only [Set.mem_univ, iff_true, MulAction.mem_orbit_iff]
    obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective (x 0)
    exact ⟨g, funext fun i ↦ by fin_cases i; simpa [MulAction.Quotient.smul_mk] using hg⟩
  refine ⟨fun _ ↦ ((1 : D.points K) : D.points K ⧸ D.standardParabolic K J), ?_, ?_⟩
  · rw [huniv]; exact isOpen_univ
  · rw [huniv]; exact dense_univ

/-- Generic $n$-transitivity is monotone in the parabolic index set $I \subseteq J$. -/
theorem isGenericallyTransitiveOnFlag_mono_parabolic {K : Type*} [Field K]
    {I J : Set (Fin t.rank)} {n : ℕ} (hIJ : I ⊆ J)
    (h : IsGenericallyTransitiveOnFlag D K I n) : IsGenericallyTransitiveOnFlag D K J n := by
  rcases h with ⟨x, hx, hdx⟩
  let q : (Fin n → D.points K ⧸ D.standardParabolic K I) →
      (Fin n → D.points K ⧸ D.standardParabolic K J) :=
    fun y k ↦ Subgroup.quotientMapOfLE (D.standardParabolic_mono K hIJ) (y k)
  have hq : ∀ (g : D.points K) (y : Fin n → D.points K ⧸ D.standardParabolic K I),
      q (g • y) = g • q y := fun g y ↦ funext fun k ↦ by
    change Subgroup.quotientMapOfLE (D.standardParabolic_mono K hIJ) (g • y k) =
      g • Subgroup.quotientMapOfLE (D.standardParabolic_mono K hIJ) (y k)
    generalize y k = c
    induction c using QuotientGroup.induction_on with
    | H a => simp only [MulAction.Quotient.smul_mk, Subgroup.quotientMapOfLE_apply_mk]
  have horb : MulAction.orbit (D.points K) (q x) = q '' MulAction.orbit (D.points K) x := by
    ext z
    simp only [Set.mem_image, MulAction.mem_orbit_iff]
    exact ⟨fun ⟨g, hg⟩ ↦ ⟨g • x, ⟨g, rfl⟩, (hq g x).trans hg⟩,
      fun ⟨_, ⟨g, rfl⟩, hz⟩ ↦ ⟨g, (hq g x).symm.trans hz⟩⟩
  have hq_cont : @Continuous _ _ (D.flagTupleTopology K I n) (D.flagTupleTopology K J n) q := by
    let _ : TopologicalSpace (Fin n → D.points K) := D.pointsTupleTopology K n
    let _ : TopologicalSpace (Fin n → D.points K ⧸ D.standardParabolic K I) :=
      D.flagTupleTopology K I n
    let _ : TopologicalSpace (Fin n → D.points K ⧸ D.standardParabolic K J) :=
      D.flagTupleTopology K J n
    rw [ChevalleyDatum.flagTupleTopology_def, ChevalleyDatum.multipleFlagTopology_def]
    refine continuous_coinduced_dom.mpr ?_
    change @Continuous _ _ (D.pointsTupleTopology K n) (D.flagTupleTopology K J n)
      (fun g : Fin n → D.points K ↦ fun k ↦ (g k : D.points K ⧸ D.standardParabolic K J))
    rw [ChevalleyDatum.flagTupleTopology_def, ChevalleyDatum.multipleFlagTopology_def]
    exact continuous_coinduced_rng
  have hq_surj : Function.Surjective q := fun z ↦ by
    choose g hg using fun k ↦ QuotientGroup.mk_surjective (z k)
    exact ⟨fun k ↦ (g k : D.points K ⧸ D.standardParabolic K I), funext hg⟩
  refine ⟨q x, ?_, ?_⟩
  · rw [horb]; exact D.isOpenMap_flagTupleParabolicQuotient K hIJ n _ hx
  · rw [horb]; exact @dense_image_of_continuous_surjective _ _
      (D.flagTupleTopology K I n) (D.flagTupleTopology K J n) q hq_cont hq_surj _ hdx

private theorem continuous_pointsTuple_castLE (K : Type*) [Field K] {m n : ℕ} (hmn : m ≤ n) :
    @Continuous _ _ (D.pointsTupleTopology K n) (D.pointsTupleTopology K m)
      (fun g : Fin n → D.points K ↦ g ∘ Fin.castLE hmn) := by
  let _ : TopologicalSpace (Fin n → Matrix (Fin D.dim) (Fin D.dim) K) :=
    MatrixTupleZariski.topology D.dim n K
  let _ : TopologicalSpace (Fin m → Matrix (Fin D.dim) (Fin D.dim) K) :=
    MatrixTupleZariski.topology D.dim m K
  let _ : TopologicalSpace (Fin n → D.points K) := D.pointsTupleTopology K n
  rw [D.pointsTupleTopology_def K m, continuous_induced_rng]
  have hmat : @Continuous _ _ (MatrixTupleZariski.topology D.dim n K)
      (MatrixTupleZariski.topology D.dim m K)
      (fun M : Fin n → Matrix (Fin D.dim) (Fin D.dim) K ↦ M ∘ Fin.castLE hmn) :=
    MatrixTupleZariski.continuous_of_polynomial_coords
      (fun M ↦ M ∘ Fin.castLE hmn)
      (fun k r c ↦ MvPolynomial.X (Fin.castLE hmn k, r, c))
      (fun M k r c ↦ by simp)
  have hdom : @Continuous _ _ (D.pointsTupleTopology K n)
      (MatrixTupleZariski.topology D.dim n K)
      (fun g : Fin n → D.points K ↦ fun k ↦
        ((g k : GL (Fin D.dim) K) : Matrix (Fin D.dim) (Fin D.dim) K)) := by
    rw [D.pointsTupleTopology_def K n]
    exact continuous_induced_dom
  exact hmat.comp hdom

/-- Generic transitivity on flag tuples is downward monotone in the tuple length $m \le n$. -/
theorem isGenericallyTransitiveOnFlag_mono_nat {K : Type*} [Field K]
    {J : Set (Fin t.rank)} {m n : ℕ} (hmn : m ≤ n)
    (h : IsGenericallyTransitiveOnFlag D K J n) : IsGenericallyTransitiveOnFlag D K J m := by
  rcases h with ⟨x, hx, hdx⟩
  let proj : (Fin n → D.points K ⧸ D.standardParabolic K J) →
      (Fin m → D.points K ⧸ D.standardParabolic K J) := fun y ↦ y ∘ Fin.castLE hmn
  have horb : MulAction.orbit (D.points K) (proj x) =
      proj '' MulAction.orbit (D.points K) x := by
    ext z
    simp only [Set.mem_image, MulAction.mem_orbit_iff]
    exact ⟨fun ⟨g, hg⟩ ↦ ⟨g • x, ⟨g, rfl⟩, hg⟩, fun ⟨_, ⟨g, rfl⟩, hz⟩ ↦ ⟨g, hz⟩⟩
  have hproj_cont :
      @Continuous _ _ (D.flagTupleTopology K J n) (D.flagTupleTopology K J m) proj := by
    let _ : TopologicalSpace (Fin n → D.points K) := D.pointsTupleTopology K n
    let _ : TopologicalSpace (Fin m → D.points K) := D.pointsTupleTopology K m
    let _ : TopologicalSpace (Fin n → D.points K ⧸ D.standardParabolic K J) :=
      D.flagTupleTopology K J n
    let _ : TopologicalSpace (Fin m → D.points K ⧸ D.standardParabolic K J) :=
      D.flagTupleTopology K J m
    change @Continuous _ _ (D.flagTupleTopology K J n) (D.flagTupleTopology K J m) proj
    rw [D.flagTupleTopology_def K J n, D.multipleFlagTopology_def, continuous_coinduced_dom]
    change @Continuous _ _ (D.pointsTupleTopology K n) (D.flagTupleTopology K J m)
      ((fun g : Fin m → D.points K ↦ fun a ↦ (g a : D.points K ⧸ D.standardParabolic K J)) ∘
        (fun g : Fin n → D.points K ↦ g ∘ Fin.castLE hmn))
    refine Continuous.comp ?_ (continuous_pointsTuple_castLE D K hmn)
    rw [D.flagTupleTopology_def K J m, D.multipleFlagTopology_def]
    exact continuous_coinduced_rng
  have hproj_surj : Function.Surjective proj := fun z ↦ by
    refine ⟨fun k ↦ if hk : k.val < m then z ⟨k.val, hk⟩ else
        ((1 : D.points K) : D.points K ⧸ D.standardParabolic K J), funext fun k ↦ ?_⟩
    change (if hk : (Fin.castLE hmn k).val < m then z ⟨(Fin.castLE hmn k).val, hk⟩ else _) = z k
    simp [k.isLt]
  refine ⟨proj x, ?_, ?_⟩
  · rw [horb]; exact D.isOpenMap_flagTupleCastLE K hmn J _ hx
  · rw [horb]; exact @dense_image_of_continuous_surjective _ _
      (D.flagTupleTopology K J n) (D.flagTupleTopology K J m) proj hproj_cont hproj_surj _ hdx

/-- The generic transitivity degree is monotone under parabolic inclusions $I \subseteq J$. -/
theorem flagGenericTransitivityDeg_mono_parabolic {K : Type*} [Field K]
    {I J : Set (Fin t.rank)} (hIJ : I ⊆ J) :
    flagGenericTransitivityDeg D K I ≤ flagGenericTransitivityDeg D K J :=
  (flagGenericTransitivityDeg_le_iff D K).mpr fun _ h ↦
    le_flagGenericTransitivityDeg D K (isGenericallyTransitiveOnFlag_mono_parabolic D hIJ h)

/-- Generic $n$-transitivity on $(G(K) / P_J(K))^n$ holds if and only if
$n \le \mathrm{gtd}_K(G(K) / P_J(K))$. -/
theorem isGenericallyTransitiveOnFlag_iff_le_flagGenericTransitivityDeg {K : Type*} [Field K]
    (J : Set (Fin t.rank)) (n : ℕ) :
    IsGenericallyTransitiveOnFlag D K J n ↔ (n : ℕ∞) ≤ flagGenericTransitivityDeg D K J := by
  constructor
  · exact le_flagGenericTransitivityDeg D K
  · intro hle
    rcases eq_or_ne n 0 with rfl | hn0
    · exact isGenericallyTransitiveOnFlag_zero D K J
    · have hlt : ((n - 1 : ℕ) : ℕ∞) < flagGenericTransitivityDeg D K J :=
        lt_of_lt_of_le (Nat.cast_lt.mpr (Nat.sub_lt (Nat.pos_of_ne_zero hn0) Nat.one_pos)) hle
      rw [flagGenericTransitivityDeg, lt_iSup_iff] at hlt
      rcases hlt with ⟨k, hlt⟩
      rw [lt_iSup_iff] at hlt
      rcases hlt with ⟨hk, hnk⟩
      exact isGenericallyTransitiveOnFlag_mono_nat D (by
        have := Nat.cast_lt.mp hnk
        omega) hk

/-- If the Borel subgroup $B(K)$ has a dense open diagonal orbit on the double flag space
$(G(K) / P_J(K)) \times (G(K) / P_J(K))$, then $G(K)$ acts generically $3$-transitively on
$(G(K) / P_J(K))^3$. -/
theorem isGenericallyTransitiveOnFlag_three_of_hasOpenBorelDoubleFlagOrbit
    {K : Type*} [Field K] {J : Set (Fin t.rank)}
    (h : HasOpenBorelDoubleFlagOrbit D K J J) : IsGenericallyTransitiveOnFlag D K J 3 := by
  rcases h with ⟨⟨y₀, y₁⟩, hy, hdy⟩
  let π₃ : (Fin 3 → D.points K) → (Fin 3 → D.points K ⧸ D.standardParabolic K J) :=
    fun g a ↦ (g a : D.points K ⧸ D.standardParabolic K J)
  let π₂ : (Fin 2 → D.points K) →
      (D.points K ⧸ D.standardParabolic K J) × (D.points K ⧸ D.standardParabolic K J) :=
    fun g ↦ ((g 0 : D.points K ⧸ D.standardParabolic K J),
      (g 1 : D.points K ⧸ D.standardParabolic K J))
  let Φ : (Fin 3 → D.points K) → (Fin 2 → D.points K) := fun g i ↦ (g 0)⁻¹ * g i.succ
  have hΦcont : @Continuous _ _ (D.pointsTupleTopology K 3) (D.pointsTupleTopology K 2) Φ := by
    let _ : TopologicalSpace (Fin 3 → Matrix (Fin D.dim) (Fin D.dim) K) :=
      MatrixTupleZariski.topology D.dim 3 K
    let _ : TopologicalSpace (Fin 2 → Matrix (Fin D.dim) (Fin D.dim) K) :=
      MatrixTupleZariski.topology D.dim 2 K
    let _ : TopologicalSpace (Fin 3 → D.points K) := D.pointsTupleTopology K 3
    let _ : TopologicalSpace (Fin 3 → GL (Fin D.dim) K) := TopologicalSpace.induced
      (fun g : Fin 3 → GL (Fin D.dim) K ↦ fun k ↦ (g k : Matrix (Fin D.dim) (Fin D.dim) K))
      (MatrixTupleZariski.topology D.dim 3 K)
    rw [D.pointsTupleTopology_def K 2, continuous_induced_rng]
    have htoGL : Continuous (fun g : Fin 3 → D.points K ↦ fun k ↦ (g k : GL (Fin D.dim) K)) :=
      continuous_induced_rng.mpr continuous_induced_dom
    exact MatrixTupleZariski.continuous_inv_mul_pair_gl.comp htoGL
  let _ : TopologicalSpace (Fin 3 → D.points K) := D.pointsTupleTopology K 3
  let _ : TopologicalSpace (Fin 2 → D.points K) := D.pointsTupleTopology K 2
  let _ : TopologicalSpace (Fin 3 → D.points K ⧸ D.standardParabolic K J) :=
    D.flagTupleTopology K J 3
  let _ : TopologicalSpace
      ((D.points K ⧸ D.standardParabolic K J) × (D.points K ⧸ D.standardParabolic K J)) :=
    D.doubleFlagTopology K J J
  have hW : IsOpen (Φ ⁻¹' (π₂ ⁻¹' MulAction.orbit (D.borelSubgroup K) (y₀, y₁))) :=
    ((D.isOpen_doubleFlagTopology_iff K).mp hy).preimage hΦcont
  let x : Fin 3 → D.points K ⧸ D.standardParabolic K J :=
    ![((1 : D.points K) : D.points K ⧸ D.standardParabolic K J), y₀, y₁]
  rw [isGenericallyTransitiveOnFlag_iff_exists_dense_isOpen_subset_orbit]
  refine ⟨x, π₃ '' (Φ ⁻¹' (π₂ ⁻¹' MulAction.orbit (D.borelSubgroup K) (y₀, y₁))),
    D.isOpenMap_multipleFlagQuotient K (fun _ : Fin 3 ↦ J) _ hW, ?_, ?_, ?_⟩
  · rw [@dense_iff_inter_open _ (D.flagTupleTopology K J 3)]
    intro V hV ⟨z, hzV⟩
    obtain ⟨h₀, hh₀⟩ := QuotientGroup.mk_surjective (z 0)
    let ι : (D.points K ⧸ D.standardParabolic K J) × (D.points K ⧸ D.standardParabolic K J) →
        (Fin 3 → D.points K ⧸ D.standardParabolic K J) :=
      fun w ↦ ![(h₀ : D.points K ⧸ D.standardParabolic K J), h₀ • w.1, h₀ • w.2]
    have hι_cont : @Continuous _ _ (D.doubleFlagTopology K J J) (D.flagTupleTopology K J 3) ι := by
      let τ₂ := D.pointsTupleTopology K 2
      let τ₃ := D.pointsTupleTopology K 3
      let τd := D.doubleFlagTopology K J J
      let τf := D.flagTupleTopology K J 3
      change @Continuous _ _ τd τf ι
      rw [show τd = TopologicalSpace.coinduced π₂ τ₂ from rfl]
      refine continuous_coinduced_dom.mpr ?_
      let ψ : (Fin 2 → D.points K) → (Fin 3 → D.points K) := fun g ↦ ![h₀, h₀ * g 0, h₀ * g 1]
      have hψ_comp : ι ∘ π₂ = π₃ ∘ ψ := funext fun g ↦ funext fun a ↦ by
        fin_cases a <;>
          simp [ι, π₂, π₃, ψ, MulAction.Quotient.smul_mk]
      rw [hψ_comp]
      refine @Continuous.comp _ _ _ τ₂ τ₃ τf _ _ ?_ ?_
      · rw [show τf = TopologicalSpace.coinduced π₃ τ₃ from rfl]
        exact continuous_coinduced_rng
      · let A₀ : Matrix (Fin D.dim) (Fin D.dim) K :=
          ((h₀ : GL (Fin D.dim) K) : Matrix (Fin D.dim) (Fin D.dim) K)
        let matMap : (Fin 2 → Matrix (Fin D.dim) (Fin D.dim) K) →
            (Fin 3 → Matrix (Fin D.dim) (Fin D.dim) K) :=
          fun M ↦ ![A₀, A₀ * M 0, A₀ * M 1]
        let polyMap : Fin 3 → Fin D.dim → Fin D.dim →
            MvPolynomial (Fin 2 × Fin D.dim × Fin D.dim) K := fun k r c ↦
          match k with
          | ⟨0, _⟩ => MvPolynomial.C (A₀ r c)
          | ⟨1, _⟩ => ∑ s : Fin D.dim, MvPolynomial.C (A₀ r s) * MvPolynomial.X (0, s, c)
          | ⟨2, _⟩ => ∑ s : Fin D.dim, MvPolynomial.C (A₀ r s) * MvPolynomial.X (1, s, c)
        have hmat : @Continuous _ _ (MatrixTupleZariski.topology D.dim 2 K)
            (MatrixTupleZariski.topology D.dim 3 K) matMap :=
          MatrixTupleZariski.continuous_of_polynomial_coords matMap polyMap fun M k r c ↦ by
            fin_cases k <;>
              simp [matMap, polyMap, Matrix.mul_apply, map_sum, map_mul, MvPolynomial.eval_C]
        have hdom : @Continuous _ _ τ₂ (MatrixTupleZariski.topology D.dim 2 K)
            (fun g : Fin 2 → D.points K ↦ fun k ↦
              ((g k : GL (Fin D.dim) K) : Matrix (Fin D.dim) (Fin D.dim) K)) := by
          rw [show τ₂ = TopologicalSpace.induced
              (fun g : Fin 2 → D.points K ↦ fun k ↦
                ((g k : GL (Fin D.dim) K) : Matrix (Fin D.dim) (Fin D.dim) K))
              (MatrixTupleZariski.topology D.dim 2 K) from rfl]
          exact @continuous_induced_dom _ _ _ (MatrixTupleZariski.topology D.dim 2 K)
        have hfun : (fun g : Fin 2 → D.points K ↦ fun k ↦
            ((ψ g k : GL (Fin D.dim) K) : Matrix (Fin D.dim) (Fin D.dim) K)) =
            matMap ∘ (fun g : Fin 2 → D.points K ↦ fun k ↦
              ((g k : GL (Fin D.dim) K) : Matrix (Fin D.dim) (Fin D.dim) K)) := by
          ext g k r c
          fin_cases k <;> rfl
        rw [show τ₃ = TopologicalSpace.induced
            (fun g : Fin 3 → D.points K ↦ fun k ↦
              ((g k : GL (Fin D.dim) K) : Matrix (Fin D.dim) (Fin D.dim) K))
            (MatrixTupleZariski.topology D.dim 3 K) from rfl]
        refine continuous_induced_rng.mpr ?_
        change @Continuous _ _ τ₂ (MatrixTupleZariski.topology D.dim 3 K)
          (fun g : Fin 2 → D.points K ↦ fun k ↦
            ((ψ g k : GL (Fin D.dim) K) : Matrix (Fin D.dim) (Fin D.dim) K))
        rw [hfun]
        exact @Continuous.comp _ _ _ τ₂ (MatrixTupleZariski.topology D.dim 2 K)
          (MatrixTupleZariski.topology D.dim 3 K) _ _ hmat hdom
    have hz_eq : ι (h₀⁻¹ • z 1, h₀⁻¹ • z 2) = z := by
      ext a
      fin_cases a
      · exact hh₀
      · simp [ι, smul_inv_smul]
      · simp [ι, smul_inv_smul]
    have hpre_ne : (ι ⁻¹' V).Nonempty := ⟨(h₀⁻¹ • z 1, h₀⁻¹ • z 2), by simpa [hz_eq] using hzV⟩
    obtain ⟨w, hwV, b, hb⟩ :=
      hdy.inter_open_nonempty (ι ⁻¹' V) (hV.preimage hι_cont) hpre_ne
    obtain ⟨k₁, hk₁⟩ := QuotientGroup.mk_surjective w.1
    obtain ⟨k₂, hk₂⟩ := QuotientGroup.mk_surjective w.2
    let g : Fin 3 → D.points K := ![h₀, h₀ * k₁, h₀ * k₂]
    refine ⟨ι w, hwV, g, ?_, ?_⟩
    · change π₂ (Φ g) ∈ MulAction.orbit (D.borelSubgroup K) (y₀, y₁)
      have hπ₂ : π₂ (Φ g) = w := by
        refine Prod.ext ?_ ?_
        · change (((h₀⁻¹ * (h₀ * k₁) : D.points K) : D.points K ⧸ D.standardParabolic K J)) = w.1
          rw [inv_mul_cancel_left]; exact hk₁
        · change (((h₀⁻¹ * (h₀ * k₂) : D.points K) : D.points K ⧸ D.standardParabolic K J)) = w.2
          rw [inv_mul_cancel_left]; exact hk₂
      rw [hπ₂]
      exact ⟨b, hb⟩
    · ext a
      fin_cases a
      · rfl
      · change ((h₀ * k₁ : D.points K) : D.points K ⧸ D.standardParabolic K J) = h₀ • w.1
        rw [← hk₁, MulAction.Quotient.smul_mk, smul_eq_mul]
      · change ((h₀ * k₂ : D.points K) : D.points K ⧸ D.standardParabolic K J) = h₀ • w.2
        rw [← hk₂, MulAction.Quotient.smul_mk, smul_eq_mul]
  · obtain ⟨h₀, hh₀⟩ := QuotientGroup.mk_surjective y₀
    obtain ⟨h₁, hh₁⟩ := QuotientGroup.mk_surjective y₁
    refine ⟨π₃ ![1, h₀, h₁], ![1, h₀, h₁], ?_, rfl⟩
    change π₂ (Φ ![1, h₀, h₁]) ∈ MulAction.orbit (D.borelSubgroup K) (y₀, y₁)
    have hpair : π₂ (Φ ![1, h₀, h₁]) = (y₀, y₁) :=
      Prod.ext (by simpa [π₂, Φ] using hh₀) (by simpa [π₂, Φ] using hh₁)
    rw [hpair]
    exact MulAction.mem_orbit_self (y₀, y₁)
  · rintro _ ⟨g, hg, rfl⟩
    rcases MulAction.mem_orbit_iff.mp hg with ⟨b, hb⟩
    have hb0 : (b : D.points K) • y₀ =
        (((g 0)⁻¹ * g 1 : D.points K) : D.points K ⧸ D.standardParabolic K J) :=
      congrArg Prod.fst hb
    have hb1 : (b : D.points K) • y₁ =
        (((g 0)⁻¹ * g 2 : D.points K) : D.points K ⧸ D.standardParabolic K J) :=
      congrArg Prod.snd hb
    refine MulAction.mem_orbit_iff.mpr ⟨g 0 * (b : D.points K), ?_⟩
    ext a
    fin_cases a
    · change (g 0 * (b : D.points K)) •
          ((1 : D.points K) : D.points K ⧸ D.standardParabolic K J) =
          (g 0 : D.points K ⧸ D.standardParabolic K J)
      rw [MulAction.Quotient.smul_mk, smul_eq_mul, mul_one, QuotientGroup.eq]
      simpa using (D.standardParabolic K J).inv_mem
          (D.borelSubgroup_le_standardParabolic K J b.property)
    · change (g 0 * (b : D.points K)) • y₀ = (g 1 : D.points K ⧸ D.standardParabolic K J)
      rw [mul_smul, hb0, MulAction.Quotient.smul_mk, smul_eq_mul, mul_inv_cancel_left]
    · change (g 0 * (b : D.points K)) • y₁ = (g 2 : D.points K ⧸ D.standardParabolic K J)
      rw [mul_smul, hb1, MulAction.Quotient.smul_mk, smul_eq_mul, mul_inv_cancel_left]

/-- If the Borel subgroup $B(A)$ has finitely many orbits on a $G(A)$-set $X$, then $G(A)$ has
finitely many diagonal orbits on $(G(A) / P_J(A)) \times X$. -/
theorem finite_flagProdOrbit_of_finite_borelOrbit {A : Type*} [CommRing A]
    (J : Set (Fin t.rank)) {X : Type*} [MulAction (D.points A) X]
    (h : Finite (MulAction.orbitRel.Quotient (D.borelSubgroup A) X)) :
    Finite (MulAction.orbitRel.Quotient (D.points A)
      ((D.points A ⧸ D.standardParabolic A J) × X)) := by
  let f : MulAction.orbitRel.Quotient (D.borelSubgroup A) X →
      MulAction.orbitRel.Quotient (D.points A) ((D.points A ⧸ D.standardParabolic A J) × X) :=
    Quotient.lift
      (fun x ↦ Quotient.mk'' ((((1 : D.points A) : D.points A ⧸ D.standardParabolic A J), x)))
      (fun x y ⟨b, hb⟩ ↦ Quotient.sound' ⟨(b : D.points A), Prod.ext (by
        change (b : D.points A) • ((1 : D.points A) : D.points A ⧸ D.standardParabolic A J) =
          ((1 : D.points A) : D.points A ⧸ D.standardParabolic A J)
        rw [MulAction.Quotient.smul_mk, smul_eq_mul, mul_one, QuotientGroup.eq]
        simpa using D.borelSubgroup_le_standardParabolic A J b.property) hb⟩)
  refine Finite.of_surjective f fun q ↦ ?_
  induction q using Quotient.inductionOn with | h p =>
  rcases p with ⟨c, x⟩
  induction c using QuotientGroup.induction_on with | H g =>
  refine ⟨Quotient.mk'' (g⁻¹ • x), Quotient.sound' ⟨g⁻¹, Prod.ext ?_ rfl⟩⟩
  change g⁻¹ • (g : D.points A ⧸ D.standardParabolic A J) =
    ((1 : D.points A) : D.points A ⧸ D.standardParabolic A J)
  rw [MulAction.Quotient.smul_mk, smul_eq_mul, inv_mul_cancel]

/-- If the double flag space $(G(K) / P_J(K)) \times (G(K) / P_J(K))$ is spherical, then $G(K)$ has
finitely many diagonal orbits on the triple flag space $(G(K) / P_J(K))^3$. -/
theorem finite_tripleFlagOrbit_of_isSphericalDoubleFlag {K : Type*} [Field K]
    {J : Set (Fin t.rank)} (h : IsSphericalDoubleFlag D K J J) :
    Finite (MulAction.orbitRel.Quotient (D.points K)
      (Fin 3 → D.points K ⧸ D.standardParabolic K J)) := by
  have _ := finite_flagProdOrbit_of_finite_borelOrbit D J h.2
  let φ : ((D.points K ⧸ D.standardParabolic K J) ×
        ((D.points K ⧸ D.standardParabolic K J) × (D.points K ⧸ D.standardParabolic K J))) →
      (Fin 3 → D.points K ⧸ D.standardParabolic K J) := fun p ↦ ![p.1, p.2.1, p.2.2]
  have hφ : ∀ (g : D.points K) p, g • φ p = φ (g • p) := fun g ⟨a, b, c⟩ ↦ by
    ext i; fin_cases i <;> rfl
  let f : MulAction.orbitRel.Quotient (D.points K)
        ((D.points K ⧸ D.standardParabolic K J) ×
          ((D.points K ⧸ D.standardParabolic K J) × (D.points K ⧸ D.standardParabolic K J))) →
      MulAction.orbitRel.Quotient (D.points K) (Fin 3 → D.points K ⧸ D.standardParabolic K J) :=
    Quotient.lift (fun p ↦ Quotient.mk'' (φ p)) fun _ q ⟨g, hg⟩ ↦
      Quotient.sound' ⟨g, (hφ g q).trans (congrArg φ hg)⟩
  refine Finite.of_surjective f fun q ↦ ?_
  induction q using Quotient.inductionOn with | h x =>
  refine ⟨Quotient.mk'' (x 0, (x 1, x 2)), ?_⟩
  change Quotient.mk'' (φ (x 0, (x 1, x 2))) = Quotient.mk'' x
  congr 1; ext i; fin_cases i <;> rfl

end TransferTheorems

/-! ### Finite-Field Zariski Discreteness Pathology -/

section FiniteFieldPathology

variable (K : Type*) [Field K] [Finite K]

private theorem pointsTupleTopology_eq_bot_of_finite (n : ℕ) : D.pointsTupleTopology K n = ⊥ := by
  rw [ChevalleyDatum.pointsTupleTopology_def, MatrixTupleZariski.discreteTopology_of_finite]
  refine eq_bot_iff.mpr fun s _ ↦ ?_
  let coeMat : (Fin n → D.points K) → (Fin n → Matrix (Fin D.dim) (Fin D.dim) K) :=
    fun g k ↦ ((g k : GL (Fin D.dim) K) : Matrix (Fin D.dim) (Fin D.dim) K)
  have hinj : Function.Injective coeMat := fun _ _ heq ↦ funext fun k ↦
    Subtype.ext (Units.ext (congrFun heq k))
  exact ⟨coeMat '' s, trivial, hinj.preimage_image s⟩

/-- Finite-field pathology: over any finite field $K$, `multipleFlagTopology` collapses to the
discrete topology `⊥`, explaining why generic transitivity and open Borel orbits require
Zariski density (and double-flag sphericity requires `[Infinite K]`). -/
theorem multipleFlagTopology_eq_bot_of_finite {m : ℕ} (J : Fin m → Set (Fin t.rank)) :
    D.multipleFlagTopology K J = ⊥ := by
  rw [ChevalleyDatum.multipleFlagTopology_def, pointsTupleTopology_eq_bot_of_finite D K m]
  exact eq_bot_iff.mpr fun _ _ ↦ trivial

/-- Finite-field pathology: over any finite field $K$, `flagTupleTopology` collapses to `⊥`. -/
theorem flagTupleTopology_eq_bot_of_finite (J : Set (Fin t.rank)) (n : ℕ) :
    D.flagTupleTopology K J n = ⊥ :=
  multipleFlagTopology_eq_bot_of_finite D K (fun _ : Fin n ↦ J)

/-- Finite-field pathology: over any finite field $K$, `doubleFlagTopology` collapses to `⊥`. -/
theorem doubleFlagTopology_eq_bot_of_finite (I J : Set (Fin t.rank)) :
    D.doubleFlagTopology K I J = ⊥ := by
  rw [ChevalleyDatum.doubleFlagTopology_def, pointsTupleTopology_eq_bot_of_finite D K 2]
  exact eq_bot_iff.mpr fun _ _ ↦ trivial

end FiniteFieldPathology

end PaperLib.AlgebraicGeometry.SphericalFlagVariety.ChevalleyParabolic
