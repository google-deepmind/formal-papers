/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.LatticeSobolev.Basic
public import PaperLib.Analysis.LatticeSobolev.LineRearrangement

/-!
# Iterated Discrete Schwarz Rearrangement on `ℤ^N`

This module develops the multi-dimensional iterated discrete Schwarz rearrangement theory on the
integer lattice `Fin N → ℤ` by applying the one-dimensional spiral rearrangement
`LatticeSobolev.lineSchwarzRearr` successively along the `N` coordinate axes
(`LatticeSobolev.coordSchwarzRearr`
and `LatticeSobolev.discreteSchwarzRearr`):

1. **Admissibility and vanishing at infinity on `Fin N → ℤ`**
(`LatticeSobolev.IsLatticeVanishingAtInfty`,
   `LatticeSobolev.IsLatticeAdmissible`, `Memℓp.isLatticeVanishingAtInfty`), uniform upper bounds,
   and
   one-dimensional coordinate-slice inheritance.
2. **Coordinate Steiner rearrangement and iterated discrete Schwarz rearrangement**
   (`LatticeSobolev.coordSchwarzRearr`, `LatticeSobolev.discreteSchwarzRearr`), fiberwise and
   multi-dimensional
   value-preserving positive-support bijections, superlevel and positive-level equimeasurability,
   Cavalieri summation identities, and `ℓ^p` norm preservation for all `0 < p ≤ ∞`.
3. **Schwarz symmetry, coordinate spiral monotonicity, idempotence, and radial tail decay**
   (`LatticeSobolev.IsDiscreteSchwarzSymmetric`, `LatticeSobolev.isDiscreteSchwarzSymmetric_iff`,
   `LatticeSobolev.isDiscreteSchwarzSymmetric_discreteSchwarzRearr`,
   `LatticeSobolev.discreteSchwarzRearr_idem`,
   `LatticeSobolev.IsDiscreteSchwarzSymmetric.apply_le_zero`, `LatticeSobolev.latticeSupNorm`, and
   pointwise
   `ℓ^p` coordinate and sup-norm decay bounds).
4. **Closure under pointwise convergence and sharpness counterexample**
   (`LatticeSobolev.isDiscreteSchwarzSymmetric_of_tendsto`,
   `LatticeSobolev.isDiscreteSchwarzSymmetric_of_tendsto_of_memℓp`, Fatou `ℓ^p` norm lower
   semicontinuity, and `LatticeSobolev.cubeIndicator` witnessing sharpness of vanishing at infinity
   when
   `1 ≤ N`).
5. **Compact embedding `𝒮^p(ℤ^N) ↪ ℓ^q(ℤ^N)`** for `1 ≤ p < q < ∞` (and `0 < p < q < ∞` in norm
   form) via Tychonoff sequential compactness on countable products and uniform coordinate tail
   decay outside finite boxes `[-K, K]^N`.
6. **Multi-dimensional discrete Pólya–Szegő inequality**
   (`LatticeSobolev.dirichletEnergy_coordSchwarzRearr_le`,
   `LatticeSobolev.dirichletEnergy_discreteSchwarzRearr_le`, and the bundled
   `LatticeSobolev.LatticeH1`
   operator `LatticeSobolev.LatticeH1.discreteSchwarzRearr` contracting Dirichlet energy and `H¹`
   norm).

## Main declarations

* `LatticeSobolev.IsLatticeVanishingAtInfty`, `LatticeSobolev.IsLatticeAdmissible`,
  `Memℓp.isLatticeVanishingAtInfty`, `Memℓp.isLatticeAdmissible_of_nonneg`,
  `Memℓp.isLatticeAdmissible_abs`: vanishing at infinity and rearrangement admissibility.
* `LatticeSobolev.coordSchwarzRearr`, `LatticeSobolev.discreteSchwarzRearr`,
  `LatticeSobolev.exists_posSupport_equiv_coordSchwarzRearr`,
  `LatticeSobolev.exists_posSupport_equiv_discreteSchwarzRearr`: coordinate Steiner symmetrization,
  iterated Schwarz rearrangement, and value-preserving positive-support bijections.
* `LatticeSobolev.encard_lt_discreteSchwarzRearr`, `LatticeSobolev.encard_eq_discreteSchwarzRearr`,
  `LatticeSobolev.tsum_ennreal_comp_discreteSchwarzRearr`,
  `LatticeSobolev.summable_comp_discreteSchwarzRearr_iff`,
  `LatticeSobolev.tsum_comp_discreteSchwarzRearr`,
  `LatticeSobolev.memℓp_discreteSchwarzRearr_iff`, `LatticeSobolev.norm_lp_discreteSchwarzRearr_eq`:
  multi-dimensional Cavalieri identities and `ℓ^p` norm preservation.
* `LatticeSobolev.IsDiscreteSchwarzSymmetric`, `LatticeSobolev.isDiscreteSchwarzSymmetric_iff`,
  `LatticeSobolev.isDiscreteSchwarzSymmetric_discreteSchwarzRearr`,
  `LatticeSobolev.discreteSchwarzRearr_idem`,
  `LatticeSobolev.IsDiscreteSchwarzSymmetric.apply_le_zero`, `LatticeSobolev.latticeSupNorm`,
  `LatticeSobolev.IsDiscreteSchwarzSymmetric.apply_le_of_lt_natAbs`,
  `LatticeSobolev.IsDiscreteSchwarzSymmetric.apply_le_of_ne_zero`: coordinate-monotonicity
  characterization, single-pass idempotence, and uniform radial decay bounds.
* `LatticeSobolev.isDiscreteSchwarzSymmetric_of_tendsto`,
  `LatticeSobolev.isDiscreteSchwarzSymmetric_of_tendsto_of_memℓp`,
  `LatticeSobolev.memℓp_and_norm_le_liminf_of_tendsto`, `LatticeSobolev.cubeIndicator`,
  `LatticeSobolev.isDiscreteSchwarzSymmetric_cubeIndicator`, `LatticeSobolev.tendsto_cubeIndicator`,
  `LatticeSobolev.not_isDiscreteSchwarzSymmetric_const_one`: pointwise closure and sharpness
  witness.
* `LatticeSobolev.exists_subseq_tendsto_lp_of_isDiscreteSchwarzSymmetric`,
  `LatticeSobolev.exists_subseq_norm_tendsto_zero_of_isDiscreteSchwarzSymmetric`: compact embedding
  `𝒮^p(ℤ^N) ↪ ℓ^q(ℤ^N)` for `p < q < ∞`.
* `LatticeSobolev.dirichletEnergy_coordSchwarzRearr_le`,
  `LatticeSobolev.dirichletEnergy_discreteSchwarzRearr_le`,
  `LatticeSobolev.LatticeH1.discreteSchwarzRearr`,
  `LatticeSobolev.LatticeH1.norm_lp2_discreteSchwarzRearr_eq`,
  `LatticeSobolev.LatticeH1.dirichletEnergy_discreteSchwarzRearr_le`,
  `LatticeSobolev.LatticeH1.norm_discreteSchwarzRearr_le`: multi-dimensional discrete Pólya–Szegő
  inequality and bundled `H¹(ℤ^N)` contraction.

## References

* Zhentao He, Chao Ji, Yifan Tao, *Existence of normalized solutions to nonlinear Schrödinger
  equations on lattice graphs*, arXiv:2507.01591 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter Set Topology
open scoped ENNReal NNReal lp

namespace LatticeSobolev

/-! ### 1. Coordinate-Fiber Decomposition, Admissibility, and Vanishing at Infinity -/

section Admissibility

private def coordSplitEquiv {N : ℕ} (i : Fin N) :
    {y : Fin N → ℤ // y i = 0} × ℤ ≃ (Fin N → ℤ) where
  toFun p := Function.update p.1.val i p.2
  invFun x := (⟨Function.update x i 0, Function.update_self i 0 x⟩, x i)
  left_inv := by
    rintro ⟨⟨y, hy⟩, z⟩
    ext j
    · simp only [Function.update_idem]
      rcases eq_or_ne j i with rfl | hji
      · simp [hy]
      · simp [hji]
    · simp
  right_inv x := by ext j; simp only [Function.update_idem, Function.update_eq_self]

private lemma update_injective {N : ℕ} (x : Fin N → ℤ) (i : Fin N) :
    Function.Injective (fun z : ℤ ↦ Function.update x i z) :=
  fun _ _ h ↦ by simpa using congrFun h i

/-- A function `u : (Fin N → ℤ) → ℝ` vanishes at infinity if every strict positive superlevel set
`{x : Fin N → ℤ | t < |u x|}` is finite. -/
def IsLatticeVanishingAtInfty {N : ℕ} (u : (Fin N → ℤ) → ℝ) : Prop :=
  ∀ t : ℝ, 0 < t → {x : Fin N → ℤ | t < |u x|}.Finite

theorem isLatticeVanishingAtInfty_def {N : ℕ} (u : (Fin N → ℤ) → ℝ) :
    IsLatticeVanishingAtInfty u ↔ ∀ t : ℝ, 0 < t → {x : Fin N → ℤ | t < |u x|}.Finite :=
  Iff.rfl

@[simp]
theorem isLatticeVanishingAtInfty_zero {N : ℕ} :
    IsLatticeVanishingAtInfty (0 : (Fin N → ℤ) → ℝ) := fun t ht ↦ by
  have hempty : {x : Fin N → ℤ | t < |(0 : (Fin N → ℤ) → ℝ) x|} = ∅ := by ext x; simp [ht.not_gt]
  exact hempty ▸ Set.finite_empty

@[simp]
theorem isLatticeVanishingAtInfty_abs {N : ℕ} (u : (Fin N → ℤ) → ℝ) :
    IsLatticeVanishingAtInfty (fun x ↦ |u x|) ↔ IsLatticeVanishingAtInfty u := by
  simp only [isLatticeVanishingAtInfty_def, abs_abs]

@[simp, grind =]
theorem isLatticeVanishingAtInfty_neg {N : ℕ} (u : (Fin N → ℤ) → ℝ) :
    IsLatticeVanishingAtInfty (-u) ↔ IsLatticeVanishingAtInfty u := by
  simp only [isLatticeVanishingAtInfty_def, Pi.neg_apply, abs_neg]

/-- Pointwise modulus domination preserves `IsLatticeVanishingAtInfty`. -/
theorem IsLatticeVanishingAtInfty.mono {N : ℕ} {u v : (Fin N → ℤ) → ℝ}
    (hv : IsLatticeVanishingAtInfty v) (huv : ∀ x, |u x| ≤ |v x|) :
    IsLatticeVanishingAtInfty u := fun t ht ↦
  (hv t ht).subset fun x hx ↦ lt_of_lt_of_le hx (huv x)

/-- Every finitely supported function on `Fin N → ℤ` vanishes at infinity. -/
theorem IsLatticeVanishingAtInfty.of_finiteSupport {N : ℕ} {u : (Fin N → ℤ) → ℝ}
    (hfin : (Function.support u).Finite) : IsLatticeVanishingAtInfty u := fun t ht ↦
  hfin.subset fun x hx ↦ by
    rw [Function.mem_support]; intro h0; simp [h0, ht.not_gt] at hx

/-- Restricting a vanishing-at-infinity function on `Fin N → ℤ` to any coordinate line produces a
vanishing-at-infinity profile on `ℤ`. -/
theorem IsLatticeVanishingAtInfty.lineSlice {N : ℕ} {u : (Fin N → ℤ) → ℝ}
    (hu : IsLatticeVanishingAtInfty u) (i : Fin N) (x : Fin N → ℤ) :
    IsLineVanishingAtInfty (fun z : ℤ ↦ u (Function.update x i z)) := fun t ht ↦
  (hu t ht).preimage (update_injective x i).injOn

/-- A profile `u : (Fin N → ℤ) → ℝ` is admissible for discrete Schwarz rearrangement if it is
nonnegative everywhere and vanishes at infinity. -/
def IsLatticeAdmissible {N : ℕ} (u : (Fin N → ℤ) → ℝ) : Prop :=
  (∀ x : Fin N → ℤ, 0 ≤ u x) ∧ IsLatticeVanishingAtInfty u

theorem isLatticeAdmissible_def {N : ℕ} (u : (Fin N → ℤ) → ℝ) :
    IsLatticeAdmissible u ↔ (∀ x : Fin N → ℤ, 0 ≤ u x) ∧ IsLatticeVanishingAtInfty u :=
  Iff.rfl

@[simp]
theorem isLatticeAdmissible_zero {N : ℕ} :
    IsLatticeAdmissible (0 : (Fin N → ℤ) → ℝ) :=
  ⟨fun _ ↦ le_rfl, isLatticeVanishingAtInfty_zero⟩

/-- Pointwise nonnegativity of an admissible lattice profile. -/
theorem IsLatticeAdmissible.nonneg {N : ℕ} {u : (Fin N → ℤ) → ℝ}
    (hu : IsLatticeAdmissible u) (x : Fin N → ℤ) : 0 ≤ u x :=
  hu.1 x

/-- Vanishing at infinity of an admissible lattice profile. -/
theorem IsLatticeAdmissible.vanishingAtInfty {N : ℕ} {u : (Fin N → ℤ) → ℝ}
    (hu : IsLatticeAdmissible u) : IsLatticeVanishingAtInfty u :=
  hu.2

/-- Every strict positive superlevel set `{x : Fin N → ℤ | t < u x}` of an admissible profile is
finite. -/
theorem IsLatticeAdmissible.finite_superlevel {N : ℕ} {u : (Fin N → ℤ) → ℝ}
    (hu : IsLatticeAdmissible u) {t : ℝ} (ht : 0 < t) :
    {x : Fin N → ℤ | t < u x}.Finite :=
  (hu.2 t ht).subset fun x hx ↦ by simpa [abs_of_nonneg (hu.1 x)] using hx

/-- Every nonnegative finitely supported function on `Fin N → ℤ` is admissible. -/
theorem IsLatticeAdmissible.of_finiteSupport {N : ℕ} {u : (Fin N → ℤ) → ℝ}
    (hnonneg : ∀ x, 0 ≤ u x) (hfin : (Function.support u).Finite) :
    IsLatticeAdmissible u :=
  ⟨hnonneg, .of_finiteSupport hfin⟩

/-- Every admissible profile on `Fin N → ℤ` admits a nonnegative uniform upper bound. -/
theorem IsLatticeAdmissible.exists_upper_bound {N : ℕ} {u : (Fin N → ℤ) → ℝ}
    (hu : IsLatticeAdmissible u) : ∃ M ≥ 0, ∀ x : Fin N → ℤ, u x ≤ M := by
  classical
  let F := (hu.finite_superlevel zero_lt_one).toFinset
  have hsum_nonneg : 0 ≤ ∑ y ∈ F, u y := Finset.sum_nonneg fun y _ ↦ hu.nonneg y
  refine ⟨1 + ∑ y ∈ F, u y, by linarith, fun x ↦ ?_⟩
  by_cases hx : u x ≤ 1
  · linarith
  · push Not at hx
    have hmem : x ∈ F := (hu.finite_superlevel zero_lt_one).mem_toFinset.mpr hx
    linarith [Finset.single_le_sum (fun y _ ↦ hu.nonneg y) hmem]

/-- Every admissible profile on `Fin N → ℤ` has bounded-above range. -/
theorem IsLatticeAdmissible.bddAbove_range {N : ℕ} {u : (Fin N → ℤ) → ℝ}
    (hu : IsLatticeAdmissible u) : BddAbove (Set.range u) := by
  obtain ⟨M, _, hM⟩ := hu.exists_upper_bound
  exact ⟨M, by rintro _ ⟨x, rfl⟩; exact hM x⟩

/-- Every one-dimensional coordinate slice of an admissible profile on `Fin N → ℤ` is an admissible
line profile on `ℤ`. -/
theorem IsLatticeAdmissible.lineSlice {N : ℕ} {u : (Fin N → ℤ) → ℝ}
    (hu : IsLatticeAdmissible u) (i : Fin N) (x : Fin N → ℤ) :
    IsLineAdmissible (fun z : ℤ ↦ u (Function.update x i z)) :=
  ⟨fun z ↦ hu.nonneg (Function.update x i z), hu.vanishingAtInfty.lineSlice i x⟩

/-- Every sequence `u ∈ ℓ^p(ℤ^N)` with `0 < p < ∞` vanishes at infinity. -/
theorem _root_.Memℓp.isLatticeVanishingAtInfty {N : ℕ} {u : (Fin N → ℤ) → ℝ} {p : ℝ≥0∞}
    (hp0 : 0 < p) (hptop : p ≠ ⊤) (hu : Memℓp u p) :
    IsLatticeVanishingAtInfty u := by
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0.ne' hptop
  have hsum : Summable fun x : Fin N → ℤ ↦ ‖u x‖ ^ p.toReal := hu.summable hp_pos
  intro t ht
  have ht_pos : 0 < t ^ p.toReal := Real.rpow_pos_of_pos ht p.toReal
  have hev := hsum.tendsto_cofinite_zero.eventually (Iio_mem_nhds ht_pos)
  rw [Filter.eventually_cofinite] at hev
  refine hev.subset fun x hx ↦ ?_
  rw [Set.mem_ofPred_eq, ← Real.norm_eq_abs] at hx
  exact not_lt.mpr (Real.rpow_lt_rpow ht.le hx hp_pos).le

/-- Every nonnegative sequence `u ∈ ℓ^p(ℤ^N)` with `0 < p < ∞` is admissible. -/
theorem _root_.Memℓp.isLatticeAdmissible_of_nonneg {N : ℕ} {u : (Fin N → ℤ) → ℝ} {p : ℝ≥0∞}
    (hp0 : 0 < p) (hptop : p ≠ ⊤) (hu : Memℓp u p) (hnonneg : ∀ x, 0 ≤ u x) :
    IsLatticeAdmissible u :=
  ⟨hnonneg, hu.isLatticeVanishingAtInfty hp0 hptop⟩

/-- For every `u ∈ ℓ^p(ℤ^N)` with `0 < p < ∞`, its pointwise modulus `|u|` is admissible. -/
theorem _root_.Memℓp.isLatticeAdmissible_abs {N : ℕ} {u : (Fin N → ℤ) → ℝ} {p : ℝ≥0∞}
    (hp0 : 0 < p) (hptop : p ≠ ⊤) (hu : Memℓp u p) :
    IsLatticeAdmissible (fun x ↦ |u x|) :=
  ⟨fun x ↦ abs_nonneg (u x),
    (isLatticeVanishingAtInfty_abs u).mpr (hu.isLatticeVanishingAtInfty hp0 hptop)⟩

end Admissibility

/-! ### 2. Coordinate Steiner Rearrangement, Iterated Schwarz Rearrangement, and Cavalieri -/

section RearrangementAndCavalieri

private lemma lineSchwarzRearr_nonneg_all (v : ℤ → ℝ) (z : ℤ) :
    0 ≤ lineSchwarzRearr v z := by
  rw [lineSchwarzRearr_def]
  exact Real.sSup_nonneg fun t ht ↦ by rcases ht with rfl | ⟨ht0, _⟩; exacts [le_rfl, ht0.le]

/-- Coordinate Steiner symmetrization along the `i`-th coordinate axis of `Fin N → ℤ`, applying
`lineSchwarzRearr` to the one-dimensional fiber `z ↦ u (Function.update x i z)`. -/
def coordSchwarzRearr {N : ℕ} (i : Fin N) (u : (Fin N → ℤ) → ℝ) (x : Fin N → ℤ) : ℝ :=
  lineSchwarzRearr (fun z : ℤ ↦ u (Function.update x i z)) (x i)

theorem coordSchwarzRearr_def {N : ℕ} (i : Fin N) (u : (Fin N → ℤ) → ℝ) (x : Fin N → ℤ) :
    coordSchwarzRearr i u x =
      lineSchwarzRearr (fun z : ℤ ↦ u (Function.update x i z)) (x i) :=
  rfl

@[simp, grind =]
theorem coordSchwarzRearr_update {N : ℕ} (i : Fin N) (u : (Fin N → ℤ) → ℝ)
    (x : Fin N → ℤ) (z : ℤ) :
    coordSchwarzRearr i u (Function.update x i z) =
      lineSchwarzRearr (fun w : ℤ ↦ u (Function.update x i w)) z := by
  simp only [coordSchwarzRearr_def, Function.update_idem, Function.update_self]

@[simp, grind =]
theorem coordSchwarzRearr_zero {N : ℕ} (i : Fin N) :
    coordSchwarzRearr i (0 : (Fin N → ℤ) → ℝ) = 0 := by
  ext x; change lineSchwarzRearr 0 (x i) = 0; simp

/-- Pointwise nonnegativity of `coordSchwarzRearr i u` for arbitrary `u : (Fin N → ℤ) → ℝ`. -/
theorem coordSchwarzRearr_nonneg {N : ℕ} (i : Fin N) (u : (Fin N → ℤ) → ℝ) (x : Fin N → ℤ) :
    0 ≤ coordSchwarzRearr i u x :=
  lineSchwarzRearr_nonneg_all _ _

/-- Iterated discrete Schwarz rearrangement on `Fin N → ℤ`, applying `coordSchwarzRearr` along
coordinates `0, 1, ..., N - 1` in order. -/
def discreteSchwarzRearr {N : ℕ} (u : (Fin N → ℤ) → ℝ) : (Fin N → ℤ) → ℝ :=
  (List.finRange N).foldl (fun v i ↦ coordSchwarzRearr i v) u

theorem discreteSchwarzRearr_def {N : ℕ} (u : (Fin N → ℤ) → ℝ) :
    discreteSchwarzRearr u = (List.finRange N).foldl (fun v i ↦ coordSchwarzRearr i v) u :=
  rfl

@[simp, grind =]
theorem discreteSchwarzRearr_zero_dim (u : (Fin 0 → ℤ) → ℝ) :
    discreteSchwarzRearr u = u := rfl

private lemma foldl_coordSchwarzRearr_zero {N : ℕ} (l : List (Fin N)) :
    l.foldl (fun v i ↦ coordSchwarzRearr i v) (0 : (Fin N → ℤ) → ℝ) = 0 := by
  induction l with
  | nil => rfl
  | cons i tl ih => simp [List.foldl_cons, ih]

@[simp, grind =]
theorem discreteSchwarzRearr_zero {N : ℕ} :
    discreteSchwarzRearr (0 : (Fin N → ℤ) → ℝ) = 0 :=
  foldl_coordSchwarzRearr_zero (List.finRange N)

private lemma foldl_coordSchwarzRearr_nonneg {N : ℕ} (l : List (Fin N)) {u : (Fin N → ℤ) → ℝ}
    (hu : ∀ x, 0 ≤ u x) :
    ∀ x, 0 ≤ l.foldl (fun v i ↦ coordSchwarzRearr i v) u x := by
  induction l generalizing u with
  | nil => exact hu
  | cons i tl ih => exact ih (fun x ↦ coordSchwarzRearr_nonneg i u x)

/-- Pointwise nonnegativity of `discreteSchwarzRearr u` for every nonnegative profile `u`. -/
theorem discreteSchwarzRearr_nonneg {N : ℕ} {u : (Fin N → ℤ) → ℝ}
    (hu : ∀ x, 0 ≤ u x) (x : Fin N → ℤ) :
    0 ≤ discreteSchwarzRearr u x :=
  foldl_coordSchwarzRearr_nonneg (List.finRange N) hu x

/-- In positive dimension `1 ≤ N`, `discreteSchwarzRearr u` is nonnegative for every arbitrary
function `u : (Fin N → ℤ) → ℝ`. -/
theorem discreteSchwarzRearr_nonneg_of_pos {N : ℕ} (hN : 1 ≤ N)
    (u : (Fin N → ℤ) → ℝ) (x : Fin N → ℤ) :
    0 ≤ discreteSchwarzRearr u x := by
  cases N with
  | zero => omega
  | succ m =>
    rw [discreteSchwarzRearr_def, List.finRange_succ, List.foldl_cons]
    exact foldl_coordSchwarzRearr_nonneg _ (fun y ↦ coordSchwarzRearr_nonneg 0 u y) x

private lemma sigmaSubtype_ext {B : Type*} {P : B → ℤ → Prop}
    {p q : Σ b : B, {z : ℤ // P b z}} (hb : p.1 = q.1) (hz : p.2.val = q.2.val) : p = q := by
  rcases p with ⟨_, _, _⟩; rcases q with ⟨_, _, _⟩; dsimp at hb hz; subst hb hz; rfl

private def posFiberEquiv {N : ℕ} (i : Fin N) (f : (Fin N → ℤ) → ℝ) :
    {x : Fin N → ℤ // 0 < f x} ≃
      Σ b : {y : Fin N → ℤ // y i = 0}, {z : ℤ // 0 < f (Function.update b.val i z)} where
  toFun x :=
    ⟨⟨Function.update x.val i 0, Function.update_self i 0 x.val⟩,
      ⟨x.val i, by simpa only [Function.update_idem, Function.update_eq_self] using x.property⟩⟩
  invFun p := ⟨Function.update p.1.val i p.2.val, p.2.property⟩
  left_inv x := by ext j; simp only [Function.update_idem, Function.update_eq_self]
  right_inv := by
    rintro ⟨⟨y, hy⟩, ⟨z, hz⟩⟩
    refine sigmaSubtype_ext (Subtype.ext ?_) (Function.update_self i z y)
    ext j
    simp only [Function.update_idem]
    rcases eq_or_ne j i with rfl | hji
    · simp [hy]
    · simp [hji]

/-- Value-preserving bijection between the strict positive supports of an admissible profile `u`
and its `i`-th coordinate Steiner rearrangement `coordSchwarzRearr i u`. -/
theorem exists_posSupport_equiv_coordSchwarzRearr {N : ℕ} {u : (Fin N → ℤ) → ℝ}
    (hu : IsLatticeAdmissible u) (i : Fin N) :
    ∃ e : {x : Fin N → ℤ // 0 < u x} ≃ {y : Fin N → ℤ // 0 < coordSchwarzRearr i u y},
      ∀ x, coordSchwarzRearr i u (e x) = u x := by
  let Base := {y : Fin N → ℤ // y i = 0}
  have hfib : ∀ b : Base,
      ∃ eb : {z : ℤ // 0 < u (Function.update b.val i z)} ≃
          {z : ℤ // 0 < coordSchwarzRearr i u (Function.update b.val i z)},
        ∀ z, coordSchwarzRearr i u (Function.update b.val i (eb z)) =
          u (Function.update b.val i z) := fun b ↦ by
    obtain ⟨eb, heb⟩ := exists_posSupport_equiv_lineSchwarzRearr (hu.lineSlice i b.val)
    refine ⟨eb.trans
      { toFun := fun z ↦ ⟨z.val, by simpa only [coordSchwarzRearr_update] using z.property⟩
        invFun := fun z ↦ ⟨z.val, by simpa only [coordSchwarzRearr_update] using z.property⟩
        left_inv := fun ⟨_, _⟩ ↦ rfl
        right_inv := fun ⟨_, _⟩ ↦ rfl }, fun z ↦ ?_⟩
    change coordSchwarzRearr i u (Function.update b.val i (eb z).val) = _
    rw [coordSchwarzRearr_update]
    exact heb z
  choose ef hef using hfib
  let e := (posFiberEquiv i u).trans
    ((Equiv.sigmaCongrRight ef).trans (posFiberEquiv i (coordSchwarzRearr i u)).symm)
  refine ⟨e, fun x ↦ ?_⟩
  let b : Base := ⟨Function.update x.val i 0, Function.update_self i 0 x.val⟩
  let z : {w : ℤ // 0 < u (Function.update b.val i w)} :=
    ⟨x.val i, by simpa only [b, Function.update_idem, Function.update_eq_self] using x.property⟩
  have hval := hef b z
  change coordSchwarzRearr i u (Function.update b.val i (ef b z).val) = _
  simpa only [b, z, Function.update_idem, Function.update_eq_self] using hval

private lemma encard_pred_eq_of_posSupport_equiv {N : ℕ} {u w : (Fin N → ℤ) → ℝ}
    (e : {x : Fin N → ℤ // 0 < u x} ≃ {y : Fin N → ℤ // 0 < w y})
    (he : ∀ x, w (e x) = u x) (P : ℝ → Prop) (hP : ∀ r, P r → 0 < r) :
    Set.encard {y : Fin N → ℤ | P (w y)} = Set.encard {x : Fin N → ℤ | P (u x)} := by
  have he_symm : ∀ y : {y : Fin N → ℤ // 0 < w y}, u (e.symm y) = w y := fun y ↦ by
    have h := he (e.symm y); rw [e.apply_symm_apply] at h; exact h.symm
  refine Set.encard_congr
    { toFun := fun y ↦ ⟨(e.symm ⟨y.val, hP _ y.property⟩).val, by
        change P (u (e.symm ⟨y.val, hP _ y.property⟩)); rw [he_symm]; exact y.property⟩
      invFun := fun x ↦ ⟨(e ⟨x.val, hP _ x.property⟩).val, by
        change P (w (e ⟨x.val, hP _ x.property⟩)); rw [he]; exact x.property⟩
      left_inv := fun y ↦ Subtype.ext (by
        dsimp only; exact congrArg Subtype.val (e.apply_symm_apply ⟨y.val, hP _ y.property⟩))
      right_inv := fun x ↦ Subtype.ext (by
        dsimp only; exact congrArg Subtype.val (e.symm_apply_apply ⟨x.val, hP _ x.property⟩)) }

/-- Coordinate Steiner rearrangement preserves admissibility on `Fin N → ℤ`. -/
theorem IsLatticeAdmissible.coordSchwarzRearr {N : ℕ} {u : (Fin N → ℤ) → ℝ}
    (hu : IsLatticeAdmissible u) (i : Fin N) :
    IsLatticeAdmissible (LatticeSobolev.coordSchwarzRearr i u) := by
  obtain ⟨e, he⟩ := exists_posSupport_equiv_coordSchwarzRearr hu i
  refine ⟨fun x ↦ coordSchwarzRearr_nonneg i u x, fun t ht ↦ ?_⟩
  have hset : {y : Fin N → ℤ | t < |LatticeSobolev.coordSchwarzRearr i u y|} =
      {y : Fin N → ℤ | t < LatticeSobolev.coordSchwarzRearr i u y} := by
    ext y; simp [abs_of_nonneg (coordSchwarzRearr_nonneg i u y)]
  rw [hset, ← Set.encard_lt_top_iff,
    encard_pred_eq_of_posSupport_equiv e he (t < ·) fun _ h ↦ ht.trans h]
  exact (hu.finite_superlevel ht).encard_lt_top

private lemma foldl_admissible_and_posSupport_equiv {N : ℕ} (l : List (Fin N))
    {u : (Fin N → ℤ) → ℝ} (hu : IsLatticeAdmissible u) :
    IsLatticeAdmissible (l.foldl (fun v i ↦ coordSchwarzRearr i v) u) ∧
      ∃ e : {x : Fin N → ℤ // 0 < u x} ≃
          {y : Fin N → ℤ // 0 < l.foldl (fun v i ↦ coordSchwarzRearr i v) u y},
        ∀ x, l.foldl (fun v i ↦ coordSchwarzRearr i v) u (e x) = u x := by
  induction l generalizing u with
  | nil => exact ⟨hu, Equiv.refl _, fun _ ↦ rfl⟩
  | cons i tl ih =>
    obtain ⟨e1, he1⟩ := exists_posSupport_equiv_coordSchwarzRearr hu i
    obtain ⟨hw, e2, he2⟩ := ih (hu.coordSchwarzRearr i)
    exact ⟨hw, e1.trans e2, fun x ↦ (he2 (e1 x)).trans (he1 x)⟩

/-- Iterated discrete Schwarz rearrangement preserves admissibility on `Fin N → ℤ`. -/
theorem IsLatticeAdmissible.discreteSchwarzRearr {N : ℕ} {u : (Fin N → ℤ) → ℝ}
    (hu : IsLatticeAdmissible u) :
    IsLatticeAdmissible (LatticeSobolev.discreteSchwarzRearr u) :=
  (foldl_admissible_and_posSupport_equiv (List.finRange N) hu).1

/-- Value-preserving bijection between the strict positive supports of an admissible profile `u`
and its iterated discrete Schwarz rearrangement `discreteSchwarzRearr u`. -/
theorem exists_posSupport_equiv_discreteSchwarzRearr {N : ℕ} {u : (Fin N → ℤ) → ℝ}
    (hu : IsLatticeAdmissible u) :
    ∃ e : {x : Fin N → ℤ // 0 < u x} ≃ {y : Fin N → ℤ // 0 < discreteSchwarzRearr u y},
      ∀ x, discreteSchwarzRearr u (e x) = u x :=
  (foldl_admissible_and_posSupport_equiv (List.finRange N) hu).2

/-- Superlevel equimeasurability on `Fin N → ℤ`: for every `t ≥ 0`, `discreteSchwarzRearr u` and
`u` have superlevel sets of equal extended cardinality. -/
theorem encard_lt_discreteSchwarzRearr {N : ℕ} {u : (Fin N → ℤ) → ℝ}
    (hu : IsLatticeAdmissible u) {t : ℝ} (ht : 0 ≤ t) :
    Set.encard {y : Fin N → ℤ | t < discreteSchwarzRearr u y} =
      Set.encard {x : Fin N → ℤ | t < u x} := by
  obtain ⟨e, he⟩ := exists_posSupport_equiv_discreteSchwarzRearr hu
  exact encard_pred_eq_of_posSupport_equiv e he (t < ·) fun _ h ↦ ht.trans_lt h

/-- Positive-level equimeasurability on `Fin N → ℤ`: for every `t > 0`, `discreteSchwarzRearr u`
and `u` attain the exact value `t` at equally many lattice vertices. -/
theorem encard_eq_discreteSchwarzRearr {N : ℕ} {u : (Fin N → ℤ) → ℝ}
    (hu : IsLatticeAdmissible u) {t : ℝ} (ht : 0 < t) :
    Set.encard {y : Fin N → ℤ | discreteSchwarzRearr u y = t} =
      Set.encard {x : Fin N → ℤ | u x = t} := by
  obtain ⟨e, he⟩ := exists_posSupport_equiv_discreteSchwarzRearr hu
  exact encard_pred_eq_of_posSupport_equiv e he (· = t) fun _ h ↦ lt_of_lt_of_eq ht h.symm

private lemma support_comp_nonneg_subset {α : Type*} [Zero α] {N : ℕ}
    {f : (Fin N → ℤ) → ℝ} (hf : ∀ x, 0 ≤ f x) {g : ℝ → α} (hg0 : g 0 = 0) :
    Function.support (fun x : Fin N → ℤ ↦ g (f x)) ⊆ {x : Fin N → ℤ | 0 < f x} :=
  fun x hx ↦ lt_of_le_of_ne (hf x) fun h0 ↦ Function.mem_support.mp hx (h0 ▸ hg0)

private lemma tsum_comp_eq_of_posSupport_equiv {M : Type*} [AddCommMonoid M] [TopologicalSpace M]
    {N : ℕ} {u w : (Fin N → ℤ) → ℝ} (hu0 : ∀ x, 0 ≤ u x) (hw0 : ∀ y, 0 ≤ w y)
    (e : {x : Fin N → ℤ // 0 < u x} ≃ {y : Fin N → ℤ // 0 < w y})
    (he : ∀ x, w (e x) = u x) (g : ℝ → M) (hg0 : g 0 = 0) :
    ∑' y : Fin N → ℤ, g (w y) = ∑' x : Fin N → ℤ, g (u x) := by
  rw [← tsum_subtype_eq_of_support_subset (support_comp_nonneg_subset hw0 hg0),
    ← tsum_subtype_eq_of_support_subset (support_comp_nonneg_subset hu0 hg0)]
  exact (e.tsum_eq fun y : {y : Fin N → ℤ // 0 < w y} ↦ g (w y.val)).symm.trans
    (tsum_congr fun x ↦ congrArg g (he x))

/-- Extended-nonnegative Cavalieri identity on `Fin N → ℤ`: composing an admissible profile `u`
with any `g : ℝ → ℝ≥0∞` satisfying `g 0 = 0` preserves the lattice sum. -/
theorem tsum_ennreal_comp_discreteSchwarzRearr {N : ℕ} {u : (Fin N → ℤ) → ℝ}
    (hu : IsLatticeAdmissible u) (g : ℝ → ℝ≥0∞) (hg0 : g 0 = 0) :
    ∑' x : Fin N → ℤ, g (discreteSchwarzRearr u x) = ∑' x : Fin N → ℤ, g (u x) := by
  obtain ⟨e, he⟩ := exists_posSupport_equiv_discreteSchwarzRearr hu
  exact tsum_comp_eq_of_posSupport_equiv hu.nonneg (discreteSchwarzRearr_nonneg hu.nonneg) e he
    g hg0

private lemma summable_comp_iff_of_posSupport_equiv {N : ℕ} {u w : (Fin N → ℤ) → ℝ}
    (hu0 : ∀ x, 0 ≤ u x) (hw0 : ∀ y, 0 ≤ w y)
    (e : {x : Fin N → ℤ // 0 < u x} ≃ {y : Fin N → ℤ // 0 < w y})
    (he : ∀ x, w (e x) = u x) {g : ℝ → ℝ} (hg0 : g 0 = 0) :
    Summable (fun y : Fin N → ℤ ↦ g (w y)) ↔ Summable (fun x : Fin N → ℤ ↦ g (u x)) := by
  have hw_iff : Summable (fun y : Fin N → ℤ ↦ g (w y)) ↔
      Summable (fun y : {y : Fin N → ℤ // 0 < w y} ↦ g (w y.val)) :=
    (Subtype.val_injective.summable_iff fun y hy ↦ by
      by_contra hne; exact hy ⟨⟨y, support_comp_nonneg_subset hw0 hg0 hne⟩, rfl⟩).symm
  have hu_iff : Summable (fun x : Fin N → ℤ ↦ g (u x)) ↔
      Summable (fun x : {x : Fin N → ℤ // 0 < u x} ↦ g (u x.val)) :=
    (Subtype.val_injective.summable_iff fun x hx ↦ by
      by_contra hne; exact hx ⟨⟨x, support_comp_nonneg_subset hu0 hg0 hne⟩, rfl⟩).symm
  rw [hw_iff, hu_iff, ← e.summable_iff]
  exact summable_congr fun x ↦ congrArg g (he x)

/-- Summability equivalence under iterated discrete Schwarz rearrangement on `Fin N → ℤ` for any
real-valued function `g` with `g 0 = 0`. -/
theorem summable_comp_discreteSchwarzRearr_iff {N : ℕ} {u : (Fin N → ℤ) → ℝ}
    (hu : IsLatticeAdmissible u) {g : ℝ → ℝ} (hg0 : g 0 = 0) :
    Summable (fun x ↦ g (discreteSchwarzRearr u x)) ↔ Summable (fun x ↦ g (u x)) := by
  obtain ⟨e, he⟩ := exists_posSupport_equiv_discreteSchwarzRearr hu
  exact summable_comp_iff_of_posSupport_equiv hu.nonneg (discreteSchwarzRearr_nonneg hu.nonneg)
    e he hg0

/-- Real-valued Cavalieri identity on `Fin N → ℤ`: composing an admissible profile `u` with any
`g : ℝ → ℝ` satisfying `g 0 = 0` preserves the lattice sum `∑' x : Fin N → ℤ, ...`. -/
theorem tsum_comp_discreteSchwarzRearr {N : ℕ} {u : (Fin N → ℤ) → ℝ}
    (hu : IsLatticeAdmissible u) {g : ℝ → ℝ} (hg0 : g 0 = 0) :
    ∑' x : Fin N → ℤ, g (discreteSchwarzRearr u x) = ∑' x : Fin N → ℤ, g (u x) := by
  obtain ⟨e, he⟩ := exists_posSupport_equiv_discreteSchwarzRearr hu
  exact tsum_comp_eq_of_posSupport_equiv hu.nonneg (discreteSchwarzRearr_nonneg hu.nonneg) e he
    g hg0

private lemma memℓp_iff_of_posSupport_equiv {N : ℕ} {u w : (Fin N → ℤ) → ℝ}
    (hu : IsLatticeAdmissible u) (hw : IsLatticeAdmissible w)
    (e : {x : Fin N → ℤ // 0 < u x} ≃ {y : Fin N → ℤ // 0 < w y})
    (he : ∀ x, w (e x) = u x) {p : ℝ≥0∞} (hp : 0 < p) :
    Memℓp w p ↔ Memℓp u p := by
  rcases eq_or_ne p ⊤ with rfl | htop
  · rw [memℓp_infty_iff, memℓp_infty_iff]
    obtain ⟨Mw, _, hMw⟩ := hw.exists_upper_bound
    obtain ⟨Mu, _, hMu⟩ := hu.exists_upper_bound
    exact iff_of_true
      ⟨Mw, by rintro _ ⟨y, rfl⟩; simpa [abs_of_nonneg (hw.nonneg y)] using hMw y⟩
      ⟨Mu, by rintro _ ⟨x, rfl⟩; simpa [abs_of_nonneg (hu.nonneg x)] using hMu x⟩
  · have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp.ne' htop
    rw [memℓp_gen_iff hp_pos, memℓp_gen_iff hp_pos]
    exact summable_comp_iff_of_posSupport_equiv hu.nonneg hw.nonneg e he
      (g := fun t : ℝ ↦ ‖t‖ ^ p.toReal) (by simp [Real.zero_rpow hp_pos.ne'])

/-- Coordinate Steiner rearrangement preserves `ℓ^p(ℤ^N)` membership for all `0 < p ≤ ∞`. -/
theorem memℓp_coordSchwarzRearr_iff {N : ℕ} {u : (Fin N → ℤ) → ℝ}
    (hu : IsLatticeAdmissible u) (i : Fin N) {p : ℝ≥0∞} (hp : 0 < p) :
    Memℓp (coordSchwarzRearr i u) p ↔ Memℓp u p := by
  obtain ⟨e, he⟩ := exists_posSupport_equiv_coordSchwarzRearr hu i
  exact memℓp_iff_of_posSupport_equiv hu (hu.coordSchwarzRearr i) e he hp

/-- Iterated discrete Schwarz rearrangement preserves `ℓ^p(ℤ^N)` membership for all `0 < p ≤ ∞`. -/
theorem memℓp_discreteSchwarzRearr_iff {N : ℕ} {u : (Fin N → ℤ) → ℝ}
    (hu : IsLatticeAdmissible u) {p : ℝ≥0∞} (hp : 0 < p) :
    Memℓp (discreteSchwarzRearr u) p ↔ Memℓp u p := by
  obtain ⟨e, he⟩ := exists_posSupport_equiv_discreteSchwarzRearr hu
  exact memℓp_iff_of_posSupport_equiv hu hu.discreteSchwarzRearr e he hp

/-- Iterated discrete Schwarz rearrangement preserves the `ℓ^p(ℤ^N)` norm for all `0 < p ≤ ∞`. -/
theorem norm_lp_discreteSchwarzRearr_eq {N : ℕ} {u : (Fin N → ℤ) → ℝ}
    (hu : IsLatticeAdmissible u) {p : ℝ≥0∞} (hp : 0 < p) (hup : Memℓp u p) :
    ‖(⟨discreteSchwarzRearr u, (memℓp_discreteSchwarzRearr_iff hu hp).mpr hup⟩ :
        lp (fun _ : Fin N → ℤ ↦ ℝ) p)‖ =
      ‖(⟨u, hup⟩ : lp (fun _ : Fin N → ℤ ↦ ℝ) p)‖ := by
  rcases eq_or_ne p ⊤ with rfl | htop
  · rw [lp.norm_eq_ciSup, lp.norm_eq_ciSup]
    simp only [Real.norm_eq_abs, lp.coe_mk]
    rw [show (fun y ↦ |discreteSchwarzRearr u y|) = discreteSchwarzRearr u from
          funext fun y ↦ abs_of_nonneg (discreteSchwarzRearr_nonneg hu.nonneg y),
        show (fun x ↦ |u x|) = u from funext fun x ↦ abs_of_nonneg (hu.nonneg x)]
    obtain ⟨e, he⟩ := exists_posSupport_equiv_discreteSchwarzRearr hu
    have hbr := hu.discreteSchwarzRearr.bddAbove_range
    have hbu := hu.bddAbove_range
    refine le_antisymm (ciSup_le fun y ↦ ?_) (ciSup_le fun x ↦ ?_)
    · rcases (discreteSchwarzRearr_nonneg hu.nonneg y).eq_or_lt with hy0 | hy_pos
      · rw [← hy0]; exact (hu.nonneg 0).trans (le_ciSup hbu (0 : Fin N → ℤ))
      · have h0 := he (e.symm ⟨y, hy_pos⟩); rw [e.apply_symm_apply] at h0
        change discreteSchwarzRearr u y ≤ _; rw [h0]; exact le_ciSup hbu _
    · rcases (hu.nonneg x).eq_or_lt with hx0 | hx_pos
      · rw [← hx0]
        exact (discreteSchwarzRearr_nonneg hu.nonneg 0).trans (le_ciSup hbr (0 : Fin N → ℤ))
      · rw [← he ⟨x, hx_pos⟩]; exact le_ciSup hbr _
  · have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp.ne' htop
    rw [lp.norm_eq_tsum_rpow hp_pos, lp.norm_eq_tsum_rpow hp_pos]
    exact congrArg (· ^ (1 / p.toReal)) (tsum_comp_discreteSchwarzRearr hu
      (g := fun t : ℝ ↦ ‖t‖ ^ p.toReal) (by simp [Real.zero_rpow hp_pos.ne']))

end RearrangementAndCavalieri

/-! ### 3. Schwarz Symmetry, Coordinate Monotonicity, Idempotence, and Tail Decay -/

section SchwarzSymmetryAndDecay

/-- Pointwise order monotonicity of coordinate Steiner rearrangement on admissible profiles. -/
theorem coordSchwarzRearr_mono {N : ℕ} {u v : (Fin N → ℤ) → ℝ}
    (hu : IsLatticeAdmissible u) (hv : IsLatticeAdmissible v) (huv : ∀ x, u x ≤ v x)
    (i : Fin N) (x : Fin N → ℤ) :
    coordSchwarzRearr i u x ≤ coordSchwarzRearr i v x :=
  lineSchwarzRearr_mono (hu.lineSlice i x) (hv.lineSlice i x) (fun _ ↦ huv _) (x i)

private lemma foldl_coordSchwarzRearr_mono {N : ℕ} (l : List (Fin N)) {u v : (Fin N → ℤ) → ℝ}
    (hu : IsLatticeAdmissible u) (hv : IsLatticeAdmissible v) (huv : ∀ x, u x ≤ v x) :
    ∀ x, l.foldl (fun w i ↦ coordSchwarzRearr i w) u x ≤
      l.foldl (fun w i ↦ coordSchwarzRearr i w) v x := by
  induction l generalizing u v with
  | nil => exact huv
  | cons i tl ih =>
    exact ih (hu.coordSchwarzRearr i) (hv.coordSchwarzRearr i)
      (fun x ↦ coordSchwarzRearr_mono hu hv huv i x)

/-- Pointwise order monotonicity of iterated discrete Schwarz rearrangement on admissible
profiles. -/
theorem discreteSchwarzRearr_mono {N : ℕ} {u v : (Fin N → ℤ) → ℝ}
    (hu : IsLatticeAdmissible u) (hv : IsLatticeAdmissible v) (huv : ∀ x, u x ≤ v x)
    (x : Fin N → ℤ) :
    discreteSchwarzRearr u x ≤ discreteSchwarzRearr v x :=
  foldl_coordSchwarzRearr_mono (List.finRange N) hu hv huv x

/-- `coordSchwarzRearr i u` is antitone along the spiral rank in coordinate `i`. -/
theorem coordSchwarzRearr_antitone_spiral_self {N : ℕ} {u : (Fin N → ℤ) → ℝ}
    (hu : IsLatticeAdmissible u) (i : Fin N) (x : Fin N → ℤ) {z₁ z₂ : ℤ}
    (hz : spiralEquiv.symm z₁ ≤ spiralEquiv.symm z₂) :
    coordSchwarzRearr i u (Function.update x i z₂) ≤
      coordSchwarzRearr i u (Function.update x i z₁) := by
  rw [coordSchwarzRearr_update, coordSchwarzRearr_update]
  exact lineSchwarzRearr_antitone_spiral (hu.lineSlice i x) hz

/-- Coordinate Steiner symmetrization along any axis `i` preserves spiral monotonicity along every
coordinate axis `j`. -/
theorem coordSchwarzRearr_antitone_spiral_of_antitone_spiral {N : ℕ} {u : (Fin N → ℤ) → ℝ}
    (hu : IsLatticeAdmissible u) (i j : Fin N)
    (hj : ∀ (x : Fin N → ℤ) (z₁ z₂ : ℤ),
      spiralEquiv.symm z₁ ≤ spiralEquiv.symm z₂ →
        u (Function.update x j z₂) ≤ u (Function.update x j z₁))
    (x : Fin N → ℤ) {z₁ z₂ : ℤ} (hz : spiralEquiv.symm z₁ ≤ spiralEquiv.symm z₂) :
    coordSchwarzRearr i u (Function.update x j z₂) ≤
      coordSchwarzRearr i u (Function.update x j z₁) := by
  rcases eq_or_ne i j with rfl | hij
  · exact coordSchwarzRearr_antitone_spiral_self hu i x hz
  · rw [coordSchwarzRearr_def, coordSchwarzRearr_def,
      Function.update_of_ne hij, Function.update_of_ne hij]
    refine lineSchwarzRearr_mono (hu.lineSlice i (Function.update x j z₂))
      (hu.lineSlice i (Function.update x j z₁)) (fun w ↦ ?_) (x i)
    rw [Function.update_comm hij.symm, Function.update_comm hij.symm]
    exact hj (Function.update x i w) z₁ z₂ hz

private lemma coordSchwarzRearr_eq_self_of_antitone_spiral {N : ℕ} {u : (Fin N → ℤ) → ℝ}
    (hu : IsLatticeAdmissible u) (i : Fin N)
    (hi : ∀ (x : Fin N → ℤ) (z₁ z₂ : ℤ),
      spiralEquiv.symm z₁ ≤ spiralEquiv.symm z₂ →
        u (Function.update x i z₂) ≤ u (Function.update x i z₁)) :
    coordSchwarzRearr i u = u := funext fun x ↦ by
  have hsymm : IsLineSchwarzSymmetric (fun z : ℤ ↦ u (Function.update x i z)) :=
    (isLineSchwarzSymmetric_iff _).mpr ⟨hu.lineSlice i x, fun z₁ z₂ hz ↦ hi x z₁ z₂ hz⟩
  rw [coordSchwarzRearr_def, hsymm.2]; dsimp only; rw [Function.update_eq_self]

private lemma foldl_antitone_spiral_of_mem {N : ℕ} (l : List (Fin N)) {u : (Fin N → ℤ) → ℝ}
    (hu : IsLatticeAdmissible u) {j : Fin N} (hj : j ∈ l) :
    ∀ (x : Fin N → ℤ) (z₁ z₂ : ℤ), spiralEquiv.symm z₁ ≤ spiralEquiv.symm z₂ →
      l.foldl (fun v i ↦ coordSchwarzRearr i v) u (Function.update x j z₂) ≤
        l.foldl (fun v i ↦ coordSchwarzRearr i v) u (Function.update x j z₁) := by
  have hpres : ∀ (tl : List (Fin N)) {v : (Fin N → ℤ) → ℝ}, IsLatticeAdmissible v →
      (∀ x z₁ z₂, spiralEquiv.symm z₁ ≤ spiralEquiv.symm z₂ →
        v (Function.update x j z₂) ≤ v (Function.update x j z₁)) →
      ∀ x z₁ z₂, spiralEquiv.symm z₁ ≤ spiralEquiv.symm z₂ →
        tl.foldl (fun w i ↦ coordSchwarzRearr i w) v (Function.update x j z₂) ≤
          tl.foldl (fun w i ↦ coordSchwarzRearr i w) v (Function.update x j z₁) := fun tl ↦ by
    induction tl with
    | nil => exact fun _ hvj ↦ hvj
    | cons i _ ih => exact fun hv hvj ↦ ih (hv.coordSchwarzRearr i) fun x _ _ hz ↦
        coordSchwarzRearr_antitone_spiral_of_antitone_spiral hv i j hvj x hz
  induction l generalizing u with
  | nil => simp at hj
  | cons i tl ih =>
    rcases List.mem_cons.mp hj with rfl | hj_tl
    · exact hpres tl (hu.coordSchwarzRearr j) fun x _ _ hz ↦
        coordSchwarzRearr_antitone_spiral_self hu j x hz
    · exact ih (hu.coordSchwarzRearr i) hj_tl

/-- A function `u : (Fin N → ℤ) → ℝ` is discrete Schwarz-symmetric if it is admissible and fixed by
`discreteSchwarzRearr`. -/
def IsDiscreteSchwarzSymmetric {N : ℕ} (u : (Fin N → ℤ) → ℝ) : Prop :=
  IsLatticeAdmissible u ∧ discreteSchwarzRearr u = u

theorem isDiscreteSchwarzSymmetric_def {N : ℕ} (u : (Fin N → ℤ) → ℝ) :
    IsDiscreteSchwarzSymmetric u ↔ IsLatticeAdmissible u ∧ discreteSchwarzRearr u = u :=
  Iff.rfl

@[simp]
theorem isDiscreteSchwarzSymmetric_zero {N : ℕ} :
    IsDiscreteSchwarzSymmetric (0 : (Fin N → ℤ) → ℝ) :=
  ⟨isLatticeAdmissible_zero, discreteSchwarzRearr_zero⟩

/-- Underlying admissibility of a discrete Schwarz-symmetric profile. -/
theorem IsDiscreteSchwarzSymmetric.admissible {N : ℕ} {u : (Fin N → ℤ) → ℝ}
    (hu : IsDiscreteSchwarzSymmetric u) : IsLatticeAdmissible u := hu.1

/-- Pointwise nonnegativity of a discrete Schwarz-symmetric profile. -/
theorem IsDiscreteSchwarzSymmetric.nonneg {N : ℕ} {u : (Fin N → ℤ) → ℝ}
    (hu : IsDiscreteSchwarzSymmetric u) (x : Fin N → ℤ) : 0 ≤ u x := hu.1.nonneg x

/-- Vanishing at infinity of a discrete Schwarz-symmetric profile. -/
theorem IsDiscreteSchwarzSymmetric.vanishingAtInfty {N : ℕ} {u : (Fin N → ℤ) → ℝ}
    (hu : IsDiscreteSchwarzSymmetric u) : IsLatticeVanishingAtInfty u := hu.1.vanishingAtInfty

/-- Fixed-point equation `discreteSchwarzRearr u = u` for a discrete Schwarz-symmetric profile. -/
theorem IsDiscreteSchwarzSymmetric.discreteSchwarzRearr_eq {N : ℕ} {u : (Fin N → ℤ) → ℝ}
    (hu : IsDiscreteSchwarzSymmetric u) : discreteSchwarzRearr u = u := hu.2

/-- Structural characterization of `IsDiscreteSchwarzSymmetric`: a function on `Fin N → ℤ` is
discrete Schwarz-symmetric iff it is admissible and antitone along `spiralEquiv.symm` in every
coordinate. -/
theorem isDiscreteSchwarzSymmetric_iff {N : ℕ} (u : (Fin N → ℤ) → ℝ) :
    IsDiscreteSchwarzSymmetric u ↔
      IsLatticeAdmissible u ∧ ∀ (i : Fin N) (x : Fin N → ℤ) (z₁ z₂ : ℤ),
        spiralEquiv.symm z₁ ≤ spiralEquiv.symm z₂ →
          u (Function.update x i z₂) ≤ u (Function.update x i z₁) := by
  refine ⟨fun ⟨hu, heq⟩ ↦ ⟨hu, fun i x z₁ z₂ hz ↦ ?_⟩, fun ⟨hu, hanti⟩ ↦ ⟨hu, ?_⟩⟩
  · have hanti := foldl_antitone_spiral_of_mem (List.finRange N) hu (List.mem_finRange i) x z₁ z₂ hz
    rwa [← discreteSchwarzRearr_def, heq] at hanti
  · have hfold : ∀ l : List (Fin N), l.foldl (fun v i ↦ coordSchwarzRearr i v) u = u := fun l ↦ by
      induction l with
      | nil => rfl
      | cons i tl ih =>
        rw [List.foldl_cons, coordSchwarzRearr_eq_self_of_antitone_spiral hu i (hanti i), ih]
    exact hfold (List.finRange N)

/-- Coordinatewise spiral-antitonicity of a discrete Schwarz-symmetric profile. -/
theorem IsDiscreteSchwarzSymmetric.antitone_spiral {N : ℕ} {u : (Fin N → ℤ) → ℝ}
    (hu : IsDiscreteSchwarzSymmetric u) (i : Fin N) (x : Fin N → ℤ) {z₁ z₂ : ℤ}
    (hz : spiralEquiv.symm z₁ ≤ spiralEquiv.symm z₂) :
    u (Function.update x i z₂) ≤ u (Function.update x i z₁) :=
  ((isDiscreteSchwarzSymmetric_iff u).mp hu).2 i x z₁ z₂ hz

/-- Every discrete Schwarz-symmetric profile is fixed by each individual coordinate Steiner
rearrangement `coordSchwarzRearr i`. -/
theorem IsDiscreteSchwarzSymmetric.coordSchwarzRearr_eq {N : ℕ} {u : (Fin N → ℤ) → ℝ}
    (hu : IsDiscreteSchwarzSymmetric u) (i : Fin N) :
    coordSchwarzRearr i u = u :=
  coordSchwarzRearr_eq_self_of_antitone_spiral hu.admissible i
    fun x _ _ hz ↦ hu.antitone_spiral i x hz

/-- Iterated discrete Schwarz rearrangement maps every admissible profile onto a discrete
Schwarz-symmetric profile in a single pass. -/
theorem isDiscreteSchwarzSymmetric_discreteSchwarzRearr {N : ℕ} {u : (Fin N → ℤ) → ℝ}
    (hu : IsLatticeAdmissible u) :
    IsDiscreteSchwarzSymmetric (discreteSchwarzRearr u) :=
  (isDiscreteSchwarzSymmetric_iff _).mpr
    ⟨hu.discreteSchwarzRearr, fun i x z₁ z₂ hz ↦
      foldl_antitone_spiral_of_mem (List.finRange N) hu (List.mem_finRange i) x z₁ z₂ hz⟩

/-- Single-pass idempotence of `discreteSchwarzRearr` on admissible profiles. -/
@[simp, grind =]
theorem discreteSchwarzRearr_idem {N : ℕ} {u : (Fin N → ℤ) → ℝ} (hu : IsLatticeAdmissible u) :
    discreteSchwarzRearr (discreteSchwarzRearr u) = discreteSchwarzRearr u :=
  (isDiscreteSchwarzSymmetric_discreteSchwarzRearr hu).2

/-- Joint coordinate spiral-monotonicity of a discrete Schwarz-symmetric profile: if every
coordinate of `y` precedes the corresponding coordinate of `x` in spiral rank, then `u x ≤ u y`. -/
theorem IsDiscreteSchwarzSymmetric.apply_le_of_forall_spiralEquiv_symm_le {N : ℕ}
    {u : (Fin N → ℤ) → ℝ} (hu : IsDiscreteSchwarzSymmetric u) {x y : Fin N → ℤ}
    (hxy : ∀ i : Fin N, spiralEquiv.symm (y i) ≤ spiralEquiv.symm (x i)) :
    u x ≤ u y := by
  let w : ℕ → Fin N → ℤ := fun k j ↦ if (j : ℕ) < k then y j else x j
  have hw0 : w 0 = x := by ext j; simp [w]
  have hwN : w N = y := by ext j; simp [w, j.isLt]
  have hstep : ∀ k : ℕ, k ≤ N → u x ≤ u (w k) := fun k hk ↦ by
    induction k with
    | zero => rw [hw0]
    | succ k ih =>
      have hk_lt : k < N := Nat.lt_of_succ_le hk
      let i : Fin N := ⟨k, hk_lt⟩
      have hwk : w k = Function.update (w k) i (x i) := by
        ext j; rcases eq_or_ne j i with rfl | hji <;> simp [*, w, i]
      have hwk1 : w (k + 1) = Function.update (w k) i (y i) := by
        ext j
        rcases eq_or_ne j i with rfl | hji
        · simp [w, i]
        · have hne : (j : ℕ) ≠ k := fun heq ↦ hji (Fin.ext heq)
          simp only [w, Function.update_of_ne hji]
          by_cases hlt : (j : ℕ) < k
          · simp [hlt, show (j : ℕ) < k + 1 by omega]
          · simp [hlt, show ¬ (j : ℕ) < k + 1 by omega]
      exact (ih hk_lt.le).trans (by rw [hwk, hwk1]; exact hu.antitone_spiral i (w k) (hxy i))
  simpa only [hwN] using hstep N le_rfl

/-- Every discrete Schwarz-symmetric profile attains its global maximum at the origin `0`. -/
theorem IsDiscreteSchwarzSymmetric.apply_le_zero {N : ℕ} {u : (Fin N → ℤ) → ℝ}
    (hu : IsDiscreteSchwarzSymmetric u) (x : Fin N → ℤ) :
    u x ≤ u 0 :=
  hu.apply_le_of_forall_spiralEquiv_symm_le fun _ ↦ by simp

/-- On the single-site impulse `Pi.single x₀ c` with `0 ≤ c`, iterated discrete Schwarz
rearrangement translates the impulse to the origin `Pi.single 0 c`. -/
theorem discreteSchwarzRearr_single {N : ℕ} (x₀ : Fin N → ℤ) {c : ℝ} (hc : 0 ≤ c) :
    discreteSchwarzRearr (Pi.single x₀ c) = Pi.single 0 c := by
  rcases hc.eq_or_lt with rfl | hc_pos
  · simp
  have hfin : (Function.support (Pi.single x₀ c : (Fin N → ℤ) → ℝ)).Finite :=
    (Set.finite_singleton x₀).subset fun x hx ↦ by
      by_contra hne; exact Function.mem_support.mp hx (Pi.single_eq_of_ne (M := fun _ ↦ ℝ) hne c)
  have hu : IsLatticeAdmissible (Pi.single x₀ c) :=
    .of_finiteSupport (fun x ↦ by rcases eq_or_ne x x₀ with rfl | hx <;> simp [*]) hfin
  have hsymm := isDiscreteSchwarzSymmetric_discreteSchwarzRearr hu
  obtain ⟨e, he⟩ := exists_posSupport_equiv_discreteSchwarzRearr hu
  have hx0_pos : 0 < (Pi.single x₀ c : (Fin N → ℤ) → ℝ) x₀ := by simpa using hc_pos
  let y₀ := e ⟨x₀, hx0_pos⟩
  have hy0_val : discreteSchwarzRearr (Pi.single x₀ c) y₀.val = c := by simpa using he ⟨x₀, hx0_pos⟩
  have huniq_src : ∀ w : {x : Fin N → ℤ // 0 < (Pi.single x₀ c : (Fin N → ℤ) → ℝ) x},
      w = ⟨x₀, hx0_pos⟩ := fun ⟨x, hx⟩ ↦ Subtype.ext (by
    by_contra hne; simp [Pi.single_eq_of_ne (M := fun _ ↦ ℝ) hne c] at hx)
  have h0_pos : 0 < discreteSchwarzRearr (Pi.single x₀ c) 0 := by
    linarith [hsymm.apply_le_zero y₀.val]
  have hy0_eq_zero : y₀.val = 0 := by
    simpa [y₀] using (congrArg (fun z ↦ (e z).val) (huniq_src (e.symm ⟨0, h0_pos⟩))).symm
  ext y
  rcases eq_or_ne y 0 with rfl | hy
  · rw [Pi.single_eq_same, ← hy0_eq_zero, hy0_val]
  · rw [Pi.single_eq_of_ne (M := fun _ ↦ ℝ) hy]
    refine le_antisymm ?_ (hsymm.nonneg y)
    by_contra! hy_pos
    have happ := congrArg (fun z ↦ (e z).val) (huniq_src (e.symm ⟨y, hy_pos⟩))
    simp only [Equiv.apply_symm_apply] at happ
    exact hy (happ.trans hy0_eq_zero)

/-- Integer `ℓ^∞` norm `‖x‖_∞ = max_{i} |x_i|` of a lattice vertex `x : Fin N → ℤ` (equal to `0`
when `N = 0` or `x = 0`). -/
def latticeSupNorm {N : ℕ} (x : Fin N → ℤ) : ℕ :=
  Finset.univ.sup fun i : Fin N ↦ (x i).natAbs

theorem latticeSupNorm_def {N : ℕ} (x : Fin N → ℤ) :
    latticeSupNorm x = Finset.univ.sup fun i : Fin N ↦ (x i).natAbs := rfl

@[simp, grind =]
theorem latticeSupNorm_zero {N : ℕ} : latticeSupNorm (0 : Fin N → ℤ) = 0 := by
  simp [latticeSupNorm_def]

/-- Every coordinate modulus `(x i).natAbs` is bounded by `latticeSupNorm x`. -/
theorem natAbs_le_latticeSupNorm {N : ℕ} (x : Fin N → ℤ) (i : Fin N) :
    (x i).natAbs ≤ latticeSupNorm x :=
  Finset.le_sup (f := fun j : Fin N ↦ (x j).natAbs) (Finset.mem_univ i)

/-- `latticeSupNorm x` is strictly positive if and only if `x ≠ 0`. -/
@[simp, grind =]
theorem latticeSupNorm_pos_iff {N : ℕ} {x : Fin N → ℤ} :
    0 < latticeSupNorm x ↔ x ≠ 0 := by
  rw [latticeSupNorm_def, Finset.lt_sup_iff]
  refine ⟨fun ⟨i, _, hi⟩ h0 ↦ by subst h0; simp at hi, fun hx ↦ ?_⟩
  have hex : ∃ i : Fin N, x i ≠ 0 := by by_contra! hall; exact hx (funext hall)
  obtain ⟨i, hi⟩ := hex
  exact ⟨i, Finset.mem_univ i, Int.natAbs_pos.mpr hi⟩

private lemma spiral_fiber_sum_rpow_le {N : ℕ} {u : (Fin N → ℤ) → ℝ} {p : ℝ≥0∞}
    (hp0 : 0 < p) (hptop : p ≠ ⊤) (hu : IsDiscreteSchwarzSymmetric u) (hup : Memℓp u p)
    (x : Fin N → ℤ) (i : Fin N) (m : ℕ) (hm : m ≤ spiralEquiv.symm (x i) + 1) :
    (m : ℝ) * (u x) ^ p.toReal ≤ ∑' y : Fin N → ℤ, |u y| ^ p.toReal := by
  have hp_real : 0 < p.toReal := ENNReal.toReal_pos hp0.ne' hptop
  let emb : ℕ ↪ (Fin N → ℤ) :=
    ⟨fun r ↦ Function.update x i (spiralEquiv r), fun _ _ h ↦
      spiralEquiv.injective ((update_injective x i) h)⟩
  let S : Finset (Fin N → ℤ) := (Finset.range m).map emb
  have hsum : Summable fun y : Fin N → ℤ ↦ |u y| ^ p.toReal := by
    simpa only [Real.norm_eq_abs] using hup.summable hp_real
  have hterm : ∀ y ∈ S, (u x) ^ p.toReal ≤ |u y| ^ p.toReal := fun y hy ↦ by
    rcases Finset.mem_map.mp hy with ⟨r, hr_mem, rfl⟩
    have hr_le : spiralEquiv.symm (spiralEquiv r) ≤ spiralEquiv.symm (x i) := by
      rw [spiralEquiv.symm_apply_apply]; have := Finset.mem_range.mp hr_mem; omega
    have hux_le : u x ≤ u (emb r) := by
      have hupd := hu.antitone_spiral i x hr_le
      rw [Function.update_eq_self] at hupd
      exact hupd
    rw [abs_of_nonneg (hu.nonneg _)]
    exact Real.rpow_le_rpow (hu.nonneg x) hux_le hp_real.le
  calc
    (m : ℝ) * (u x) ^ p.toReal = ∑ _y ∈ S, (u x) ^ p.toReal := by simp [S]
    _ ≤ ∑ y ∈ S, |u y| ^ p.toReal := Finset.sum_le_sum hterm
    _ ≤ ∑' y : Fin N → ℤ, |u y| ^ p.toReal :=
        hsum.sum_le_tsum S fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _

private lemma le_tsum_rpow_mul_inv_of_mul_le {a M r : ℝ} (ha : 0 ≤ a) (hM : 0 < M) (hr : 0 < r)
    {T : ℝ} (hT : 0 ≤ T) (hmul : M * a ^ r ≤ T) :
    a ≤ T ^ (1 / r) * M ^ (-(1 / r)) := by
  have hdiv : a ^ r ≤ T / M := (le_div_iff₀' hM).mpr hmul
  calc
    a = (a ^ r) ^ (1 / r) := by rw [← Real.rpow_mul ha, mul_one_div_cancel hr.ne', Real.rpow_one]
    _ ≤ (T / M) ^ (1 / r) := Real.rpow_le_rpow (Real.rpow_nonneg ha _) hdiv (by positivity)
    _ = T ^ (1 / r) * M ^ (-(1 / r)) := by
          rw [div_eq_mul_inv, Real.mul_rpow hT (inv_nonneg.mpr hM.le),
            Real.inv_rpow hM.le, Real.rpow_neg hM.le]

/-- Coordinate tail power bound: for `u ∈ 𝒮^p(ℤ^N)` (`0 < p < ∞`), if `K < (x i).natAbs` for some
coordinate `i`, then `(2K + 1) u(x)^p ≤ ∑_y |u(y)|^p`. -/
theorem IsDiscreteSchwarzSymmetric.mul_rpow_le_tsum_of_lt_natAbs {N : ℕ}
    {u : (Fin N → ℤ) → ℝ} {p : ℝ≥0∞} (hp0 : 0 < p) (hptop : p ≠ ⊤)
    (hu : IsDiscreteSchwarzSymmetric u) (hup : Memℓp u p) {K : ℕ} {x : Fin N → ℤ}
    (hx : ∃ i : Fin N, K < (x i).natAbs) :
    ((2 * K + 1 : ℕ) : ℝ) * (u x) ^ p.toReal ≤ ∑' y : Fin N → ℤ, |u y| ^ p.toReal := by
  obtain ⟨i, hi⟩ := hx
  have hrk := two_mul_add_one_le_spiralEquiv_symm hi
  exact spiral_fiber_sum_rpow_le hp0 hptop hu hup x i (2 * K + 1) (by omega)

/-- Coordinate tail decay bound for `u ∈ 𝒮^p(ℤ^N)` (`0 < p < ∞`) outside `[-K, K]^N`: whenever
`∃ i, K < (x i).natAbs`,
`u x ≤ (∑' y, |u y| ^ p.toReal) ^ (1 / p.toReal) * (2K + 1) ^ (-(1 / p.toReal))`. -/
theorem IsDiscreteSchwarzSymmetric.apply_le_of_lt_natAbs {N : ℕ}
    {u : (Fin N → ℤ) → ℝ} {p : ℝ≥0∞} (hp0 : 0 < p) (hptop : p ≠ ⊤)
    (hu : IsDiscreteSchwarzSymmetric u) (hup : Memℓp u p) {K : ℕ} {x : Fin N → ℤ}
    (hx : ∃ i : Fin N, K < (x i).natAbs) :
    u x ≤ (∑' y : Fin N → ℤ, |u y| ^ p.toReal) ^ (1 / p.toReal) *
      ((2 * K + 1 : ℕ) : ℝ) ^ (-(1 / p.toReal)) :=
  le_tsum_rpow_mul_inv_of_mul_le (hu.nonneg x) (by positivity)
    (ENNReal.toReal_pos hp0.ne' hptop)
    (tsum_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
    (hu.mul_rpow_le_tsum_of_lt_natAbs hp0 hptop hup hx)

/-- Coordinate tail decay bound in `lp` norm form for `u ∈ 𝒮^p(ℤ^N)` (`0 < p < ∞`). -/
theorem IsDiscreteSchwarzSymmetric.apply_le_norm_mul_of_lt_natAbs {N : ℕ}
    {u : (Fin N → ℤ) → ℝ} {p : ℝ≥0∞} (hp0 : 0 < p) (hptop : p ≠ ⊤)
    (hu : IsDiscreteSchwarzSymmetric u) (hup : Memℓp u p) {K : ℕ} {x : Fin N → ℤ}
    (hx : ∃ i : Fin N, K < (x i).natAbs) :
    u x ≤ ‖(⟨u, hup⟩ : lp (fun _ : Fin N → ℤ ↦ ℝ) p)‖ *
      ((2 * K + 1 : ℕ) : ℝ) ^ (-(1 / p.toReal)) := by
  have hp_real : 0 < p.toReal := ENNReal.toReal_pos hp0.ne' hptop
  have hnorm : ‖(⟨u, hup⟩ : lp (fun _ : Fin N → ℤ ↦ ℝ) p)‖ =
      (∑' y : Fin N → ℤ, |u y| ^ p.toReal) ^ (1 / p.toReal) := by
    simpa only [Real.norm_eq_abs, lp.coe_mk] using
      lp.norm_eq_tsum_rpow hp_real (⟨u, hup⟩ : lp _ p)
  rw [hnorm]
  exact hu.apply_le_of_lt_natAbs hp0 hptop hup hx

/-- Radial `ℓ^∞` pointwise decay bound on `ℤ^N \ {0}`: for every `0 < p < ∞`,
`u ∈ 𝒮^p(ℤ^N)`, and `x ≠ 0`, `u(x) ≤ (2 ‖x‖_∞)^{-1/p} ‖u‖_{ℓ^p}`. -/
theorem IsDiscreteSchwarzSymmetric.apply_le_of_ne_zero {N : ℕ}
    {u : (Fin N → ℤ) → ℝ} {p : ℝ≥0∞} (hp0 : 0 < p) (hptop : p ≠ ⊤)
    (hu : IsDiscreteSchwarzSymmetric u) (hup : Memℓp u p) {x : Fin N → ℤ} (hx : x ≠ 0) :
    u x ≤ (2 * (latticeSupNorm x : ℝ)) ^ (-(1 / p.toReal)) *
      ‖(⟨u, hup⟩ : lp (fun _ : Fin N → ℤ ↦ ℝ) p)‖ := by
  have hp_real : 0 < p.toReal := ENNReal.toReal_pos hp0.ne' hptop
  have hpos : 0 < latticeSupNorm x := latticeSupNorm_pos_iff.mpr hx
  have hne_univ : (Finset.univ : Finset (Fin N)).Nonempty := by
    by_contra hempty
    simp [latticeSupNorm_def, Finset.not_nonempty_iff_eq_empty.mp hempty] at hpos
  obtain ⟨i, _, hi_eq⟩ :=
    Finset.exists_mem_eq_sup Finset.univ hne_univ (fun j : Fin N ↦ (x j).natAbs)
  rw [← latticeSupNorm_def] at hi_eq
  have hrk : 2 * latticeSupNorm x ≤ spiralEquiv.symm (x i) + 1 := by
    have h := two_mul_add_one_le_spiralEquiv_symm (K := (x i).natAbs - 1) (z := x i) (by omega)
    omega
  have hmul : (2 * (latticeSupNorm x : ℝ)) * (u x) ^ p.toReal ≤
      ∑' y : Fin N → ℤ, |u y| ^ p.toReal := by
    simpa [Nat.cast_mul] using
      spiral_fiber_sum_rpow_le hp0 hptop hu hup x i (2 * latticeSupNorm x) hrk
  have hnorm : ‖(⟨u, hup⟩ : lp (fun _ : Fin N → ℤ ↦ ℝ) p)‖ =
      (∑' y : Fin N → ℤ, |u y| ^ p.toReal) ^ (1 / p.toReal) := by
    simpa only [Real.norm_eq_abs, lp.coe_mk] using
      lp.norm_eq_tsum_rpow hp_real (⟨u, hup⟩ : lp _ p)
  rw [hnorm, mul_comm]
  exact le_tsum_rpow_mul_inv_of_mul_le (hu.nonneg x) (by positivity) hp_real
    (tsum_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _) hmul

end SchwarzSymmetryAndDecay

/-! ### 4. Closure under Pointwise Convergence and Sharpness Counterexample -/

section PointwiseClosure

/-- Closure of `IsDiscreteSchwarzSymmetric` under pointwise convergence when the pointwise limit
vanishes at infinity. -/
theorem isDiscreteSchwarzSymmetric_of_tendsto {N : ℕ}
    {u_seq : ℕ → (Fin N → ℤ) → ℝ} {u : (Fin N → ℤ) → ℝ}
    (hS : ∀ n, IsDiscreteSchwarzSymmetric (u_seq n))
    (hlim : ∀ x, Tendsto (fun n ↦ u_seq n x) atTop (𝓝 (u x)))
    (hu0 : IsLatticeVanishingAtInfty u) :
    IsDiscreteSchwarzSymmetric u := by
  refine (isDiscreteSchwarzSymmetric_iff u).mpr ⟨⟨fun x ↦ ?_, hu0⟩, fun i x z₁ z₂ hz ↦ ?_⟩
  · exact ge_of_tendsto' (hlim x) fun n ↦ (hS n).nonneg x
  · exact le_of_tendsto_of_tendsto (hlim (Function.update x i z₂))
      (hlim (Function.update x i z₁))
      (Eventually.of_forall fun n ↦ (hS n).antitone_spiral i x hz)

/-- Closure of `IsDiscreteSchwarzSymmetric` under pointwise convergence when the pointwise limit
belongs to `ℓ^p(ℤ^N)` for some `0 < p < ∞`. -/
theorem isDiscreteSchwarzSymmetric_of_tendsto_of_memℓp {N : ℕ}
    {u_seq : ℕ → (Fin N → ℤ) → ℝ} {u : (Fin N → ℤ) → ℝ} {p : ℝ≥0∞}
    (hp0 : 0 < p) (hptop : p ≠ ⊤)
    (hS : ∀ n, IsDiscreteSchwarzSymmetric (u_seq n))
    (hlim : ∀ x, Tendsto (fun n ↦ u_seq n x) atTop (𝓝 (u x)))
    (hup : Memℓp u p) :
    IsDiscreteSchwarzSymmetric u :=
  isDiscreteSchwarzSymmetric_of_tendsto hS hlim (hup.isLatticeVanishingAtInfty hp0 hptop)

/-- Fatou lower semicontinuity and Schwarz-symmetry closure on `ℓ^p(ℤ^N)` (`0 < p < ∞`): if a
sequence of Schwarz-symmetric profiles in `ℓ^p(ℤ^N)` has uniformly bounded `ℓ^p` norms and
converges pointwise to `u`, then `u ∈ 𝒮^p(ℤ^N)` and `‖u‖_{ℓ^p} ≤ liminf_{n → ∞} ‖u_n‖_{ℓ^p}`. -/
theorem memℓp_and_norm_le_liminf_of_tendsto {N : ℕ}
    {u_seq : ℕ → (Fin N → ℤ) → ℝ} {u : (Fin N → ℤ) → ℝ} {p : ℝ≥0∞}
    (hp0 : 0 < p) (hptop : p ≠ ⊤)
    (hS : ∀ n, IsDiscreteSchwarzSymmetric (u_seq n))
    (hmem : ∀ n, Memℓp (u_seq n) p)
    (hbdd : ∃ M, ∀ n, ‖(⟨u_seq n, hmem n⟩ : lp (fun _ : Fin N → ℤ ↦ ℝ) p)‖ ≤ M)
    (hlim : ∀ x, Tendsto (fun n ↦ u_seq n x) atTop (𝓝 (u x))) :
    ∃ hup : Memℓp u p, IsDiscreteSchwarzSymmetric u ∧
      ‖(⟨u, hup⟩ : lp (fun _ : Fin N → ℤ ↦ ℝ) p)‖ ≤
        Filter.liminf (fun n ↦ ‖(⟨u_seq n, hmem n⟩ : lp (fun _ : Fin N → ℤ ↦ ℝ) p)‖) atTop := by
  have hp_real : 0 < p.toReal := ENNReal.toReal_pos hp0.ne' hptop
  let Nrm : ℕ → ℝ := fun n ↦ ‖(⟨u_seq n, hmem n⟩ : lp (fun _ : Fin N → ℤ ↦ ℝ) p)‖
  have hNrm_nonneg : ∀ n, 0 ≤ Nrm n := fun _ ↦ lp.norm_nonneg' _
  obtain ⟨M, hM⟩ := hbdd
  have hbdd_le : IsBoundedUnder (· ≤ ·) atTop Nrm := isBoundedUnder_of ⟨M, hM⟩
  set L := Filter.liminf Nrm atTop
  have hL_nonneg : 0 ≤ L :=
    le_liminf_of_le hbdd_le.isCoboundedUnder_ge (Eventually.of_forall hNrm_nonneg)
  have hsum_le : ∀ (ε : ℝ), 0 < ε → ∀ s : Finset (Fin N → ℤ),
      ∑ x ∈ s, ‖u x‖ ^ p.toReal ≤ (L + ε) ^ p.toReal := fun ε hε s ↦ by
    have hlt : Filter.liminf Nrm atTop < L + ε := by
      linarith [show L = Filter.liminf Nrm atTop from rfl]
    have hfreq : ∃ᶠ n in atTop, Nrm n < L + ε :=
      frequently_lt_of_liminf_lt hbdd_le.isCoboundedUnder_ge hlt
    have hcont_sum : Tendsto (fun n ↦ ∑ x ∈ s, ‖u_seq n x‖ ^ p.toReal) atTop
        (𝓝 (∑ x ∈ s, ‖u x‖ ^ p.toReal)) :=
      tendsto_finsetSum s fun x _ ↦ ((hlim x).norm).rpow_const (Or.inr hp_real.le)
    refine le_of_tendsto_of_frequently hcont_sum (hfreq.mono fun n hn ↦ ?_)
    exact (lp.sum_rpow_le_norm_rpow hp_real (⟨u_seq n, hmem n⟩ : lp _ p) s).trans
      (Real.rpow_le_rpow (hNrm_nonneg n) hn.le hp_real.le)
  have hup : Memℓp u p := memℓp_gen' (hsum_le 1 zero_lt_one)
  refine ⟨hup, isDiscreteSchwarzSymmetric_of_tendsto_of_memℓp hp0 hptop hS hlim hup, ?_⟩
  exact le_of_forall_pos_le_add fun ε hε ↦
    lp.norm_le_of_forall_sum_le hp_real (by positivity) (hsum_le ε hε)

/-- Spiral-rank characterization of symmetric integer intervals `[-n, n]`: `spiralEquiv.symm z ≤ 2n`
holds if and only if `z.natAbs ≤ n`. -/
@[simp, grind =]
theorem spiralEquiv_symm_le_two_mul_iff {z : ℤ} {n : ℕ} :
    spiralEquiv.symm z ≤ 2 * n ↔ z.natAbs ≤ n := by
  rw [spiralEquiv_symm_apply, spiralRank_def]; split_ifs <;> omega

/-- Indicator function `1_{[-n, n]^N}` of the discrete hypercube of radius `n` in `Fin N → ℤ`. -/
def cubeIndicator (N n : ℕ) : (Fin N → ℤ) → ℝ :=
  Set.indicator {x : Fin N → ℤ | ∀ i : Fin N, (x i).natAbs ≤ n} 1

theorem cubeIndicator_def (N n : ℕ) :
    cubeIndicator N n = Set.indicator {x : Fin N → ℤ | ∀ i : Fin N, (x i).natAbs ≤ n} 1 := rfl

@[simp, grind =]
theorem cubeIndicator_apply (N n : ℕ) (x : Fin N → ℤ) :
    cubeIndicator N n x = if ∀ i : Fin N, (x i).natAbs ≤ n then 1 else 0 := by
  classical rw [cubeIndicator_def, Set.indicator_apply]; simp

private def cubeBoxFinset (N n : ℕ) : Finset (Fin N → ℤ) :=
  Fintype.piFinset fun _ : Fin N ↦ Finset.Icc (-(n : ℤ)) (n : ℤ)

private lemma mem_cubeBoxFinset_iff {N n : ℕ} {x : Fin N → ℤ} :
    x ∈ cubeBoxFinset N n ↔ ∀ i : Fin N, (x i).natAbs ≤ n := by
  rw [cubeBoxFinset, Fintype.mem_piFinset]
  exact forall_congr' fun _ ↦ by rw [Finset.mem_Icc]; omega

/-- Every discrete hypercube indicator `cubeIndicator N n` is discrete Schwarz-symmetric. -/
theorem isDiscreteSchwarzSymmetric_cubeIndicator (N n : ℕ) :
    IsDiscreteSchwarzSymmetric (cubeIndicator N n) := by
  have hfin : (Function.support (cubeIndicator N n)).Finite :=
    (cubeBoxFinset N n).finite_toSet.subset fun x hx ↦ by
      rw [Function.mem_support, cubeIndicator_apply] at hx
      rw [Finset.mem_coe, mem_cubeBoxFinset_iff]
      by_contra hnot; exact hx (ite_eq_right hnot)
  have hadm : IsLatticeAdmissible (cubeIndicator N n) :=
    .of_finiteSupport (fun x ↦ by rw [cubeIndicator_apply]; split_ifs <;> norm_num) hfin
  refine (isDiscreteSchwarzSymmetric_iff _).mpr ⟨hadm, fun i x z₁ z₂ hz ↦ ?_⟩
  rw [cubeIndicator_apply, cubeIndicator_apply]
  split_ifs with h2 h1
  · exact le_rfl
  · exfalso; apply h1; intro j
    rcases eq_or_ne j i with rfl | hji
    · have hz2 : z₂.natAbs ≤ n := by simpa using h2 j
      rw [← spiralEquiv_symm_le_two_mul_iff] at hz2
      simpa using spiralEquiv_symm_le_two_mul_iff.mp (hz.trans hz2)
    · simpa [hji] using h2 j
  · norm_num
  · exact le_rfl

/-- As `n → ∞`, the discrete hypercube indicators `cubeIndicator N n` converge pointwise to the
constant function `1` at every vertex `x ∈ ℤ^N`. -/
theorem tendsto_cubeIndicator (N : ℕ) (x : Fin N → ℤ) :
    Tendsto (fun n ↦ cubeIndicator N n x) atTop (𝓝 (1 : ℝ)) := by
  refine tendsto_atTop_of_eventually_const (i₀ := latticeSupNorm x) fun n hn ↦ ?_
  rw [cubeIndicator_apply, ite_eq_left]
  exact fun i ↦ (natAbs_le_latticeSupNorm x i).trans hn

/-- In dimension `1 ≤ N`, the constant function `1` on `Fin N → ℤ` is not discrete
Schwarz-symmetric (showing that `IsLatticeVanishingAtInfty u` cannot be dropped in
`isDiscreteSchwarzSymmetric_of_tendsto`). -/
theorem not_isDiscreteSchwarzSymmetric_const_one {N : ℕ} (hN : 1 ≤ N) :
    ¬ IsDiscreteSchwarzSymmetric (fun _ : Fin N → ℤ ↦ (1 : ℝ)) := by
  have _ : Infinite (Fin N → ℤ) :=
    Infinite.of_injective (fun k : ℤ ↦ Pi.single ⟨0, hN⟩ k) fun _ _ hab ↦ by
      simpa using congrFun hab ⟨0, hN⟩
  intro hS
  have hfin := hS.vanishingAtInfty (1 / 2) (by norm_num)
  have huniv : {x : Fin N → ℤ | (1 / 2 : ℝ) < |(1 : ℝ)|} = Set.univ := by ext; simp; norm_num
  exact Set.infinite_univ (huniv ▸ hfin)

end PointwiseClosure

/-! ### 5. Compact Embedding of `𝒮^p(ℤ^N)` into `ℓ^q(ℤ^N)` -/

section CompactEmbedding

private lemma tendsto_two_mul_add_one_atTop :
    Tendsto (fun K : ℕ ↦ ((2 * K + 1 : ℕ) : ℝ)) atTop atTop :=
  tendsto_atTop.mpr fun b ↦ eventually_atTop.mpr ⟨Nat.ceil b, fun K hK ↦ by
    have hb : b ≤ (Nat.ceil b : ℝ) := Nat.le_ceil b
    have hK' : (Nat.ceil b : ℝ) ≤ (K : ℝ) := Nat.cast_le.mpr hK
    push_cast; linarith⟩

private lemma sdiff_box_sum_rpow_le {N : ℕ} {p q : ℝ≥0∞}
    (hp : 0 < p) (hp_top : p ≠ ⊤) (hpq : p < q) (hq : q ≠ ⊤) {w v : (Fin N → ℤ) → ℝ}
    (hwS : IsDiscreteSchwarzSymmetric w) (hvS : IsDiscreteSchwarzSymmetric v)
    (hwp : Memℓp w p) (hvp : Memℓp v p) {M : ℝ} (hM_pos : 0 < M)
    (hwM : ‖(⟨w, hwp⟩ : lp (fun _ : Fin N → ℤ ↦ ℝ) p)‖ ≤ M)
    (hvM : ‖(⟨v, hvp⟩ : lp (fun _ : Fin N → ℤ ↦ ℝ) p)‖ ≤ M)
    (K : ℕ) (s : Finset (Fin N → ℤ)) :
    ∑ x ∈ s \ cubeBoxFinset N K, ‖w x - v x‖ ^ q.toReal ≤
      (2 * M ^ q.toReal) * ((2 * K + 1 : ℕ) : ℝ) ^ (-(q.toReal - p.toReal) / p.toReal) := by
  have hp_real : 0 < p.toReal := ENNReal.toReal_pos hp.ne' hp_top
  have hq_real : 0 < q.toReal := ENNReal.toReal_pos (hp.trans hpq).ne' hq
  have hsub_pos : 0 < q.toReal - p.toReal :=
    sub_pos.mpr ((ENNReal.toReal_lt_toReal hp_top hq).mpr hpq)
  let δ : ℝ := M * ((2 * K + 1 : ℕ) : ℝ) ^ (-(1 / p.toReal))
  have hpt : ∀ x ∈ s \ cubeBoxFinset N K,
      ‖w x - v x‖ ^ q.toReal ≤ δ ^ (q.toReal - p.toReal) *
        (‖w x‖ ^ p.toReal + ‖v x‖ ^ p.toReal) := fun x hx ↦ by
    have hx_notB : x ∉ cubeBoxFinset N K := (Finset.mem_sdiff.mp hx).2
    rw [mem_cubeBoxFinset_iff] at hx_notB; push Not at hx_notB
    have hw_pt := (hwS.apply_le_norm_mul_of_lt_natAbs hp hp_top hwp hx_notB).trans
      (mul_le_mul_of_nonneg_right hwM (by positivity))
    have hv_pt := (hvS.apply_le_norm_mul_of_lt_natAbs hp hp_top hvp hx_notB).trans
      (mul_le_mul_of_nonneg_right hvM (by positivity))
    have hmax : ‖w x - v x‖ ≤ max (w x) (v x) := abs_le.mpr
      ⟨by linarith [hwS.nonneg x, hvS.nonneg x, le_max_left (w x) (v x), le_max_right (w x) (v x)],
       by linarith [hwS.nonneg x, hvS.nonneg x, le_max_left (w x) (v x), le_max_right (w x) (v x)]⟩
    have hδ : ‖w x - v x‖ ≤ δ := hmax.trans (max_le hw_pt hv_pt)
    have hp_le : ‖w x - v x‖ ^ p.toReal ≤ ‖w x‖ ^ p.toReal + ‖v x‖ ^ p.toReal := by
      refine (Real.rpow_le_rpow (norm_nonneg _) hmax hp_real.le).trans ?_
      rcases max_cases (w x) (v x) with ⟨heq, _⟩ | ⟨heq, _⟩
      · simp only [heq, Real.norm_eq_abs, abs_of_nonneg (hwS.nonneg x)]
        linarith [Real.rpow_nonneg (abs_nonneg (v x)) p.toReal]
      · simp only [heq, Real.norm_eq_abs, abs_of_nonneg (hvS.nonneg x)]
        linarith [Real.rpow_nonneg (abs_nonneg (w x)) p.toReal]
    rcases (norm_nonneg (w x - v x)).eq_or_lt with h0 | hpos
    · rw [← h0, Real.zero_rpow hq_real.ne']; positivity
    · calc
        ‖w x - v x‖ ^ q.toReal
            = ‖w x - v x‖ ^ (q.toReal - p.toReal) * ‖w x - v x‖ ^ p.toReal := by
              rw [← Real.rpow_add hpos, sub_add_cancel]
        _ ≤ δ ^ (q.toReal - p.toReal) * ‖w x - v x‖ ^ p.toReal := by gcongr
        _ ≤ δ ^ (q.toReal - p.toReal) * (‖w x‖ ^ p.toReal + ‖v x‖ ^ p.toReal) := by gcongr
  have hsum_p : ∑ x ∈ s \ cubeBoxFinset N K, (‖w x‖ ^ p.toReal + ‖v x‖ ^ p.toReal) ≤
      2 * M ^ p.toReal := by
    rw [Finset.sum_add_distrib]
    have h1 := (lp.sum_rpow_le_norm_rpow hp_real (⟨w, hwp⟩ : lp _ p)
      (s \ cubeBoxFinset N K)).trans (Real.rpow_le_rpow (lp.norm_nonneg' _) hwM hp_real.le)
    have h2 := (lp.sum_rpow_le_norm_rpow hp_real (⟨v, hvp⟩ : lp _ p)
      (s \ cubeBoxFinset N K)).trans (Real.rpow_le_rpow (lp.norm_nonneg' _) hvM hp_real.le)
    simp only [lp.coe_mk] at h1 h2
    linarith
  have hδ_eq : δ ^ (q.toReal - p.toReal) * (2 * M ^ p.toReal) =
      (2 * M ^ q.toReal) * ((2 * K + 1 : ℕ) : ℝ) ^ (-(q.toReal - p.toReal) / p.toReal) := by
    have hbase : (0 : ℝ) < ((2 * K + 1 : ℕ) : ℝ) := by positivity
    dsimp [δ]
    rw [Real.mul_rpow hM_pos.le (by positivity), ← Real.rpow_mul hbase.le,
      show -(1 / p.toReal) * (q.toReal - p.toReal) = -(q.toReal - p.toReal) / p.toReal by ring]
    have hM_eq : M ^ (q.toReal - p.toReal) * (2 * M ^ p.toReal) = 2 * M ^ q.toReal := by
      rw [show M ^ (q.toReal - p.toReal) * (2 * M ^ p.toReal) =
        2 * (M ^ (q.toReal - p.toReal) * M ^ p.toReal) by ring,
        ← Real.rpow_add hM_pos, sub_add_cancel]
    linear_combination ((2 * K + 1 : ℕ) : ℝ) ^ (-(q.toReal - p.toReal) / p.toReal) * hM_eq
  calc
    ∑ x ∈ s \ cubeBoxFinset N K, ‖w x - v x‖ ^ q.toReal
        ≤ δ ^ (q.toReal - p.toReal) *
            ∑ x ∈ s \ cubeBoxFinset N K, (‖w x‖ ^ p.toReal + ‖v x‖ ^ p.toReal) :=
          (Finset.sum_le_sum hpt).trans_eq (Finset.mul_sum ..).symm
    _ ≤ δ ^ (q.toReal - p.toReal) * (2 * M ^ p.toReal) := by gcongr
    _ = (2 * M ^ q.toReal) * ((2 * K + 1 : ℕ) : ℝ) ^ (-(q.toReal - p.toReal) / p.toReal) := hδ_eq

/-- **Compact embedding `𝒮^p(ℤ^N) ↪ ℓ^q(ℤ^N)` (unbundled norm form)**: for any `N : ℕ`,
`0 < p < q < ∞`, and sequence `u : ℕ → (Fin N → ℤ) → ℝ` of discrete Schwarz-symmetric functions
with uniformly bounded `ℓ^p` norms, there exist a strictly increasing subsequence `φ : ℕ → ℕ` and
a discrete Schwarz-symmetric limit `v ∈ 𝒮^p(ℤ^N) ⊂ 𝒮^q(ℤ^N)` such that
`‖u (φ k) - v‖_{ℓ^q(ℤ^N)} → 0` as `k → ∞`. -/
theorem exists_subseq_norm_tendsto_zero_of_isDiscreteSchwarzSymmetric {N : ℕ}
    {p q : ℝ≥0∞} (hp : 0 < p) (hpq : p < q) (hq : q ≠ ⊤)
    (u : ℕ → (Fin N → ℤ) → ℝ)
    (hS : ∀ n, IsDiscreteSchwarzSymmetric (u n))
    (hmem : ∀ n, Memℓp (u n) p)
    (hbdd : ∃ M, ∀ n, ‖(⟨u n, hmem n⟩ : lp (fun _ : Fin N → ℤ ↦ ℝ) p)‖ ≤ M) :
    ∃ (v : (Fin N → ℤ) → ℝ) (hvp : Memℓp v p) (φ : ℕ → ℕ),
      StrictMono φ ∧ IsDiscreteSchwarzSymmetric v ∧
      Tendsto
        (fun k ↦ ‖(⟨u (φ k), (hmem (φ k)).of_exponent_ge hpq.le⟩ -
            ⟨v, hvp.of_exponent_ge hpq.le⟩ : lp (fun _ : Fin N → ℤ ↦ ℝ) q)‖)
        atTop (𝓝 0) := by
  have hp_top : p ≠ ⊤ := (hpq.trans_le le_top).ne
  have hp_real : 0 < p.toReal := ENNReal.toReal_pos hp.ne' hp_top
  have hq_real : 0 < q.toReal := ENNReal.toReal_pos (hp.trans hpq).ne' hq
  have hsub_pos : 0 < q.toReal - p.toReal :=
    sub_pos.mpr ((ENNReal.toReal_lt_toReal hp_top hq).mpr hpq)
  obtain ⟨M₀, hM₀⟩ := hbdd
  let M : ℝ := max M₀ 1
  have hM_pos : 0 < M := zero_lt_one.trans_le (le_max_right M₀ 1)
  have hM : ∀ n, ‖(⟨u n, hmem n⟩ : lp (fun _ : Fin N → ℤ ↦ ℝ) p)‖ ≤ M :=
    fun n ↦ (hM₀ n).trans (le_max_left M₀ 1)
  have hu_mem : ∀ n, u n ∈ Set.pi Set.univ fun _ : Fin N → ℤ ↦ Set.Icc (0 : ℝ) M := fun n x _ ↦ by
    refine ⟨(hS n).nonneg x, ?_⟩
    have hle := lp.norm_apply_le_norm hp.ne' (⟨u n, hmem n⟩ : lp _ p) x
    rw [lp.coe_mk, Real.norm_eq_abs, abs_of_nonneg ((hS n).nonneg x)] at hle
    exact hle.trans (hM n)
  obtain ⟨v, _, φ, hφ, hv_tend⟩ :=
    (isCompact_univ_pi fun _ ↦ isCompact_Icc).tendsto_subseq hu_mem
  have hlim : ∀ x, Tendsto (fun k ↦ u (φ k) x) atTop (𝓝 (v x)) := tendsto_pi_nhds.mp hv_tend
  obtain ⟨hvp, hvS, _⟩ := memℓp_and_norm_le_liminf_of_tendsto hp hp_top
    (fun k ↦ hS (φ k)) (fun k ↦ hmem (φ k)) ⟨M, fun k ↦ hM (φ k)⟩ hlim
  have hv_norm : ‖(⟨v, hvp⟩ : lp (fun _ : Fin N → ℤ ↦ ℝ) p)‖ ≤ M := by
    refine lp.norm_le_of_forall_sum_le hp_real hM_pos.le fun s ↦ ?_
    refine le_of_tendsto (tendsto_finsetSum s fun x _ ↦
      ((hlim x).norm).rpow_const (Or.inr hp_real.le)) (Eventually.of_forall fun k ↦ ?_)
    exact (lp.sum_rpow_le_norm_rpow hp_real (⟨u (φ k), hmem (φ k)⟩ : lp _ p) s).trans
      (Real.rpow_le_rpow (lp.norm_nonneg' _) (hM (φ k)) hp_real.le)
  let d : ℕ → lp (fun _ : Fin N → ℤ ↦ ℝ) q :=
    fun k ↦ ⟨u (φ k), (hmem (φ k)).of_exponent_ge hpq.le⟩ - ⟨v, hvp.of_exponent_ge hpq.le⟩
  refine ⟨v, hvp, φ, hφ, hvS, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  have hε2_pos : 0 < ε / 2 := half_pos hε
  have hε2q_pos : 0 < (ε / 2) ^ q.toReal := Real.rpow_pos_of_pos hε2_pos q.toReal
  have htend_tail : Tendsto
      (fun K : ℕ ↦ (2 * M ^ q.toReal) *
        ((2 * K + 1 : ℕ) : ℝ) ^ (-(q.toReal - p.toReal) / p.toReal)) atTop (𝓝 0) := by
    have h0 := ((tendsto_rpow_neg_atTop (div_pos hsub_pos hp_real)).comp
      tendsto_two_mul_add_one_atTop).const_mul (2 * M ^ q.toReal)
    rw [mul_zero] at h0
    exact h0.congr fun K ↦ by simp only [Function.comp_apply, neg_div]
  obtain ⟨K, hK_mem⟩ := (htend_tail.eventually (Iio_mem_nhds (half_pos hε2q_pos))).exists
  have hK_tail : (2 * M ^ q.toReal) *
      ((2 * K + 1 : ℕ) : ℝ) ^ (-(q.toReal - p.toReal) / p.toReal) < (ε / 2) ^ q.toReal / 2 :=
    hK_mem
  let B := cubeBoxFinset N K
  have htend_box : Tendsto (fun k : ℕ ↦ ∑ x ∈ B, ‖d k x‖ ^ q.toReal) atTop (𝓝 0) := by
    rw [show (0 : ℝ) = ∑ _x ∈ B, (0 : ℝ) by simp]
    refine tendsto_finsetSum B fun x _ ↦ ?_
    have hsub : Tendsto (fun k ↦ u (φ k) x - v x) atTop (𝓝 0) := by
      simpa only [sub_self] using (hlim x).sub_const (v x)
    have hnorm0 : Tendsto (fun k ↦ ‖d k x‖) atTop (𝓝 0) := by
      change Tendsto (fun k ↦ ‖u (φ k) x - v x‖) atTop (𝓝 0)
      simpa only [norm_zero] using hsub.norm
    simpa only [Real.zero_rpow hq_real.ne'] using hnorm0.rpow_const (Or.inr hq_real.le)
  obtain ⟨k₀, hk₀⟩ :=
    Metric.tendsto_atTop.mp htend_box ((ε / 2) ^ q.toReal / 2) (half_pos hε2q_pos)
  refine ⟨k₀, fun k hk ↦ ?_⟩
  have hdk_le : ‖d k‖ ≤ ε / 2 := by
    refine lp.norm_le_of_forall_sum_le hq_real hε2_pos.le fun s ↦ ?_
    classical
    rw [← Finset.sum_inter_add_sum_sdiff s B]
    have hinter_le : ∑ x ∈ s ∩ B, ‖d k x‖ ^ q.toReal ≤ (ε / 2) ^ q.toReal / 2 := by
      have hsub_sum : ∑ x ∈ s ∩ B, ‖d k x‖ ^ q.toReal ≤ ∑ x ∈ B, ‖d k x‖ ^ q.toReal :=
        Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
          fun _ _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _
      have hdist := hk₀ k hk
      rw [Real.dist_eq, sub_zero,
        abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _)] at hdist
      exact hsub_sum.trans hdist.le
    have hsdiff_le : ∑ x ∈ s \ B, ‖d k x‖ ^ q.toReal ≤ (ε / 2) ^ q.toReal / 2 :=
      (sdiff_box_sum_rpow_le hp hp_top hpq hq (hS (φ k)) hvS (hmem (φ k)) hvp hM_pos
        (hM (φ k)) hv_norm K s).trans hK_tail.le
    linarith
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (lp.norm_nonneg' (d k))]
  linarith

/-- **Compact embedding `𝒮^p(ℤ^N) ↪ ℓ^q(ℤ^N)` (bundled `lp` form)**: for `1 ≤ p < q < ∞`, every
norm-bounded sequence `u : ℕ → lp (fun _ : Fin N → ℤ ↦ ℝ) p` of discrete Schwarz-symmetric
profiles admits a strictly increasing subsequence converging in `lp (fun _ : Fin N → ℤ ↦ ℝ) q` to a
discrete Schwarz-symmetric limit `v`. -/
theorem exists_subseq_tendsto_lp_of_isDiscreteSchwarzSymmetric {N : ℕ}
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hpq : p < q) (hq : q ≠ ⊤)
    (u : ℕ → lp (fun _ : Fin N → ℤ ↦ ℝ) p)
    (hbdd : Bornology.IsBounded (Set.range u))
    (hS : ∀ n, IsDiscreteSchwarzSymmetric (u n)) :
    ∃ (v : lp (fun _ : Fin N → ℤ ↦ ℝ) q) (φ : ℕ → ℕ),
      StrictMono φ ∧ IsDiscreteSchwarzSymmetric v ∧
      Tendsto (fun k ↦ lp.inclusionLinearMap ℝ (fun _ : Fin N → ℤ ↦ ℝ) hpq.le (u (φ k)))
        atTop (𝓝 v) := by
  have hp0 : 0 < p := zero_lt_one.trans_le Fact.out
  obtain ⟨M, hM⟩ : ∃ M, ∀ n, ‖u n‖ ≤ M :=
    hbdd.exists_norm_le.imp fun _ ↦ Set.forall_mem_range.mp
  obtain ⟨v₀, hvp, φ, hφ, hvS, hnorm_tend⟩ :=
    exists_subseq_norm_tendsto_zero_of_isDiscreteSchwarzSymmetric hp0 hpq hq
      (fun n ↦ ⇑(u n)) hS (fun n ↦ (u n).memℓp) ⟨M, hM⟩
  let v : lp (fun _ : Fin N → ℤ ↦ ℝ) q := ⟨v₀, hvp.of_exponent_ge hpq.le⟩
  exact ⟨v, φ, hφ, hvS, tendsto_iff_norm_sub_tendsto_zero.mpr (hnorm_tend.congr fun _ ↦ rfl)⟩

end CompactEmbedding

/-! ### 6. Multi-Dimensional Discrete Pólya–Szegő Inequality and `LatticeH1` Contraction -/

section PolyaSzego

private lemma memℓp_lineSlice_two {N : ℕ} {u : (Fin N → ℤ) → ℝ}
    (hu : Memℓp u 2) (i : Fin N) (x : Fin N → ℤ) :
    Memℓp (fun z : ℤ ↦ u (Function.update x i z)) 2 := by
  have h2 : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
  rw [memℓp_gen_iff h2] at hu ⊢
  exact hu.comp_injective (update_injective x i)

private lemma update_add_single_self {N : ℕ} (y : Fin N → ℤ) (i : Fin N) (z : ℤ) :
    Function.update y i z + Pi.single i 1 = Function.update y i (z + 1) := by
  ext k; rcases eq_or_ne k i with rfl | hki <;> simp [*]

private lemma update_add_single_of_ne {N : ℕ} (y : Fin N → ℤ) {i j : Fin N}
    (hji : j ≠ i) (z : ℤ) :
    Function.update y i z + Pi.single j 1 = Function.update (y + Pi.single j 1) i z := by
  ext k
  rcases eq_or_ne k i with rfl | hki
  · simp [Pi.single_eq_of_ne hji.symm]
  · simp [hki]

/-- **Coordinate Steiner Pólya–Szegő inequality**: for every nonnegative `u ∈ ℓ²(ℤ^N)` and every
coordinate `i : Fin N`, `dirichletEnergy (coordSchwarzRearr i u) ≤ dirichletEnergy u`. -/
theorem dirichletEnergy_coordSchwarzRearr_le {N : ℕ} {u : (Fin N → ℤ) → ℝ}
    (hnonneg : ∀ x, 0 ≤ u x) (hu : Memℓp u 2) (i : Fin N) :
    dirichletEnergy (coordSchwarzRearr i u) ≤ dirichletEnergy u := by
  have hu_adm := hu.isLatticeAdmissible_of_nonneg (by norm_num) (by norm_num) hnonneg
  have hw := (memℓp_coordSchwarzRearr_iff hu_adm i (by norm_num)).mpr hu
  rw [dirichletEnergy_eq_sum_coord_diff hw, dirichletEnergy_eq_sum_coord_diff hu]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  let Fw : (Fin N → ℤ) → ℝ :=
    fun x ↦ (coordSchwarzRearr i u (x + Pi.single j 1) - coordSchwarzRearr i u x) ^ 2
  let Fu : (Fin N → ℤ) → ℝ := fun x ↦ (u (x + Pi.single j 1) - u x) ^ 2
  have hFw_sum : Summable (fun c ↦ Fw (coordSplitEquiv i c)) :=
    (coordSplitEquiv i).summable_iff.mpr (summable_sq_coord_diff hw j)
  have hFu_sum : Summable (fun c ↦ Fu (coordSplitEquiv i c)) :=
    (coordSplitEquiv i).summable_iff.mpr (summable_sq_coord_diff hu j)
  rw [← (coordSplitEquiv i).tsum_eq Fw, ← (coordSplitEquiv i).tsum_eq Fu,
    hFw_sum.tsum_prod, hFu_sum.tsum_prod]
  refine hFw_sum.prod.tsum_le_tsum (fun b ↦ ?_) hFu_sum.prod
  rcases eq_or_ne j i with rfl | hji
  · have hw_eq : (fun z : ℤ ↦ Fw (coordSplitEquiv j (b, z))) = fun z ↦
        (lineSchwarzRearr (fun s ↦ u (Function.update b.val j s)) (z + 1) -
          lineSchwarzRearr (fun s ↦ u (Function.update b.val j s)) z) ^ 2 :=
      funext fun z ↦ by simp [coordSplitEquiv, Fw, update_add_single_self]
    have hu_eq : (fun z : ℤ ↦ Fu (coordSplitEquiv j (b, z))) = fun z ↦
        (u (Function.update b.val j (z + 1)) - u (Function.update b.val j z)) ^ 2 :=
      funext fun z ↦ by simp [coordSplitEquiv, Fu, update_add_single_self]
    rw [hw_eq, hu_eq]
    exact tsum_sq_diff_lineSchwarzRearr_le (fun _ ↦ hnonneg _) (memℓp_lineSlice_two hu j b.val)
  · have hw_eq : (fun z : ℤ ↦ Fw (coordSplitEquiv i (b, z))) = fun z ↦
        (lineSchwarzRearr (fun s ↦ u (Function.update (b.val + Pi.single j 1) i s)) z -
          lineSchwarzRearr (fun s ↦ u (Function.update b.val i s)) z) ^ 2 :=
      funext fun z ↦ by simp [coordSplitEquiv, Fw, update_add_single_of_ne b.val hji z]
    have hu_eq : (fun z : ℤ ↦ Fu (coordSplitEquiv i (b, z))) = fun z ↦
        (u (Function.update (b.val + Pi.single j 1) i z) - u (Function.update b.val i z)) ^ 2 :=
      funext fun z ↦ by simp [coordSplitEquiv, Fu, update_add_single_of_ne b.val hji z]
    rw [hw_eq, hu_eq]
    exact tsum_sq_sub_lineSchwarzRearr_le (fun _ ↦ hnonneg _) (fun _ ↦ hnonneg _)
      (memℓp_lineSlice_two hu i (b.val + Pi.single j 1)) (memℓp_lineSlice_two hu i b.val)

private lemma foldl_dirichletEnergy_le {N : ℕ} (l : List (Fin N)) {u : (Fin N → ℤ) → ℝ}
    (hnonneg : ∀ x, 0 ≤ u x) (hu : Memℓp u 2) :
    dirichletEnergy (l.foldl (fun v i ↦ coordSchwarzRearr i v) u) ≤ dirichletEnergy u := by
  induction l generalizing u with
  | nil => exact le_rfl
  | cons i tl ih =>
    have hu_adm := hu.isLatticeAdmissible_of_nonneg (by norm_num) (by norm_num) hnonneg
    have hw_mem := (memℓp_coordSchwarzRearr_iff hu_adm i (by norm_num)).mpr hu
    exact (ih (fun x ↦ coordSchwarzRearr_nonneg i u x) hw_mem).trans
      (dirichletEnergy_coordSchwarzRearr_le hnonneg hu i)

/-- **Multi-dimensional discrete Pólya–Szegő inequality**: for every nonnegative
`u ∈ ℓ²(ℤ^N)`, iterated discrete Schwarz rearrangement never increases the discrete Dirichlet
energy: `dirichletEnergy (discreteSchwarzRearr u) ≤ dirichletEnergy u`. -/
theorem dirichletEnergy_discreteSchwarzRearr_le {N : ℕ} {u : (Fin N → ℤ) → ℝ}
    (hnonneg : ∀ x, 0 ≤ u x) (hu : Memℓp u 2) :
    dirichletEnergy (discreteSchwarzRearr u) ≤ dirichletEnergy u :=
  foldl_dirichletEnergy_le (List.finRange N) hnonneg hu

/-- Combining modulus contraction with the multi-dimensional discrete Pólya–Szegő inequality: for
every (possibly sign-changing) `u ∈ ℓ²(ℤ^N)`,
`dirichletEnergy (discreteSchwarzRearr (fun x ↦ |u x|)) ≤ dirichletEnergy u`. -/
theorem dirichletEnergy_discreteSchwarzRearr_abs_le {N : ℕ} {u : (Fin N → ℤ) → ℝ}
    (hu : Memℓp u 2) :
    dirichletEnergy (discreteSchwarzRearr (fun x ↦ |u x|)) ≤ dirichletEnergy u :=
  (dirichletEnergy_discreteSchwarzRearr_le (fun x ↦ abs_nonneg (u x)) hu.norm).trans
    (dirichletEnergy_abs_le hu)

namespace LatticeH1

/-- Bundled discrete Schwarz rearrangement on `LatticeH1 N`, rearranging the pointwise modulus
`fun x ↦ |u x|` (which coincides with `discreteSchwarzRearr ⇑u` whenever `u` is nonnegative). -/
def discreteSchwarzRearr {N : ℕ} (u : LatticeH1 N) : LatticeH1 N :=
  ⟨⟨LatticeSobolev.discreteSchwarzRearr (fun x ↦ |u x|),
    (memℓp_discreteSchwarzRearr_iff
      (u.memℓp.isLatticeAdmissible_abs (by norm_num) (by norm_num)) (by norm_num)).mpr
      u.memℓp.norm⟩⟩

theorem discreteSchwarzRearr_def {N : ℕ} (u : LatticeH1 N) :
    u.discreteSchwarzRearr =
      ⟨⟨LatticeSobolev.discreteSchwarzRearr (fun x ↦ |u x|),
        (memℓp_discreteSchwarzRearr_iff
          (u.memℓp.isLatticeAdmissible_abs (by norm_num) (by norm_num)) (by norm_num)).mpr
          u.memℓp.norm⟩⟩ :=
  rfl

@[simp, grind =]
theorem coe_discreteSchwarzRearr {N : ℕ} (u : LatticeH1 N) :
    (u.discreteSchwarzRearr : (Fin N → ℤ) → ℝ) =
      LatticeSobolev.discreteSchwarzRearr (fun x ↦ |u x|) := rfl

@[simp, grind =]
theorem discreteSchwarzRearr_apply {N : ℕ} (u : LatticeH1 N) (x : Fin N → ℤ) :
    u.discreteSchwarzRearr x = LatticeSobolev.discreteSchwarzRearr (fun y ↦ |u y|) x := rfl

/-- For a nonnegative `u : LatticeH1 N`, `u.discreteSchwarzRearr` coincides pointwise with
`LatticeSobolev.discreteSchwarzRearr ⇑u`. -/
theorem coe_discreteSchwarzRearr_of_nonneg {N : ℕ} {u : LatticeH1 N}
    (hu : ∀ x, 0 ≤ u x) :
    (u.discreteSchwarzRearr : (Fin N → ℤ) → ℝ) = LatticeSobolev.discreteSchwarzRearr ⇑u := by
  have habs : (fun x ↦ |u x|) = ⇑u := funext fun x ↦ abs_of_nonneg (hu x)
  rw [coe_discreteSchwarzRearr, habs]

/-- For every `u : LatticeH1 N`, `u.discreteSchwarzRearr` is discrete Schwarz-symmetric. -/
theorem isDiscreteSchwarzSymmetric_discreteSchwarzRearr {N : ℕ} (u : LatticeH1 N) :
    IsDiscreteSchwarzSymmetric u.discreteSchwarzRearr :=
  LatticeSobolev.isDiscreteSchwarzSymmetric_discreteSchwarzRearr
    (u.memℓp.isLatticeAdmissible_abs (by norm_num) (by norm_num))

/-- `LatticeH1.discreteSchwarzRearr` preserves the underlying `ℓ²(ℤ^N)` norm `‖u.toLp‖`. -/
@[simp, grind =]
theorem norm_toLp_discreteSchwarzRearr {N : ℕ} (u : LatticeH1 N) :
    ‖u.discreteSchwarzRearr.toLp‖ = ‖u.toLp‖ := by
  have hadm := u.memℓp.isLatticeAdmissible_abs (by norm_num) (by norm_num)
  have h1 := norm_lp_discreteSchwarzRearr_eq hadm (by norm_num : (0 : ℝ≥0∞) < 2) u.memℓp.norm
  have h2 : ‖(⟨fun x ↦ |u x|, u.memℓp.norm⟩ : lp (fun _ : Fin N → ℤ ↦ ℝ) 2)‖ = ‖u.toLp‖ := by
    have h2pos : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
    rw [lp.norm_eq_tsum_rpow h2pos, lp.norm_eq_tsum_rpow h2pos]
    exact congrArg (· ^ (1 / (2 : ℝ≥0∞).toReal)) (tsum_congr fun x ↦ by simp)
  exact h1.trans h2

/-- `LatticeH1.discreteSchwarzRearr` preserves the `ℓ²(ℤ^N)` norm under `latticeH1EquivLp2 N`. -/
theorem norm_lp2_discreteSchwarzRearr_eq {N : ℕ} (u : LatticeH1 N) :
    ‖latticeH1EquivLp2 N u.discreteSchwarzRearr‖ = ‖latticeH1EquivLp2 N u‖ :=
  norm_toLp_discreteSchwarzRearr u

/-- `LatticeH1.discreteSchwarzRearr` never increases the discrete Dirichlet energy. -/
theorem dirichletEnergy_discreteSchwarzRearr_le {N : ℕ} (u : LatticeH1 N) :
    dirichletEnergy u.discreteSchwarzRearr ≤ dirichletEnergy u :=
  dirichletEnergy_discreteSchwarzRearr_abs_le u.memℓp

/-- `LatticeH1.discreteSchwarzRearr` never increases the `H¹(ℤ^N)` Hilbert norm `‖u‖`. -/
theorem norm_discreteSchwarzRearr_le {N : ℕ} (u : LatticeH1 N) :
    ‖u.discreteSchwarzRearr‖ ≤ ‖u‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [norm_sq_eq, norm_sq_eq, tsum_sq_eq_norm_toLp_sq, tsum_sq_eq_norm_toLp_sq,
    norm_toLp_discreteSchwarzRearr]
  linarith [dirichletEnergy_discreteSchwarzRearr_le u]

end LatticeH1

end PolyaSzego

end LatticeSobolev
