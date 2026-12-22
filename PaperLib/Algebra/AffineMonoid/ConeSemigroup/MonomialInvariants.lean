module

public import PaperLib.Algebra.AffineMonoid.ConeSemigroup.Basic
public import Mathlib.Data.Finsupp.MonomialOrder
public import Mathlib.Data.Finsupp.MonomialOrder.DegLex

import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# Monomial Invariants, Ordinary Cone Semigroups, and Irreducibility

This module develops monomial-order invariants of `C`-semigroups `S ⊆ C ⊆ Fin p →₀ ℕ`,
including finite initial segments, primary weights, Frobenius elements, Frobenius rank `N(f)`,
small elements `N(S)` and `n(S)`, multiplicity `m(S)`, conductor `c(S)`, ray multiplicity
`mult_τ(S)`, ordinary `C`-semigroups `S_c` and `Δ(f)`, the irreducible extremal construction
`Δ(C, f)`, the irreducibility genus characterization, and explicit `degLex` specializations in
arbitrary dimension and dimension `2`.

## Main declarations

- `ConeSemigroup.HasFiniteInitialSegments`, `ConeSemigroup.primaryWeight`,
  `ConeSemigroup.IsPrimaryWeight`, `ConeSemigroup.coneLe_imp_toSyn_le`,
  `ConeSemigroup.zero_toSyn_lt`: initial segments, primary weights, and order compatibility.
- `ConeSemigroup.HasFrobenius`, `ConeSemigroup.frobenius`, `ConeSemigroup.frobeniusRank`,
  `ConeSemigroup.smallElements`, `ConeSemigroup.smallCount`, `ConeSemigroup.smallCount_add_genus`,
  `ConeSemigroup.multiplicity`, `ConeSemigroup.conductor`, `ConeSemigroup.rayMultiplicity`:
  monomial-order invariants of `C`-semigroups and the small-element counting identity.
- `ConeSemigroup.ordinarySemigroup`, `ConeSemigroup.IsOrdinaryConeSemigroup`,
  `ConeSemigroup.deltaOrdinary`, `ConeSemigroup.irreducibleDelta`,
  `ConeSemigroup.isIrreducibleConeSemigroup_iff_genus_eq_ceil_half_coneBox`: ordinary and
  irreducible `C`-semigroups and the irreducibility genus criterion.
- `ConeSemigroup.hasFiniteInitialSegments_degLex`, `ConeSemigroup.isPrimaryWeight_degLex`,
  `ConeSemigroup.degLex_vec2_lt_iff`, `ConeSemigroup.degLex_vec2_le_iff`,
  `ConeSemigroup.ncard_lt_top_degLex_vec2`, `ConeSemigroup.frobeniusRank_top_degLex_vec2`,
  `ConeSemigroup.rayMultiplicity_ordinary_top_degLex_zero`,
  `ConeSemigroup.rayMultiplicity_ordinary_top_degLex_one`: `degLex` specializations.

## References

* J. C. Rosales, R. Tapia-Ramos, A. Vigneron-Tenorio, *A computational approach to the study of
  finite-complement submonoids of an affine cone*, arXiv:2409.06376 (2024) (source licensed
  under CC BY 4.0).
-/

public section

namespace ConeSemigroup

/-! ### Monomial order helpers, finite initial segments, and primary weights -/

section MonomialOrdersAndWeights

variable {p : ℕ}

/-- A submonoid `C ⊆ Fin p →₀ ℕ` has *finite initial segments* for `m` if every initial segment
`{x ∈ C | m.toSyn x ≤ m.toSyn f}` is finite. -/
def HasFiniteInitialSegments (C : AddSubmonoid (Fin p →₀ ℕ))
    (m : MonomialOrder (Fin p)) : Prop :=
  ∀ f ∈ C, {x : Fin p →₀ ℕ | x ∈ C ∧ m.toSyn x ≤ m.toSyn f}.Finite

/-- Explicit unfolding of `HasFiniteInitialSegments`. -/
theorem hasFiniteInitialSegments_def (C : AddSubmonoid (Fin p →₀ ℕ))
    (m : MonomialOrder (Fin p)) : HasFiniteInitialSegments C m ↔
      ∀ f ∈ C, {x : Fin p →₀ ℕ | x ∈ C ∧ m.toSyn x ≤ m.toSyn f}.Finite := by rfl

/-- Every initial segment `{x ∈ C | m.toSyn x ≤ m.toSyn f}` of `C` is finite under
`HasFiniteInitialSegments C m`. -/
theorem HasFiniteInitialSegments.finite_initialSegment {C : AddSubmonoid (Fin p →₀ ℕ)}
    {m : MonomialOrder (Fin p)} (h : HasFiniteInitialSegments C m) {f : Fin p →₀ ℕ}
    (hf : f ∈ C) : {x : Fin p →₀ ℕ | x ∈ C ∧ m.toSyn x ≤ m.toSyn f}.Finite := h f hf

/-- Every nonzero initial segment `{x ∈ C | x ≠ 0 ∧ m.toSyn x ≤ m.toSyn f}` of `C` is finite
under `HasFiniteInitialSegments C m`. -/
theorem HasFiniteInitialSegments.finite_nonzero_initialSegment {C : AddSubmonoid (Fin p →₀ ℕ)}
    {m : MonomialOrder (Fin p)} (h : HasFiniteInitialSegments C m) {f : Fin p →₀ ℕ}
    (hf : f ∈ C) : {x : Fin p →₀ ℕ | x ∈ C ∧ x ≠ 0 ∧ m.toSyn x ≤ m.toSyn f}.Finite :=
  (h f hf).subset fun _ hx ↦ ⟨hx.1, hx.2.2⟩

/-- The real linear weight `∑ i, w i * (x i : ℝ)` associated to `w : Fin p → ℝ`. -/
def primaryWeight (w : Fin p → ℝ) (x : Fin p →₀ ℕ) : ℝ := ∑ i : Fin p, w i * (x i : ℝ)

/-- Explicit coordinate sum formula for `primaryWeight`. -/
theorem primaryWeight_def (w : Fin p → ℝ) (x : Fin p →₀ ℕ) :
    primaryWeight w x = ∑ i : Fin p, w i * (x i : ℝ) := by rfl

/-- The primary weight of `0` is `0`. -/
@[simp]
theorem primaryWeight_zero (w : Fin p → ℝ) : primaryWeight w 0 = 0 := by simp [primaryWeight_def]

/-- `primaryWeight w` is additive on `Fin p →₀ ℕ`. -/
@[simp]
theorem primaryWeight_add (w : Fin p → ℝ) (x y : Fin p →₀ ℕ) :
    primaryWeight w (x + y) = primaryWeight w x + primaryWeight w y := by
  simp [primaryWeight_def, mul_add, Finset.sum_add_distrib]

/-- `primaryWeight w` respects natural scalar multiplication. -/
@[simp]
theorem primaryWeight_nsmul (w : Fin p → ℝ) (n : ℕ) (x : Fin p →₀ ℕ) :
    primaryWeight w (n • x) = (n : ℝ) * primaryWeight w x := by
  simp only [primaryWeight_def, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, Nat.cast_mul,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- A strictly positive weight vector `w` assigns positive weight to every nonzero `x`. -/
theorem primaryWeight_pos_of_ne_zero {w : Fin p → ℝ} (hw : ∀ i : Fin p, 0 < w i)
    {x : Fin p →₀ ℕ} (hx : x ≠ 0) : 0 < primaryWeight w x := by
  obtain ⟨i, hi⟩ : ∃ i : Fin p, x i ≠ 0 := by
    by_contra! hall; exact hx (Finsupp.ext hall)
  have hterm : 0 < w i * (x i : ℝ) := mul_pos (hw i) (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hi))
  have hle : w i * (x i : ℝ) ≤ primaryWeight w x := by
    rw [primaryWeight_def]
    exact Finset.single_le_sum (fun j _ ↦ mul_nonneg (hw j).le (Nat.cast_nonneg _))
      (Finset.mem_univ i)
  exact lt_of_lt_of_le hterm hle

/-- Componentwise `≤` preserves `primaryWeight w` when all weights `w i` are nonnegative. -/
theorem primaryWeight_le_of_le {w : Fin p → ℝ} (hw : ∀ i : Fin p, 0 ≤ w i)
    {x y : Fin p →₀ ℕ} (hxy : x ≤ y) : primaryWeight w x ≤ primaryWeight w y := by
  rw [primaryWeight_def, primaryWeight_def]
  exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (hxy i)) (hw i)

/-- For the unit weight vector `fun _ ↦ 1`, `primaryWeight` equals total coordinate degree. -/
theorem primaryWeight_eq_degree_of_ones (x : Fin p →₀ ℕ) :
    primaryWeight (fun _ : Fin p ↦ (1 : ℝ)) x = (x.degree : ℝ) := by
  simp [primaryWeight_def, Finsupp.degree_eq_sum]

/-- A vector `w : Fin p → ℝ` is a *primary weight* for `m` if `0 < w i` for all `i` and strict
inequality of `w`-weights implies strict inequality in `m`. -/
def IsPrimaryWeight (m : MonomialOrder (Fin p)) (w : Fin p → ℝ) : Prop :=
  (∀ i : Fin p, 0 < w i) ∧
    ∀ x y : Fin p →₀ ℕ, primaryWeight w x < primaryWeight w y → m.toSyn x < m.toSyn y

/-- Explicit unfolding of `IsPrimaryWeight`. -/
theorem isPrimaryWeight_def (m : MonomialOrder (Fin p)) (w : Fin p → ℝ) :
    IsPrimaryWeight m w ↔ (∀ i : Fin p, 0 < w i) ∧
      ∀ x y : Fin p →₀ ℕ, primaryWeight w x < primaryWeight w y → m.toSyn x < m.toSyn y := by rfl

/-- Every coordinate of a primary weight vector is strictly positive. -/
theorem IsPrimaryWeight.pos {m : MonomialOrder (Fin p)} {w : Fin p → ℝ}
    (hw : IsPrimaryWeight m w) (i : Fin p) : 0 < w i := hw.1 i

/-- Strict inequality of primary weights yields strict inequality in the monomial order. -/
theorem IsPrimaryWeight.lt_of_primaryWeight_lt {m : MonomialOrder (Fin p)} {w : Fin p → ℝ}
    (hw : IsPrimaryWeight m w) {x y : Fin p →₀ ℕ} (h : primaryWeight w x < primaryWeight w y) :
    m.toSyn x < m.toSyn y := hw.2 x y h

/-- Monotonicity of a primary weight along its monomial order, proved by contrapositive. -/
theorem IsPrimaryWeight.primaryWeight_le_of_le {m : MonomialOrder (Fin p)} {w : Fin p → ℝ}
    (hw : IsPrimaryWeight m w) {x y : Fin p →₀ ℕ} (h : m.toSyn x ≤ m.toSyn y) :
    primaryWeight w x ≤ primaryWeight w y := by
  by_contra! hlt; exact (not_lt_of_ge h) (hw.2 y x hlt)

/-- Every monomial order admitting a primary weight has finite initial segments on every `C`. -/
theorem IsPrimaryWeight.hasFiniteInitialSegments {m : MonomialOrder (Fin p)} {w : Fin p → ℝ}
    (hw : IsPrimaryWeight m w) (C : AddSubmonoid (Fin p →₀ ℕ)) :
    HasFiniteInitialSegments C m := by
  intro f _
  obtain ⟨N, hN⟩ := exists_nat_ge (∑ i : Fin p, primaryWeight w f / w i)
  refine (Finsupp.finite_of_degree_le (σ := Fin p) N).subset fun x hx ↦ ?_
  change x.degree ≤ N
  have hwf : primaryWeight w x ≤ primaryWeight w f := hw.primaryWeight_le_of_le hx.2
  have hcoord : ∀ i : Fin p, (x i : ℝ) ≤ primaryWeight w f / w i := fun i ↦ by
    refine (le_div_iff₀ (hw.pos i)).mpr (le_trans ?_ hwf)
    rw [mul_comm, primaryWeight_def]
    exact Finset.single_le_sum (fun j _ ↦ mul_nonneg (hw.pos j).le (Nat.cast_nonneg _))
      (Finset.mem_univ i)
  have hdeg : (x.degree : ℝ) ≤ (N : ℝ) := by
    calc (x.degree : ℝ) = ∑ i : Fin p, (x i : ℝ) := by simp [Finsupp.degree_eq_sum]
      _ ≤ ∑ i : Fin p, primaryWeight w f / w i := Finset.sum_le_sum fun i _ ↦ hcoord i
      _ ≤ (N : ℝ) := hN
  exact Nat.cast_le.mp hdeg

/-- The cone partial order `coneLe C` implies inequality in any monomial order `m`. -/
theorem coneLe_imp_toSyn_le {C : AddSubmonoid (Fin p →₀ ℕ)} (m : MonomialOrder (Fin p))
    {x y : Fin p →₀ ℕ} (h : coneLe C x y) : m.toSyn x ≤ m.toSyn y :=
  m.toSyn_monotone (coneLe_imp_le h)

/-- Every nonzero element of `Fin p →₀ ℕ` is strictly positive in any monomial order `m`. -/
theorem zero_toSyn_lt {m : MonomialOrder (Fin p)} {x : Fin p →₀ ℕ} (hx : x ≠ 0) :
    0 < m.toSyn x :=
  m.toSyn_lt_iff_ne_zero.mpr (mt (m.toSyn_eq_zero_iff x).mp hx)

end MonomialOrdersAndWeights

/-! ### Frobenius element, Frobenius rank, small elements, multiplicity, conductor, rays -/

section MonomialInvariants

variable {p : ℕ}

/-- A `C`-semigroup `S` *has a Frobenius element* relative to `C` if `gaps C S` is nonempty. -/
def HasFrobenius (C S : AddSubmonoid (Fin p →₀ ℕ)) : Prop :=
  IsConeSemigroup C S ∧ (gaps C S).Nonempty

/-- Explicit unfolding of `HasFrobenius`. -/
theorem hasFrobenius_def (C S : AddSubmonoid (Fin p →₀ ℕ)) :
    HasFrobenius C S ↔ IsConeSemigroup C S ∧ (gaps C S).Nonempty := by rfl

/-- `HasFrobenius C S` yields `IsConeSemigroup C S`. -/
theorem HasFrobenius.isConeSemigroup {C S : AddSubmonoid (Fin p →₀ ℕ)} (h : HasFrobenius C S) :
    IsConeSemigroup C S := h.1

/-- `HasFrobenius C S` yields `(gaps C S).Nonempty`. -/
theorem HasFrobenius.nonempty_gaps {C S : AddSubmonoid (Fin p →₀ ℕ)} (h : HasFrobenius C S) :
    (gaps C S).Nonempty := h.2

/-- A `C`-semigroup `S` has a Frobenius element if and only if `S < C`. -/
theorem hasFrobenius_iff_lt {C S : AddSubmonoid (Fin p →₀ ℕ)} :
    HasFrobenius C S ↔ IsConeSemigroup C S ∧ S < C := by
  refine ⟨fun ⟨hS, hne⟩ ↦ ⟨hS, lt_of_le_of_ne hS.le fun heq ↦ ?_⟩, fun ⟨hS, hlt⟩ ↦ ⟨hS, ?_⟩⟩
  · rw [← gaps_eq_empty_iff hS.le] at heq; exact (Set.ne_empty_iff_nonempty.mpr hne) heq
  · rw [← Set.ne_empty_iff_nonempty, ne_eq, gaps_eq_empty_iff hS.le]; exact hlt.ne

/-- A `C`-semigroup `S` has a Frobenius element if and only if `0 < genus C S`. -/
theorem hasFrobenius_iff_genus_pos {C S : AddSubmonoid (Fin p →₀ ℕ)} :
    HasFrobenius C S ↔ IsConeSemigroup C S ∧ 0 < genus C S :=
  ⟨fun ⟨hS, hne⟩ ↦ ⟨hS, by rw [genus_def]; exact (Set.ncard_pos hS.finite_gaps).mpr hne⟩,
    fun ⟨hS, hpos⟩ ↦ ⟨hS, (Set.ncard_pos hS.finite_gaps).mp (genus_def C S ▸ hpos)⟩⟩

private noncomputable def maxGap (C S : AddSubmonoid (Fin p →₀ ℕ))
    (m : MonomialOrder (Fin p)) (h : HasFrobenius C S) : Fin p →₀ ℕ := by
  classical
  exact m.toSyn.symm ((h.1.finite_gaps.toFinset.image m.toSyn).max'
    (by simpa [Set.Nonempty] using h.2))

private lemma maxGap_spec {C S : AddSubmonoid (Fin p →₀ ℕ)} {m : MonomialOrder (Fin p)}
    (h : HasFrobenius C S) :
    maxGap C S m h ∈ gaps C S ∧ ∀ x ∈ gaps C S, m.toSyn x ≤ m.toSyn (maxGap C S m h) := by
  classical
  set F : Finset m.syn := h.1.finite_gaps.toFinset.image m.toSyn
  have hFne : F.Nonempty := by simpa [F, Set.Nonempty] using h.2
  obtain ⟨g, hgF, hgm⟩ := Finset.mem_image.mp (Finset.max'_mem F hFne)
  have hEq : maxGap C S m h = g := by
    dsimp only [maxGap]; rw [← hgm, AddEquiv.symm_apply_apply]
  refine ⟨hEq ▸ h.1.finite_gaps.mem_toFinset.mp hgF, fun x hx ↦ ?_⟩
  dsimp only [maxGap]; rw [AddEquiv.apply_symm_apply]
  exact Finset.le_max' F (m.toSyn x)
    (Finset.mem_image_of_mem m.toSyn (h.1.finite_gaps.mem_toFinset.mpr hx))

/-- The *Frobenius element* of `S` for `m` (`m`-max gap when `HasFrobenius C S`, else `0`). -/
noncomputable def frobenius (C S : AddSubmonoid (Fin p →₀ ℕ)) (m : MonomialOrder (Fin p)) :
    Fin p →₀ ℕ :=
  @dite _ (HasFrobenius C S) (Classical.propDecidable _) (maxGap C S m) (fun _ ↦ 0)

private lemma frobenius_eq_maxGap {C S : AddSubmonoid (Fin p →₀ ℕ)} {m : MonomialOrder (Fin p)}
    (h : HasFrobenius C S) : frobenius C S m = maxGap C S m h := by
  classical
  change (if h' : HasFrobenius C S then maxGap C S m h' else 0) = maxGap C S m h
  split_ifs; rfl

/-- The Frobenius element belongs to `gaps C S` whenever `HasFrobenius C S`. -/
theorem frobenius_mem_gaps {C S : AddSubmonoid (Fin p →₀ ℕ)} {m : MonomialOrder (Fin p)}
    (h : HasFrobenius C S) : frobenius C S m ∈ gaps C S := by
  rw [frobenius_eq_maxGap h]; exact (maxGap_spec h).1

/-- The Frobenius element belongs to `C` whenever `HasFrobenius C S`. -/
theorem frobenius_mem_cone {C S : AddSubmonoid (Fin p →₀ ℕ)} {m : MonomialOrder (Fin p)}
    (h : HasFrobenius C S) : frobenius C S m ∈ C := (frobenius_mem_gaps h).1

/-- The Frobenius element is nonzero whenever `HasFrobenius C S`. -/
theorem frobenius_ne_zero {C S : AddSubmonoid (Fin p →₀ ℕ)} {m : MonomialOrder (Fin p)}
    (h : HasFrobenius C S) : frobenius C S m ≠ 0 :=
  fun h0 ↦ zero_notMem_gaps C S (h0 ▸ frobenius_mem_gaps h)

/-- Every gap of `S` in `C` is `≤ frobenius C S m` in `m`. -/
theorem le_frobenius_of_mem_gaps {C S : AddSubmonoid (Fin p →₀ ℕ)} {m : MonomialOrder (Fin p)}
    (h : HasFrobenius C S) {x : Fin p →₀ ℕ} (hx : x ∈ gaps C S) :
    m.toSyn x ≤ m.toSyn (frobenius C S m) := by
  rw [frobenius_eq_maxGap h]; exact (maxGap_spec h).2 x hx

/-- Every element of `C` strictly greater than `frobenius C S m` in `m` belongs to `S`. -/
theorem mem_of_frobenius_lt {C S : AddSubmonoid (Fin p →₀ ℕ)} {m : MonomialOrder (Fin p)}
    (h : HasFrobenius C S) {x : Fin p →₀ ℕ} (hxC : x ∈ C)
    (hgt : m.toSyn (frobenius C S m) < m.toSyn x) : x ∈ S := by
  by_contra hxS; exact (not_lt_of_ge (le_frobenius_of_mem_gaps h ⟨hxC, hxS⟩)) hgt

/-- Characterization of `frobenius C S m` as the unique `m`-maximum of `gaps C S`. -/
theorem frobenius_eq_iff {C S : AddSubmonoid (Fin p →₀ ℕ)} {m : MonomialOrder (Fin p)}
    (h : HasFrobenius C S) {f : Fin p →₀ ℕ} :
    frobenius C S m = f ↔ f ∈ gaps C S ∧ ∀ x ∈ gaps C S, m.toSyn x ≤ m.toSyn f := by
  refine ⟨fun hf ↦ hf ▸ ⟨frobenius_mem_gaps h, fun x hx ↦ le_frobenius_of_mem_gaps h hx⟩, ?_⟩
  rintro ⟨hf_gaps, hf_max⟩
  exact m.toSyn.injective
    (le_antisymm (hf_max _ (frobenius_mem_gaps h)) (le_frobenius_of_mem_gaps h hf_gaps))

/-- The Frobenius element is always a special gap of `S` in `C`. -/
theorem frobenius_mem_specialGaps {C S : AddSubmonoid (Fin p →₀ ℕ)} {m : MonomialOrder (Fin p)}
    (h : HasFrobenius C S) : frobenius C S m ∈ specialGaps C S := by
  refine ⟨frobenius_mem_gaps h, ?_, fun s hs hs0 ↦ ?_⟩
  · refine mem_of_frobenius_lt (m := m) h (nsmul_mem (frobenius_mem_cone h) 2) ?_
    rw [two_nsmul, map_add]; exact lt_add_of_pos_right _ (zero_toSyn_lt (frobenius_ne_zero h))
  · refine mem_of_frobenius_lt (m := m) h (C.add_mem (frobenius_mem_cone h) (h.1.le hs)) ?_
    rw [map_add]; exact lt_add_of_pos_right _ (zero_toSyn_lt hs0)

/-- Erasing `x ∈ msg S` strictly below `frobenius C S m` preserves the Frobenius element. -/
theorem frobenius_eraseGenerator {C S : AddSubmonoid (Fin p →₀ ℕ)} {m : MonomialOrder (Fin p)}
    (hS : IsConeSemigroup C S) (hF : HasFrobenius C S) {x : Fin p →₀ ℕ} (hx : x ∈ msg S)
    (hxf : m.toSyn x < m.toSyn (frobenius C S m)) :
    frobenius C (eraseGenerator S hx) m = frobenius C S m := by
  have hmem : frobenius C S m ∈ gaps C (eraseGenerator S hx) :=
    gaps_eraseGenerator hS.le hx ▸ Set.mem_insert_of_mem x (frobenius_mem_gaps hF)
  have hF' : HasFrobenius C (eraseGenerator S hx) := ⟨hS.eraseGenerator hx, ⟨_, hmem⟩⟩
  refine (frobenius_eq_iff hF').mpr ⟨hmem, fun y hy ↦ ?_⟩
  rw [gaps_eraseGenerator hS.le hx, Set.mem_insert_iff] at hy
  rcases hy with rfl | hy_gaps
  · exact hxf.le
  · exact le_frobenius_of_mem_gaps hF hy_gaps

/-- Adjoining a special gap `x ≠ frobenius C S m` preserves the Frobenius element. -/
theorem frobenius_adjoinSpecialGap {C S : AddSubmonoid (Fin p →₀ ℕ)} {m : MonomialOrder (Fin p)}
    (hS : IsConeSemigroup C S) (hF : HasFrobenius C S) {x : Fin p →₀ ℕ}
    (hx : x ∈ specialGaps C S) (hxf : x ≠ frobenius C S m) :
    frobenius C (adjoinSpecialGap hx) m = frobenius C S m := by
  have hmem : frobenius C S m ∈ gaps C (adjoinSpecialGap hx) :=
    gaps_adjoinSpecialGap hx ▸ ⟨frobenius_mem_gaps hF, Ne.symm hxf⟩
  have hF' : HasFrobenius C (adjoinSpecialGap hx) := ⟨hS.adjoinSpecialGap hx, ⟨_, hmem⟩⟩
  refine (frobenius_eq_iff hF').mpr ⟨hmem, fun y hy ↦ ?_⟩
  rw [gaps_adjoinSpecialGap hx] at hy
  exact le_frobenius_of_mem_gaps hF hy.1

/-- The *Frobenius rank* `N(f)`: count of nonzero elements of `C` with `m.toSyn x ≤ m.toSyn f`. -/
noncomputable def frobeniusRank (C : AddSubmonoid (Fin p →₀ ℕ)) (m : MonomialOrder (Fin p))
    (f : Fin p →₀ ℕ) : ℕ :=
  ({x : Fin p →₀ ℕ | x ∈ C ∧ x ≠ 0 ∧ m.toSyn x ≤ m.toSyn f}).ncard

/-- Explicit unfolding of `frobeniusRank`. -/
theorem frobeniusRank_def (C : AddSubmonoid (Fin p →₀ ℕ)) (m : MonomialOrder (Fin p))
    (f : Fin p →₀ ℕ) : frobeniusRank C m f =
      ({x : Fin p →₀ ℕ | x ∈ C ∧ x ≠ 0 ∧ m.toSyn x ≤ m.toSyn f}).ncard := by rfl

/-- The Frobenius rank of `0` is `0`. -/
@[simp]
theorem frobeniusRank_zero (C : AddSubmonoid (Fin p →₀ ℕ)) (m : MonomialOrder (Fin p)) :
    frobeniusRank C m 0 = 0 := by
  rw [frobeniusRank_def]
  have hempty : {x : Fin p →₀ ℕ | x ∈ C ∧ x ≠ 0 ∧ m.toSyn x ≤ m.toSyn 0} = ∅ := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and, map_zero,
      m.eq_zero_iff.symm, m.toSyn_eq_zero_iff]
    exact fun _ hx0 h0 ↦ hx0 h0
  rw [hempty, Set.ncard_empty]

/-- For `f ∈ C`, `0 < frobeniusRank C m f` if and only if `f ≠ 0`. -/
theorem frobeniusRank_pos_iff {C : AddSubmonoid (Fin p →₀ ℕ)} {m : MonomialOrder (Fin p)}
    (hfin : HasFiniteInitialSegments C m) {f : Fin p →₀ ℕ} (hfC : f ∈ C) :
    0 < frobeniusRank C m f ↔ f ≠ 0 := by
  rw [frobeniusRank_def, Set.ncard_pos (hfin.finite_nonzero_initialSegment hfC)]
  refine ⟨fun ⟨x, _, hx0, hxf⟩ hf0 ↦ ?_, fun hf0 ↦ ⟨f, hfC, hf0, le_rfl⟩⟩
  rw [hf0, map_zero] at hxf
  exact hx0 ((m.toSyn_eq_zero_iff x).mp (m.eq_zero_iff.mpr hxf))

/-- `frobeniusRank C m` is strictly monotone on `C` with respect to `m`. -/
theorem frobeniusRank_strictMono {C : AddSubmonoid (Fin p →₀ ℕ)} {m : MonomialOrder (Fin p)}
    (hfin : HasFiniteInitialSegments C m) {x y : Fin p →₀ ℕ} (hx : x ∈ C) (hy : y ∈ C)
    (hxy : m.toSyn x < m.toSyn y) : frobeniusRank C m x < frobeniusRank C m y := by
  have hy0 : y ≠ 0 := fun h0 ↦ (not_lt_of_ge (m.zero_le (m.toSyn x))) (by simpa [h0] using hxy)
  have hfx := hfin.finite_nonzero_initialSegment hx
  have hfy := hfin.finite_nonzero_initialSegment hy
  rw [frobeniusRank_def, frobeniusRank_def, Set.ncard_eq_toFinset_card _ hfx,
    Set.ncard_eq_toFinset_card _ hfy]
  refine Finset.card_lt_card ⟨fun z hz ↦ ?_, fun hsub ↦ ?_⟩
  · rw [Set.Finite.mem_toFinset] at hz ⊢; exact ⟨hz.1, hz.2.1, hz.2.2.trans hxy.le⟩
  · have hy_mem : y ∈ hfx.toFinset := hsub (hfy.mem_toFinset.mpr ⟨hy, hy0, le_rfl⟩)
    exact (not_le_of_gt hxy) (hfx.mem_toFinset.mp hy_mem).2.2

/-- `frobeniusRank C m` is injective on `C`. -/
theorem frobeniusRank_injOn {C : AddSubmonoid (Fin p →₀ ℕ)} {m : MonomialOrder (Fin p)}
    (hfin : HasFiniteInitialSegments C m) :
    Set.InjOn (frobeniusRank C m) (C : Set (Fin p →₀ ℕ)) := by
  intro x hx y hy hrank
  rcases lt_trichotomy (m.toSyn x) (m.toSyn y) with hlt | heq | hgt
  · exact ((frobeniusRank_strictMono hfin hx hy hlt).ne hrank).elim
  · exact m.toSyn.injective heq
  · exact ((frobeniusRank_strictMono hfin hy hx hgt).ne hrank.symm).elim

/-- The genus of `S` in `C` is at most `frobeniusRank C m (frobenius C S m)`. -/
theorem genus_le_frobeniusRank {C S : AddSubmonoid (Fin p →₀ ℕ)} {m : MonomialOrder (Fin p)}
    (hfin : HasFiniteInitialSegments C m) (hF : HasFrobenius C S) :
    genus C S ≤ frobeniusRank C m (frobenius C S m) := by
  rw [genus_def, frobeniusRank_def]
  exact Set.ncard_le_ncard (fun x hx ↦ ⟨hx.1, fun h0 ↦ zero_notMem_gaps C S (h0 ▸ hx),
    le_frobenius_of_mem_gaps hF hx⟩) (hfin.finite_nonzero_initialSegment (frobenius_mem_cone hF))

/-- The set `N(S)` of *small elements* of `S` strictly below `frobenius C S m` in `m`. -/
noncomputable def smallElements (C S : AddSubmonoid (Fin p →₀ ℕ))
    (m : MonomialOrder (Fin p)) : Set (Fin p →₀ ℕ) :=
  {x : Fin p →₀ ℕ | x ∈ S ∧ m.toSyn x < m.toSyn (frobenius C S m)}

/-- Explicit unfolding of `smallElements`. -/
theorem smallElements_def (C S : AddSubmonoid (Fin p →₀ ℕ)) (m : MonomialOrder (Fin p)) :
    smallElements C S m =
      {x : Fin p →₀ ℕ | x ∈ S ∧ m.toSyn x < m.toSyn (frobenius C S m)} := by rfl

/-- Membership characterization for `smallElements`. -/
@[simp]
theorem mem_smallElements {C S : AddSubmonoid (Fin p →₀ ℕ)} {m : MonomialOrder (Fin p)}
    {x : Fin p →₀ ℕ} :
    x ∈ smallElements C S m ↔ x ∈ S ∧ m.toSyn x < m.toSyn (frobenius C S m) := by rfl

/-- Zero belongs to `smallElements C S m` whenever `HasFrobenius C S`. -/
theorem zero_mem_smallElements {C S : AddSubmonoid (Fin p →₀ ℕ)} {m : MonomialOrder (Fin p)}
    (hF : HasFrobenius C S) : (0 : Fin p →₀ ℕ) ∈ smallElements C S m :=
  ⟨S.zero_mem, by rw [map_zero]; exact zero_toSyn_lt (frobenius_ne_zero hF)⟩

/-- `smallElements C S m` is finite under `HasFiniteInitialSegments C m` and `HasFrobenius C S`. -/
theorem finite_smallElements {C S : AddSubmonoid (Fin p →₀ ℕ)} {m : MonomialOrder (Fin p)}
    (hfin : HasFiniteInitialSegments C m) (hF : HasFrobenius C S) :
    (smallElements C S m).Finite :=
  (hfin.finite_initialSegment (frobenius_mem_cone hF)).subset fun _ hx ↦ ⟨hF.1.le hx.1, hx.2.le⟩

/-- The count `n(S)` of small elements of `S` below `frobenius C S m`. -/
noncomputable def smallCount (C S : AddSubmonoid (Fin p →₀ ℕ))
    (m : MonomialOrder (Fin p)) : ℕ := (smallElements C S m).ncard

/-- Explicit unfolding of `smallCount`. -/
theorem smallCount_def (C S : AddSubmonoid (Fin p →₀ ℕ)) (m : MonomialOrder (Fin p)) :
    smallCount C S m = (smallElements C S m).ncard := by rfl

/-- Whenever `HasFrobenius C S` and `HasFiniteInitialSegments C m`, `1 ≤ smallCount C S m`. -/
theorem one_le_smallCount {C S : AddSubmonoid (Fin p →₀ ℕ)} {m : MonomialOrder (Fin p)}
    (hfin : HasFiniteInitialSegments C m) (hF : HasFrobenius C S) :
    1 ≤ smallCount C S m :=
  Nat.succ_le_of_lt ((Set.ncard_pos (finite_smallElements hfin hF)).mpr
    ⟨0, zero_mem_smallElements hF⟩)

/-- Fundamental counting identity: `smallCount C S m + genus C S = frobeniusRank C m (f) + 1`. -/
theorem smallCount_add_genus {C S : AddSubmonoid (Fin p →₀ ℕ)} {m : MonomialOrder (Fin p)}
    (hfin : HasFiniteInitialSegments C m) (hF : HasFrobenius C S) :
    smallCount C S m + genus C S = frobeniusRank C m (frobenius C S m) + 1 := by
  let B₀ : Set (Fin p →₀ ℕ) := {x : Fin p →₀ ℕ | x ∈ C ∧ m.toSyn x ≤ m.toSyn (frobenius C S m)}
  let B : Set (Fin p →₀ ℕ) :=
    {x : Fin p →₀ ℕ | x ∈ C ∧ x ≠ 0 ∧ m.toSyn x ≤ m.toSyn (frobenius C S m)}
  have hB₀_fin : B₀.Finite := hfin.finite_initialSegment (frobenius_mem_cone (m := m) hF)
  have hB_fin : B.Finite := hfin.finite_nonzero_initialSegment (frobenius_mem_cone (m := m) hF)
  have hB₀_eq : B₀ = insert 0 B := by
    ext x; by_cases hx0 : x = 0 <;> simp [B₀, B, hx0, C.zero_mem, m.zero_le]
  have hB₀_card : B₀.ncard = frobeniusRank C m (frobenius C S m) + 1 := by
    rw [hB₀_eq, Set.ncard_insert_of_notMem (by simp [B]) hB_fin, frobeniusRank_def]
  have h_inter : B₀ ∩ (S : Set (Fin p →₀ ℕ)) = smallElements C S m := by
    ext x; simp only [B₀, Set.mem_inter_iff, Set.mem_ofPred_eq, SetLike.mem_coe, mem_smallElements]
    refine ⟨fun ⟨⟨_, hle⟩, hxS⟩ ↦ ⟨hxS, lt_of_le_of_ne hle fun heq ↦ ?_⟩,
      fun ⟨hxS, hlt⟩ ↦ ⟨⟨hF.1.le hxS, hlt.le⟩, hxS⟩⟩
    exact (frobenius_mem_gaps hF).2 (m.toSyn.injective heq ▸ hxS)
  have h_sdiff : B₀ \ (S : Set (Fin p →₀ ℕ)) = gaps C S := by
    ext x; simp only [B₀, Set.mem_sdiff, Set.mem_ofPred_eq, SetLike.mem_coe, mem_gaps]
    exact ⟨fun ⟨⟨hxC, _⟩, hxS⟩ ↦ ⟨hxC, hxS⟩,
      fun hx ↦ ⟨⟨hx.1, le_frobenius_of_mem_gaps hF hx⟩, hx.2⟩⟩
  have hpart := Set.ncard_inter_add_ncard_sdiff_eq_ncard B₀ (S : Set (Fin p →₀ ℕ)) hB₀_fin
  rw [h_inter, h_sdiff, ← smallCount_def, ← genus_def, hB₀_card] at hpart; exact hpart

/-- Subtracted form of the fundamental counting identity. -/
theorem smallCount_sub_one_add_genus {C S : AddSubmonoid (Fin p →₀ ℕ)}
    {m : MonomialOrder (Fin p)} (hfin : HasFiniteInitialSegments C m) (hF : HasFrobenius C S) :
    smallCount C S m - 1 + genus C S = frobeniusRank C m (frobenius C S m) := by
  have h1 := one_le_smallCount hfin hF; have h2 := smallCount_add_genus hfin hF; omega

private lemma exists_ne_zero_of_ne_bot {S : AddSubmonoid (Fin p →₀ ℕ)} (hS : S ≠ ⊥) :
    ∃ x ∈ S, x ≠ 0 := by
  by_contra! hall; exact hS (eq_bot_iff.mpr fun x hx ↦ AddSubmonoid.mem_bot.mpr (hall x hx))

private lemma minNonzero_nonempty {S : AddSubmonoid (Fin p →₀ ℕ)} {m : MonomialOrder (Fin p)}
    (hS : S ≠ ⊥) : (m.toSyn '' {x : Fin p →₀ ℕ | x ∈ S ∧ x ≠ 0}).Nonempty := by
  obtain ⟨x, hxS, hx0⟩ := exists_ne_zero_of_ne_bot hS; exact ⟨m.toSyn x, x, ⟨hxS, hx0⟩, rfl⟩

private noncomputable def minNonzero (S : AddSubmonoid (Fin p →₀ ℕ))
    (m : MonomialOrder (Fin p)) (hS : S ≠ ⊥) : Fin p →₀ ℕ :=
  m.toSyn.symm (WellFounded.min wellFounded_lt _ (minNonzero_nonempty (m := m) hS))

private lemma minNonzero_spec {S : AddSubmonoid (Fin p →₀ ℕ)} {m : MonomialOrder (Fin p)}
    (hS : S ≠ ⊥) :
    minNonzero S m hS ∈ S ∧ minNonzero S m hS ≠ 0 ∧
      ∀ x ∈ S, x ≠ 0 → m.toSyn (minNonzero S m hS) ≤ m.toSyn x := by
  obtain ⟨g, ⟨hgS, hg0⟩, hgm⟩ :=
    WellFounded.min_mem wellFounded_lt _ (minNonzero_nonempty (m := m) hS)
  have hEq : minNonzero S m hS = g := by
    dsimp only [minNonzero]; rw [← hgm, AddEquiv.symm_apply_apply]
  refine ⟨hEq ▸ hgS, hEq ▸ hg0, fun x hxS hx0 ↦ ?_⟩
  dsimp only [minNonzero]; rw [AddEquiv.apply_symm_apply]
  exact not_lt.mp (WellFounded.not_lt_min wellFounded_lt _ (by exact ⟨x, ⟨hxS, hx0⟩, rfl⟩))

/-- The *multiplicity* `m(S)` of `S ≠ ⊥` for `m` (`m`-minimum nonzero element, `0` if `S = ⊥`). -/
noncomputable def multiplicity (S : AddSubmonoid (Fin p →₀ ℕ))
    (m : MonomialOrder (Fin p)) : Fin p →₀ ℕ :=
  @dite _ (S ≠ ⊥) (Classical.propDecidable _) (minNonzero S m) (fun _ ↦ 0)

private lemma multiplicity_eq_minNonzero {S : AddSubmonoid (Fin p →₀ ℕ)}
    {m : MonomialOrder (Fin p)} (hS : S ≠ ⊥) : multiplicity S m = minNonzero S m hS := by
  rw [multiplicity]; split_ifs; rfl

/-- The multiplicity `multiplicity S m` belongs to `S` whenever `S ≠ ⊥`. -/
theorem multiplicity_mem {S : AddSubmonoid (Fin p →₀ ℕ)} {m : MonomialOrder (Fin p)}
    (hS : S ≠ ⊥) : multiplicity S m ∈ S := by
  rw [multiplicity_eq_minNonzero hS]; exact (minNonzero_spec hS).1

/-- The multiplicity `multiplicity S m` is nonzero whenever `S ≠ ⊥`. -/
theorem multiplicity_ne_zero {S : AddSubmonoid (Fin p →₀ ℕ)} {m : MonomialOrder (Fin p)}
    (hS : S ≠ ⊥) : multiplicity S m ≠ 0 := by
  rw [multiplicity_eq_minNonzero hS]; exact (minNonzero_spec hS).2.1

/-- Every nonzero element of `S` is `≥ multiplicity S m` in `m`. -/
theorem multiplicity_le_of_mem {S : AddSubmonoid (Fin p →₀ ℕ)} {m : MonomialOrder (Fin p)}
    (hS : S ≠ ⊥) {x : Fin p →₀ ℕ} (hx : x ∈ S) (hx0 : x ≠ 0) :
    m.toSyn (multiplicity S m) ≤ m.toSyn x := by
  rw [multiplicity_eq_minNonzero hS]; exact (minNonzero_spec hS).2.2 x hx hx0

/-- Characterization of `multiplicity S m` as the unique `m`-minimum nonzero element of `S`. -/
theorem multiplicity_eq_iff {S : AddSubmonoid (Fin p →₀ ℕ)} {m : MonomialOrder (Fin p)}
    (hS : S ≠ ⊥) {x : Fin p →₀ ℕ} :
    multiplicity S m = x ↔ x ∈ S ∧ x ≠ 0 ∧ ∀ y ∈ S, y ≠ 0 → m.toSyn x ≤ m.toSyn y := by
  refine ⟨fun hx ↦ hx ▸ ⟨multiplicity_mem hS, multiplicity_ne_zero hS,
    fun y hy hy0 ↦ multiplicity_le_of_mem hS hy hy0⟩, ?_⟩
  rintro ⟨hxS, hx0, hmin⟩
  exact m.toSyn.injective (le_antisymm (multiplicity_le_of_mem hS hxS hx0)
    (hmin _ (multiplicity_mem hS) (multiplicity_ne_zero hS)))

/-- The multiplicity `multiplicity S m` is always a minimal generator of `S`. -/
theorem multiplicity_mem_msg {S : AddSubmonoid (Fin p →₀ ℕ)} {m : MonomialOrder (Fin p)}
    (hS : S ≠ ⊥) : multiplicity S m ∈ msg S := by
  refine ⟨multiplicity_mem hS, multiplicity_ne_zero hS, fun y hy z hz hsum ↦ ?_⟩
  by_contra! hne
  have hlt : m.toSyn (multiplicity S m) < m.toSyn (y + z) := by
    rw [map_add]
    exact lt_of_le_of_lt (multiplicity_le_of_mem (m := m) hS hy hne.1)
      (lt_add_of_pos_right _ (zero_toSyn_lt hne.2))
  exact (ne_of_lt hlt) (congrArg m.toSyn hsum)

private lemma two_smul_frobenius_mem_above {C S : AddSubmonoid (Fin p →₀ ℕ)}
    {m : MonomialOrder (Fin p)} (hF : HasFrobenius C S) :
    2 • frobenius C S m ∈ S ∧ m.toSyn (frobenius C S m) < m.toSyn (2 • frobenius C S m) :=
  ⟨(frobenius_mem_specialGaps hF).2.1, by
    rw [two_nsmul, map_add]; exact lt_add_of_pos_right _ (zero_toSyn_lt (frobenius_ne_zero hF))⟩

private lemma minAboveFrobenius_nonempty {C S : AddSubmonoid (Fin p →₀ ℕ)}
    {m : MonomialOrder (Fin p)} (hF : HasFrobenius C S) :
    (m.toSyn '' {x : Fin p →₀ ℕ | x ∈ S ∧ m.toSyn (frobenius C S m) < m.toSyn x}).Nonempty :=
  ⟨m.toSyn (2 • frobenius C S m), 2 • frobenius C S m, two_smul_frobenius_mem_above hF, rfl⟩

private noncomputable def minAboveFrobenius (C S : AddSubmonoid (Fin p →₀ ℕ))
    (m : MonomialOrder (Fin p)) (hF : HasFrobenius C S) : Fin p →₀ ℕ :=
  m.toSyn.symm (WellFounded.min wellFounded_lt _ (minAboveFrobenius_nonempty hF))

private lemma minAboveFrobenius_spec {C S : AddSubmonoid (Fin p →₀ ℕ)}
    {m : MonomialOrder (Fin p)} (hF : HasFrobenius C S) :
    minAboveFrobenius C S m hF ∈ S ∧
      m.toSyn (frobenius C S m) < m.toSyn (minAboveFrobenius C S m hF) ∧
      ∀ x ∈ S, m.toSyn (frobenius C S m) < m.toSyn x →
        m.toSyn (minAboveFrobenius C S m hF) ≤ m.toSyn x := by
  obtain ⟨g, ⟨hgS, hg_lt⟩, hgm⟩ :=
    WellFounded.min_mem wellFounded_lt _ (minAboveFrobenius_nonempty (m := m) hF)
  have hEq : minAboveFrobenius C S m hF = g := by
    dsimp only [minAboveFrobenius]; rw [← hgm, AddEquiv.symm_apply_apply]
  refine ⟨hEq ▸ hgS, hEq ▸ hg_lt, fun x hxS hx_lt ↦ ?_⟩
  dsimp only [minAboveFrobenius]; rw [AddEquiv.apply_symm_apply]
  exact not_lt.mp (WellFounded.not_lt_min wellFounded_lt _ (by exact ⟨x, ⟨hxS, hx_lt⟩, rfl⟩))

/-- The *conductor* `c(S)` of `S` for `m` (`m`-minimum of `S` above `frobenius`, else `0`). -/
noncomputable def conductor (C S : AddSubmonoid (Fin p →₀ ℕ))
    (m : MonomialOrder (Fin p)) : Fin p →₀ ℕ :=
  @dite _ (HasFrobenius C S) (Classical.propDecidable _) (minAboveFrobenius C S m) (fun _ ↦ 0)

private lemma conductor_eq_minAbove {C S : AddSubmonoid (Fin p →₀ ℕ)}
    {m : MonomialOrder (Fin p)} (hF : HasFrobenius C S) :
    conductor C S m = minAboveFrobenius C S m hF := by rw [conductor]; split_ifs; rfl

/-- The conductor `conductor C S m` belongs to `S` whenever `HasFrobenius C S`. -/
theorem conductor_mem {C S : AddSubmonoid (Fin p →₀ ℕ)} {m : MonomialOrder (Fin p)}
    (hF : HasFrobenius C S) : conductor C S m ∈ S := by
  rw [conductor_eq_minAbove hF]; exact (minAboveFrobenius_spec hF).1

/-- `frobenius C S m < conductor C S m` in `m` whenever `HasFrobenius C S`. -/
theorem frobenius_lt_conductor {C S : AddSubmonoid (Fin p →₀ ℕ)} {m : MonomialOrder (Fin p)}
    (hF : HasFrobenius C S) : m.toSyn (frobenius C S m) < m.toSyn (conductor C S m) := by
  rw [conductor_eq_minAbove hF]; exact (minAboveFrobenius_spec hF).2.1

/-- Every element of `S` strictly greater than `frobenius C S m` is `≥ conductor C S m` in `m`. -/
theorem conductor_le_of_frobenius_lt {C S : AddSubmonoid (Fin p →₀ ℕ)}
    {m : MonomialOrder (Fin p)} (hF : HasFrobenius C S) {x : Fin p →₀ ℕ} (hx : x ∈ S)
    (hgt : m.toSyn (frobenius C S m) < m.toSyn x) :
    m.toSyn (conductor C S m) ≤ m.toSyn x := by
  rw [conductor_eq_minAbove hF]; exact (minAboveFrobenius_spec hF).2.2 x hx hgt

/-- Characterization of `conductor C S m` as the unique `m`-minimum of `S` above `frobenius`. -/
theorem conductor_eq_iff {C S : AddSubmonoid (Fin p →₀ ℕ)} {m : MonomialOrder (Fin p)}
    (hF : HasFrobenius C S) {c : Fin p →₀ ℕ} :
    conductor C S m = c ↔ c ∈ S ∧ m.toSyn (frobenius C S m) < m.toSyn c ∧
      ∀ x ∈ S, m.toSyn (frobenius C S m) < m.toSyn x → m.toSyn c ≤ m.toSyn x := by
  refine ⟨fun hc ↦ hc ▸ ⟨conductor_mem hF, frobenius_lt_conductor hF,
    fun x hx hgt ↦ conductor_le_of_frobenius_lt hF hx hgt⟩, ?_⟩
  rintro ⟨hcS, hc_lt, hmin⟩
  exact m.toSyn.injective (le_antisymm (conductor_le_of_frobenius_lt hF hcS hc_lt)
    (hmin _ (conductor_mem hF) (frobenius_lt_conductor hF)))

private lemma exists_pos_nsmul_mem_of_isExtremalRay {C S τ : AddSubmonoid (Fin p →₀ ℕ)}
    (hτ : IsExtremalRay C τ) (hS : IsConeSemigroup C S) :
    ∃ k : ℕ, 0 < k ∧ k • rayGen hτ ∈ S := by
  classical
  let D : ℕ := hS.finite_gaps.toFinset.sup Finsupp.degree
  refine ⟨D + 1, Nat.succ_pos D, ?_⟩
  by_contra hnot
  have hgap : (D + 1) • rayGen hτ ∈ gaps C S := ⟨nsmul_mem (rayGen_mem_cone hτ) (D + 1), hnot⟩
  have hle : ((D + 1) • rayGen hτ).degree ≤ D :=
    Finset.le_sup (f := Finsupp.degree) (hS.finite_gaps.mem_toFinset.mpr hgap)
  have hr_pos : 0 < (rayGen hτ).degree :=
    Nat.pos_of_ne_zero (mt (Finsupp.degree_eq_zero_iff (rayGen hτ)).mp (rayGen_ne_zero hτ))
  rw [map_nsmul, smul_eq_mul] at hle
  have hmul : D + 1 ≤ (D + 1) * (rayGen hτ).degree := Nat.le_mul_of_pos_right (D + 1) hr_pos
  omega

private noncomputable def minRayPos (C S τ : AddSubmonoid (Fin p →₀ ℕ))
    (h : IsExtremalRay C τ ∧ IsConeSemigroup C S) : Fin p →₀ ℕ := by
  classical
  exact Nat.find (exists_pos_nsmul_mem_of_isExtremalRay h.1 h.2) • rayGen h.1

/-- The *ray multiplicity* `mult_τ(S)` of `S` along an extremal ray `τ` of `C`. -/
noncomputable def rayMultiplicity (C S : AddSubmonoid (Fin p →₀ ℕ))
    (τ : AddSubmonoid (Fin p →₀ ℕ)) : Fin p →₀ ℕ :=
  @dite _ (IsExtremalRay C τ ∧ IsConeSemigroup C S) (Classical.propDecidable _)
    (minRayPos C S τ) (fun _ ↦ 0)

private lemma rayMultiplicity_eq_minRayPos {C S τ : AddSubmonoid (Fin p →₀ ℕ)}
    (hτ : IsExtremalRay C τ) (hS : IsConeSemigroup C S) :
    rayMultiplicity C S τ = minRayPos C S τ ⟨hτ, hS⟩ := by
  rw [rayMultiplicity]; split_ifs with h'; exacts [rfl, (h' ⟨hτ, hS⟩).elim]

private lemma rayMultiplicity_spec_aux {C S τ : AddSubmonoid (Fin p →₀ ℕ)}
    (hτ : IsExtremalRay C τ) (hS : IsConeSemigroup C S) :
    ∃ k : ℕ, 0 < k ∧ k • rayGen hτ ∈ S ∧ rayMultiplicity C S τ = k • rayGen hτ ∧
      ∀ n : ℕ, 0 < n → n • rayGen hτ ∈ S → k ≤ n := by
  classical
  set k := Nat.find (exists_pos_nsmul_mem_of_isExtremalRay hτ hS)
  have hk := Nat.find_spec (exists_pos_nsmul_mem_of_isExtremalRay hτ hS)
  refine ⟨k, hk.1, hk.2, ?_, fun n hn0 hnS ↦ Nat.find_min' _ ⟨hn0, hnS⟩⟩
  rw [rayMultiplicity_eq_minRayPos hτ hS]; rfl

/-- The ray multiplicity `rayMultiplicity C S τ` belongs to `τ`. -/
theorem rayMultiplicity_mem_ray {C S τ : AddSubmonoid (Fin p →₀ ℕ)}
    (hτ : IsExtremalRay C τ) (hS : IsConeSemigroup C S) : rayMultiplicity C S τ ∈ τ := by
  obtain ⟨k, -, -, hEq, -⟩ := rayMultiplicity_spec_aux hτ hS
  exact hEq ▸ nsmul_mem (rayGen_mem_ray hτ) k

/-- The ray multiplicity `rayMultiplicity C S τ` belongs to `S`. -/
theorem rayMultiplicity_mem_semigroup {C S τ : AddSubmonoid (Fin p →₀ ℕ)}
    (hτ : IsExtremalRay C τ) (hS : IsConeSemigroup C S) : rayMultiplicity C S τ ∈ S := by
  obtain ⟨_, -, hkS, hEq, -⟩ := rayMultiplicity_spec_aux hτ hS; exact hEq ▸ hkS

/-- The ray multiplicity `rayMultiplicity C S τ` is nonzero. -/
theorem rayMultiplicity_ne_zero {C S τ : AddSubmonoid (Fin p →₀ ℕ)}
    (hτ : IsExtremalRay C τ) (hS : IsConeSemigroup C S) : rayMultiplicity C S τ ≠ 0 := by
  obtain ⟨k, hk0, -, hEq, -⟩ := rayMultiplicity_spec_aux hτ hS; rw [hEq]; intro h0
  obtain ⟨i, hi⟩ : ∃ i : Fin p, rayGen hτ i ≠ 0 := by
    by_contra! hall; exact rayGen_ne_zero hτ (Finsupp.ext hall)
  have hki : k * rayGen hτ i = 0 := by simpa using congrArg (fun v : Fin p →₀ ℕ ↦ v i) h0
  rcases mul_eq_zero.mp hki with rfl | hi0
  · exact hk0.ne' rfl
  · exact hi hi0

/-- `rayMultiplicity C S τ` is a positive natural multiple of `rayGen hτ`. -/
theorem rayMultiplicity_exists_pos_nsmul {C S τ : AddSubmonoid (Fin p →₀ ℕ)}
    (hτ : IsExtremalRay C τ) (hS : IsConeSemigroup C S) :
    ∃ k : ℕ, 0 < k ∧ rayMultiplicity C S τ = k • rayGen hτ := by
  obtain ⟨k, hk0, -, hEq, -⟩ := rayMultiplicity_spec_aux hτ hS; exact ⟨k, hk0, hEq⟩

/-- `rayMultiplicity C S τ` is the componentwise minimum element of `(τ ∩ S) \ {0}`. -/
theorem rayMultiplicity_le_of_mem {C S τ : AddSubmonoid (Fin p →₀ ℕ)}
    (hτ : IsExtremalRay C τ) (hS : IsConeSemigroup C S) {x : Fin p →₀ ℕ}
    (hxτ : x ∈ τ) (hxS : x ∈ S) (hx0 : x ≠ 0) : rayMultiplicity C S τ ≤ x := by
  obtain ⟨k, -, -, hEq, hkmin⟩ := rayMultiplicity_spec_aux hτ hS
  obtain ⟨n, rfl⟩ := (mem_ray_iff_exists_nsmul hτ).mp hxτ
  have hkn : k ≤ n := hkmin n (Nat.pos_of_ne_zero fun h0 ↦ hx0 (by simp [h0])) hxS
  rw [hEq]; exact fun i ↦ by simpa using Nat.mul_le_mul_right (rayGen hτ i) hkn

/-- Characterization of `rayMultiplicity C S τ` as the componentwise minimum of `(τ ∩ S) \ {0}`. -/
theorem rayMultiplicity_eq_iff {C S τ : AddSubmonoid (Fin p →₀ ℕ)}
    (hτ : IsExtremalRay C τ) (hS : IsConeSemigroup C S) {x : Fin p →₀ ℕ} :
    rayMultiplicity C S τ = x ↔
      x ∈ τ ∧ x ∈ S ∧ x ≠ 0 ∧ ∀ y ∈ τ, y ∈ S → y ≠ 0 → x ≤ y := by
  refine ⟨fun hx ↦ hx ▸ ⟨rayMultiplicity_mem_ray hτ hS, rayMultiplicity_mem_semigroup hτ hS,
    rayMultiplicity_ne_zero hτ hS, fun y hyτ hyS hy0 ↦ rayMultiplicity_le_of_mem hτ hS hyτ hyS hy0⟩,
    ?_⟩
  rintro ⟨hxτ, hxS, hx0, hmin⟩
  exact le_antisymm (rayMultiplicity_le_of_mem hτ hS hxτ hxS hx0)
    (hmin _ (rayMultiplicity_mem_ray hτ hS) (rayMultiplicity_mem_semigroup hτ hS)
      (rayMultiplicity_ne_zero hτ hS))

/-- Every ray multiplicity `rayMultiplicity C S τ` belongs to `msg S`. -/
theorem rayMultiplicity_mem_msg {C S τ : AddSubmonoid (Fin p →₀ ℕ)}
    (hτ : IsExtremalRay C τ) (hS : IsConeSemigroup C S) : rayMultiplicity C S τ ∈ msg S := by
  refine ⟨rayMultiplicity_mem_semigroup hτ hS, rayMultiplicity_ne_zero hτ hS,
    fun y hy z hz hsum ↦ ?_⟩
  by_contra! hne
  have hyτ : y ∈ τ :=
    (hτ.2.2 y (hS.le hy) z (hS.le hz) (hsum ▸ rayMultiplicity_mem_ray hτ hS)).1
  have hle := rayMultiplicity_le_of_mem hτ hS hyτ hy hne.1
  rw [hsum] at hle
  exact hne.2 (Finsupp.ext fun i ↦ by have hi := hle i; simp only [FunLike.coe_add,
    Pi.add_apply, FunLike.coe_zero, Pi.zero_apply] at hi ⊢; omega)

end MonomialInvariants

/-! ### Ordinary semigroups, `Δ(f)`, `Δ(C, f)`, and irreducibility genus criterion -/

section OrdinaryAndIrreducibility

variable {p : ℕ}

/-- The *ordinary submonoid* `S_c = {0} ∪ {x ∈ C | m.toSyn c ≤ m.toSyn x}` of `C` for `m`. -/
def ordinarySemigroup (C : AddSubmonoid (Fin p →₀ ℕ)) (m : MonomialOrder (Fin p))
    (c : Fin p →₀ ℕ) : AddSubmonoid (Fin p →₀ ℕ) where
  carrier := {x : Fin p →₀ ℕ | x = 0 ∨ (x ∈ C ∧ m.toSyn c ≤ m.toSyn x)}
  zero_mem' := Or.inl rfl
  add_mem' {a b} ha hb := by
    rcases ha with rfl | ⟨haC, ha_le⟩
    · simpa using hb
    · rcases hb with rfl | ⟨hbC, -⟩
      · simpa using Or.inr ⟨haC, ha_le⟩
      · exact Or.inr ⟨C.add_mem haC hbC, by
          rw [map_add]; exact le_add_of_le_of_nonneg ha_le (m.zero_le _)⟩

/-- Explicit carrier description of `ordinarySemigroup`. -/
theorem ordinarySemigroup_def (C : AddSubmonoid (Fin p →₀ ℕ)) (m : MonomialOrder (Fin p))
    (c : Fin p →₀ ℕ) : (ordinarySemigroup C m c : Set (Fin p →₀ ℕ)) =
      {x : Fin p →₀ ℕ | x = 0 ∨ (x ∈ C ∧ m.toSyn c ≤ m.toSyn x)} := by rfl

/-- Membership characterization for `ordinarySemigroup`. -/
@[simp]
theorem mem_ordinarySemigroup {C : AddSubmonoid (Fin p →₀ ℕ)} {m : MonomialOrder (Fin p)}
    {c x : Fin p →₀ ℕ} :
    x ∈ ordinarySemigroup C m c ↔ x = 0 ∨ (x ∈ C ∧ m.toSyn c ≤ m.toSyn x) := by rfl

/-- Every ordinary submonoid `ordinarySemigroup C m c` is contained in `C`. -/
theorem ordinarySemigroup_le (C : AddSubmonoid (Fin p →₀ ℕ)) (m : MonomialOrder (Fin p))
    (c : Fin p →₀ ℕ) : ordinarySemigroup C m c ≤ C := by
  rintro x (rfl | ⟨hxC, -⟩); exacts [C.zero_mem, hxC]

/-- The ordinary submonoid at `0` equals `C`. -/
@[simp]
theorem ordinarySemigroup_zero (C : AddSubmonoid (Fin p →₀ ℕ)) (m : MonomialOrder (Fin p)) :
    ordinarySemigroup C m 0 = C := by
  ext x; simp only [mem_ordinarySemigroup, map_zero, m.zero_le, and_true]
  exact ⟨fun hx ↦ hx.elim (fun h0 ↦ h0 ▸ C.zero_mem) id, fun hx ↦ Or.inr hx⟩

/-- For `c ∈ C` and `HasFiniteInitialSegments C m`, `ordinarySemigroup C m c` is a `C`-semigroup. -/
theorem isConeSemigroup_ordinarySemigroup {C : AddSubmonoid (Fin p →₀ ℕ)}
    {m : MonomialOrder (Fin p)} (hfin : HasFiniteInitialSegments C m) {c : Fin p →₀ ℕ}
    (hc : c ∈ C) : IsConeSemigroup C (ordinarySemigroup C m c) := by
  refine ⟨ordinarySemigroup_le C m c, (hfin.finite_initialSegment hc).subset fun x ⟨hxC, hxS⟩ ↦ ?_⟩
  rw [SetLike.mem_coe, mem_ordinarySemigroup, not_or, not_and, not_le] at hxS
  exact ⟨hxC, (hxS.2 hxC).le⟩

/-- For nonzero `c ∈ C`, the multiplicity of `ordinarySemigroup C m c` for `m` is `c`. -/
theorem multiplicity_ordinarySemigroup {C : AddSubmonoid (Fin p →₀ ℕ)}
    {m : MonomialOrder (Fin p)} {c : Fin p →₀ ℕ} (hc : c ∈ C) (hc0 : c ≠ 0) :
    multiplicity (ordinarySemigroup C m c) m = c := by
  have hne : ordinarySemigroup C m c ≠ ⊥ := fun hbot ↦
    hc0 (AddSubmonoid.mem_bot.mp (hbot ▸ Or.inr ⟨hc, le_rfl⟩))
  refine (multiplicity_eq_iff hne).mpr ⟨Or.inr ⟨hc, le_rfl⟩, hc0, fun y hy hy0 ↦ ?_⟩
  rcases hy with rfl | ⟨-, hy_le⟩
  · exact (hy0 rfl).elim
  · exact hy_le

private lemma frobenius_ordinarySemigroup_lt {C : AddSubmonoid (Fin p →₀ ℕ)}
    {m : MonomialOrder (Fin p)} {c : Fin p →₀ ℕ} (hF : HasFrobenius C (ordinarySemigroup C m c)) :
    m.toSyn (frobenius C (ordinarySemigroup C m c) m) < m.toSyn c := by
  have hfgap := frobenius_mem_gaps (m := m) hF
  by_contra! hle; exact hfgap.2 (Or.inr ⟨hfgap.1, hle⟩)

/-- Whenever `c ∈ C` and `ordinarySemigroup C m c` has a Frobenius element, its conductor is `c`. -/
theorem conductor_ordinarySemigroup {C : AddSubmonoid (Fin p →₀ ℕ)}
    {m : MonomialOrder (Fin p)} {c : Fin p →₀ ℕ} (hc : c ∈ C)
    (hF : HasFrobenius C (ordinarySemigroup C m c)) :
    conductor C (ordinarySemigroup C m c) m = c := by
  refine (conductor_eq_iff hF).mpr
    ⟨Or.inr ⟨hc, le_rfl⟩, frobenius_ordinarySemigroup_lt hF, fun x hxS hx_lt ↦ ?_⟩
  rcases hxS with rfl | ⟨-, hcx⟩
  · rw [map_zero] at hx_lt; exact (not_lt_of_ge (m.zero_le _) hx_lt).elim
  · exact hcx

/-- Whenever `ordinarySemigroup C m c` has a Frobenius element, its small elements equal `{0}`. -/
theorem smallElements_ordinarySemigroup {C : AddSubmonoid (Fin p →₀ ℕ)}
    {m : MonomialOrder (Fin p)} {c : Fin p →₀ ℕ}
    (hF : HasFrobenius C (ordinarySemigroup C m c)) :
    smallElements C (ordinarySemigroup C m c) m = {0} := by
  have hf_lt := frobenius_ordinarySemigroup_lt hF
  ext x; simp only [mem_smallElements, mem_ordinarySemigroup, Set.mem_singleton_iff]
  refine ⟨fun ⟨hxS, hx_lt⟩ ↦ ?_, fun hx0 ↦ ?_⟩
  · rcases hxS with rfl | ⟨-, hcx⟩
    · rfl
    · exact ((not_lt_of_ge hcx) (hx_lt.trans hf_lt)).elim
  · subst hx0; exact ⟨Or.inl rfl, by rw [map_zero]; exact zero_toSyn_lt (frobenius_ne_zero hF)⟩

/-- Whenever `ordinarySemigroup C m c` has a Frobenius element, `smallCount = 1`. -/
theorem smallCount_ordinarySemigroup {C : AddSubmonoid (Fin p →₀ ℕ)}
    {m : MonomialOrder (Fin p)} {c : Fin p →₀ ℕ}
    (hF : HasFrobenius C (ordinarySemigroup C m c)) :
    smallCount C (ordinarySemigroup C m c) m = 1 := by
  rw [smallCount_def, smallElements_ordinarySemigroup hF, Set.ncard_singleton]

/-- A `C`-semigroup `S` is *ordinary* for `m` if `S = ordinarySemigroup C m c` for some `c ∈ C`. -/
def IsOrdinaryConeSemigroup (C S : AddSubmonoid (Fin p →₀ ℕ))
    (m : MonomialOrder (Fin p)) : Prop :=
  IsConeSemigroup C S ∧ ∃ c ∈ C, S = ordinarySemigroup C m c

/-- Explicit unfolding of `IsOrdinaryConeSemigroup`. -/
theorem isOrdinaryConeSemigroup_def (C S : AddSubmonoid (Fin p →₀ ℕ))
    (m : MonomialOrder (Fin p)) : IsOrdinaryConeSemigroup C S m ↔
      IsConeSemigroup C S ∧ ∃ c ∈ C, S = ordinarySemigroup C m c := by rfl

/-- An ordinary `C`-semigroup is a `C`-semigroup. -/
theorem IsOrdinaryConeSemigroup.isConeSemigroup {C S : AddSubmonoid (Fin p →₀ ℕ)}
    {m : MonomialOrder (Fin p)} (h : IsOrdinaryConeSemigroup C S m) : IsConeSemigroup C S := h.1

/-- An ordinary `C`-semigroup equals `ordinarySemigroup C m c` for some `c ∈ C`. -/
theorem IsOrdinaryConeSemigroup.ordinarySemigroup {C S : AddSubmonoid (Fin p →₀ ℕ)}
    {m : MonomialOrder (Fin p)} (h : IsOrdinaryConeSemigroup C S m) :
    ∃ c ∈ C, S = ConeSemigroup.ordinarySemigroup C m c := h.2

/-- The ordinary submonoid `Δ(f) = {0} ∪ {x ∈ C | m.toSyn f < m.toSyn x}`. -/
def deltaOrdinary (C : AddSubmonoid (Fin p →₀ ℕ)) (m : MonomialOrder (Fin p))
    (f : Fin p →₀ ℕ) : AddSubmonoid (Fin p →₀ ℕ) where
  carrier := {x : Fin p →₀ ℕ | x = 0 ∨ (x ∈ C ∧ m.toSyn f < m.toSyn x)}
  zero_mem' := Or.inl rfl
  add_mem' {a b} ha hb := by
    rcases ha with rfl | ⟨haC, ha_lt⟩
    · simpa using hb
    · rcases hb with rfl | ⟨hbC, -⟩
      · simpa using Or.inr ⟨haC, ha_lt⟩
      · exact Or.inr ⟨C.add_mem haC hbC, by
          rw [map_add]; exact lt_add_of_lt_of_nonneg ha_lt (m.zero_le _)⟩

/-- Explicit carrier description of `deltaOrdinary`. -/
theorem deltaOrdinary_def (C : AddSubmonoid (Fin p →₀ ℕ)) (m : MonomialOrder (Fin p))
    (f : Fin p →₀ ℕ) : (deltaOrdinary C m f : Set (Fin p →₀ ℕ)) =
      {x : Fin p →₀ ℕ | x = 0 ∨ (x ∈ C ∧ m.toSyn f < m.toSyn x)} := by rfl

/-- Membership characterization for `deltaOrdinary`. -/
@[simp]
theorem mem_deltaOrdinary {C : AddSubmonoid (Fin p →₀ ℕ)} {m : MonomialOrder (Fin p)}
    {f x : Fin p →₀ ℕ} :
    x ∈ deltaOrdinary C m f ↔ x = 0 ∨ (x ∈ C ∧ m.toSyn f < m.toSyn x) := by rfl

/-- `deltaOrdinary C m f` is contained in `C`. -/
theorem deltaOrdinary_le (C : AddSubmonoid (Fin p →₀ ℕ)) (m : MonomialOrder (Fin p))
    (f : Fin p →₀ ℕ) : deltaOrdinary C m f ≤ C := by
  rintro x (rfl | ⟨hxC, -⟩); exacts [C.zero_mem, hxC]

/-- The gap set of `deltaOrdinary C m f` in `C` is `{x ∈ C | x ≠ 0 ∧ m.toSyn x ≤ m.toSyn f}`. -/
theorem gaps_deltaOrdinary (C : AddSubmonoid (Fin p →₀ ℕ)) (m : MonomialOrder (Fin p))
    (f : Fin p →₀ ℕ) :
    gaps C (deltaOrdinary C m f) =
      {x : Fin p →₀ ℕ | x ∈ C ∧ x ≠ 0 ∧ m.toSyn x ≤ m.toSyn f} := by
  ext x; simp only [mem_gaps, mem_deltaOrdinary, Set.mem_ofPred_eq, not_or, not_and, not_lt]
  exact ⟨fun ⟨hxC, hx0, hle⟩ ↦ ⟨hxC, hx0, hle hxC⟩, fun ⟨hxC, hx0, hle⟩ ↦ ⟨hxC, hx0, fun _ ↦ hle⟩⟩

/-- For `f ∈ C` and `HasFiniteInitialSegments C m`, `deltaOrdinary C m f` is a `C`-semigroup. -/
theorem isConeSemigroup_deltaOrdinary {C : AddSubmonoid (Fin p →₀ ℕ)} {m : MonomialOrder (Fin p)}
    (hfin : HasFiniteInitialSegments C m) {f : Fin p →₀ ℕ} (hf : f ∈ C) :
    IsConeSemigroup C (deltaOrdinary C m f) := by
  refine ⟨deltaOrdinary_le C m f, ?_⟩
  change (gaps C (deltaOrdinary C m f)).Finite
  rw [gaps_deltaOrdinary]; exact hfin.finite_nonzero_initialSegment hf

/-- For nonzero `f ∈ C`, `deltaOrdinary C m f` has a Frobenius element. -/
theorem hasFrobenius_deltaOrdinary {C : AddSubmonoid (Fin p →₀ ℕ)} {m : MonomialOrder (Fin p)}
    (hfin : HasFiniteInitialSegments C m) {f : Fin p →₀ ℕ} (hf : f ∈ C) (hf0 : f ≠ 0) :
    HasFrobenius C (deltaOrdinary C m f) :=
  ⟨isConeSemigroup_deltaOrdinary hfin hf, ⟨f, by rw [gaps_deltaOrdinary]; exact ⟨hf, hf0, le_rfl⟩⟩⟩

/-- For nonzero `f ∈ C`, the Frobenius element of `deltaOrdinary C m f` is `f`. -/
theorem frobenius_deltaOrdinary {C : AddSubmonoid (Fin p →₀ ℕ)} {m : MonomialOrder (Fin p)}
    (hfin : HasFiniteInitialSegments C m) {f : Fin p →₀ ℕ} (hf : f ∈ C) (hf0 : f ≠ 0) :
    frobenius C (deltaOrdinary C m f) m = f := by
  refine (frobenius_eq_iff (hasFrobenius_deltaOrdinary hfin hf hf0)).mpr ⟨?_, fun x hx ↦ ?_⟩
  · rw [gaps_deltaOrdinary]; exact ⟨hf, hf0, le_rfl⟩
  · rw [gaps_deltaOrdinary] at hx; exact hx.2.2

/-- For nonzero `f ∈ C`, the genus of `deltaOrdinary C m f` equals `frobeniusRank C m f`. -/
theorem genus_deltaOrdinary {C : AddSubmonoid (Fin p →₀ ℕ)} {m : MonomialOrder (Fin p)}
    (hfin : HasFiniteInitialSegments C m) {f : Fin p →₀ ℕ} (hf : f ∈ C) (hf0 : f ≠ 0) :
    genus C (deltaOrdinary C m f) = frobeniusRank C m f := by
  have hF := hasFrobenius_deltaOrdinary hfin hf hf0
  have hfr := frobenius_deltaOrdinary hfin hf hf0
  have hcnt := smallCount_sub_one_add_genus hfin hF
  have hsmall : smallElements C (deltaOrdinary C m f) m = {0} := by
    ext x; simp only [mem_smallElements, hfr, mem_deltaOrdinary, Set.mem_singleton_iff]
    refine ⟨fun ⟨hxS, hx_lt⟩ ↦ ?_, fun hx0 ↦ ?_⟩
    · rcases hxS with rfl | ⟨-, hfx⟩
      · rfl
      · exact (lt_asymm hx_lt hfx).elim
    · subst hx0; exact ⟨Or.inl rfl, by rw [map_zero]; exact zero_toSyn_lt hf0⟩
  rw [smallCount_def, hsmall, Set.ncard_singleton, hfr] at hcnt; simpa using hcnt

/-- For nonzero `f ∈ C`, `deltaOrdinary C m f` is an ordinary `C`-semigroup. -/
theorem isOrdinaryConeSemigroup_deltaOrdinary {C : AddSubmonoid (Fin p →₀ ℕ)}
    {m : MonomialOrder (Fin p)} (hfin : HasFiniteInitialSegments C m) {f : Fin p →₀ ℕ}
    (hf : f ∈ C) (hf0 : f ≠ 0) : IsOrdinaryConeSemigroup C (deltaOrdinary C m f) m := by
  have hS := isConeSemigroup_deltaOrdinary hfin hf
  have hne : deltaOrdinary C m f ≠ ⊥ := fun hbot ↦ by
    have h2f : 2 • f ∈ deltaOrdinary C m f := Or.inr ⟨nsmul_mem hf 2, by
      rw [two_nsmul, map_add]; exact lt_add_of_pos_right _ (zero_toSyn_lt hf0)⟩
    have h0 : 2 • f = 0 := AddSubmonoid.mem_bot.mp (hbot ▸ h2f)
    have hlt : m.toSyn f < m.toSyn (2 • f) := by
      rw [two_nsmul, map_add]; exact lt_add_of_pos_right _ (zero_toSyn_lt hf0)
    rw [h0, map_zero] at hlt; exact (not_lt_of_ge (m.zero_le _)) hlt
  set c := multiplicity (deltaOrdinary C m f) m
  have hc0 := multiplicity_ne_zero (m := m) hne
  have hc_prop : c ∈ C ∧ m.toSyn f < m.toSyn c := by
    rcases multiplicity_mem (m := m) hne with h0 | hprop
    · exact (hc0 h0).elim
    · exact hprop
  refine ⟨hS, c, hc_prop.1, ?_⟩
  ext x; simp only [mem_deltaOrdinary, mem_ordinarySemigroup]
  refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
  · rcases hx with rfl | ⟨hxC, hx_lt⟩
    · exact Or.inl rfl
    · have hx0 : x ≠ 0 := fun h0 ↦ by
        rw [h0, map_zero] at hx_lt; exact (not_lt_of_ge (m.zero_le _)) hx_lt
      exact Or.inr ⟨hxC, multiplicity_le_of_mem hne (Or.inr ⟨hxC, hx_lt⟩) hx0⟩
  · rcases hx with rfl | ⟨hxC, hcx⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨hxC, lt_of_lt_of_le hc_prop.2 hcx⟩

/-- The irreducible extremal submonoid `Δ(C, f)` associated to `f ∈ C \ {0}` and `m`. -/
def irreducibleDelta (C : AddSubmonoid (Fin p →₀ ℕ)) (m : MonomialOrder (Fin p))
    (f : Fin p →₀ ℕ) : AddSubmonoid (Fin p →₀ ℕ) where
  carrier := {x : Fin p →₀ ℕ |
    x = 0 ∨ (x ∈ C ∧ x ≠ f ∧ ¬ (coneLe C x f ∧ m.toSyn (2 • x) ≤ m.toSyn f))}
  zero_mem' := Or.inl rfl
  add_mem' {a b} ha hb := by
    rcases ha with rfl | ⟨haC, haf, ha_not⟩
    · simpa using hb
    · rcases hb with rfl | ⟨hbC, hbf, hb_not⟩
      · rw [add_zero]; exact Or.inr ⟨haC, haf, ha_not⟩
      · refine Or.inr ⟨C.add_mem haC hbC, ?_, ?_⟩
        · intro hab
          rcases le_total (m.toSyn a) (m.toSyn b) with hle | hle
          · apply ha_not; refine ⟨⟨b, hbC, hab⟩, ?_⟩
            rw [two_nsmul, map_add, ← hab, map_add]; exact add_le_add_right hle _
          · apply hb_not; refine ⟨⟨a, haC, by rw [add_comm, hab]⟩, ?_⟩
            rw [two_nsmul, map_add, ← hab, map_add]; exact add_le_add_left hle _
        · rintro ⟨hcab, h2ab⟩
          apply ha_not; refine ⟨coneLe_trans ⟨b, hbC, rfl⟩ hcab, le_trans ?_ h2ab⟩
          simp only [two_nsmul, add_add_add_comm, map_add]
          exact le_add_of_le_of_nonneg le_rfl (m.zero_le _)

/-- Explicit carrier description of `irreducibleDelta`. -/
theorem irreducibleDelta_def (C : AddSubmonoid (Fin p →₀ ℕ)) (m : MonomialOrder (Fin p))
    (f : Fin p →₀ ℕ) : (irreducibleDelta C m f : Set (Fin p →₀ ℕ)) = {x : Fin p →₀ ℕ |
      x = 0 ∨ (x ∈ C ∧ x ≠ f ∧ ¬ (coneLe C x f ∧ m.toSyn (2 • x) ≤ m.toSyn f))} := by rfl

/-- Membership characterization for `irreducibleDelta`. -/
@[simp]
theorem mem_irreducibleDelta {C : AddSubmonoid (Fin p →₀ ℕ)} {m : MonomialOrder (Fin p)}
    {f x : Fin p →₀ ℕ} : x ∈ irreducibleDelta C m f ↔
      x = 0 ∨ (x ∈ C ∧ x ≠ f ∧ ¬ (coneLe C x f ∧ m.toSyn (2 • x) ≤ m.toSyn f)) := by rfl

/-- Membership characterization for `irreducibleDelta` when `f ≠ 0`. -/
theorem mem_irreducibleDelta_of_ne_zero {C : AddSubmonoid (Fin p →₀ ℕ)}
    {m : MonomialOrder (Fin p)} {f x : Fin p →₀ ℕ} (hf0 : f ≠ 0) :
    x ∈ irreducibleDelta C m f ↔
      x ∈ C ∧ x ≠ f ∧ ¬ (x ≠ 0 ∧ coneLe C x f ∧ m.toSyn (2 • x) ≤ m.toSyn f) := by
  rw [mem_irreducibleDelta]
  by_cases hx0 : x = 0
  · subst hx0; simp [C.zero_mem, hf0.symm]
  · simp [hx0]

/-- `irreducibleDelta C m f` is contained in `C`. -/
theorem irreducibleDelta_le (C : AddSubmonoid (Fin p →₀ ℕ)) (m : MonomialOrder (Fin p))
    (f : Fin p →₀ ℕ) : irreducibleDelta C m f ≤ C := by
  rintro x (rfl | ⟨hxC, -⟩); exacts [C.zero_mem, hxC]

/-- Explicit description of `gaps C (irreducibleDelta C m f)` when `f ≠ 0`. -/
theorem gaps_irreducibleDelta {C : AddSubmonoid (Fin p →₀ ℕ)} {m : MonomialOrder (Fin p)}
    {f : Fin p →₀ ℕ} (hf0 : f ≠ 0) :
    gaps C (irreducibleDelta C m f) = {x : Fin p →₀ ℕ |
      x ∈ C ∧ (x = f ∨ (x ≠ 0 ∧ coneLe C x f ∧ m.toSyn (2 • x) ≤ m.toSyn f))} := by
  ext x; simp only [mem_gaps, mem_irreducibleDelta_of_ne_zero hf0, Set.mem_ofPred_eq]; tauto

/-- When `f ∈ C` and `f ≠ 0`, every gap of `irreducibleDelta C m f` lies in `coneBox C f`. -/
theorem gaps_irreducibleDelta_subset_coneBox {C : AddSubmonoid (Fin p →₀ ℕ)}
    {m : MonomialOrder (Fin p)} {f : Fin p →₀ ℕ} (hf : f ∈ C) (hf0 : f ≠ 0) :
    gaps C (irreducibleDelta C m f) ⊆ coneBox C f := by
  intro x hx; rw [gaps_irreducibleDelta hf0] at hx
  rcases hx.2 with rfl | ⟨-, hcone, -⟩
  · exact self_mem_coneBox hf
  · exact ⟨hx.1, hcone⟩

/-- For nonzero `f ∈ C`, `irreducibleDelta C m f` is a `C`-semigroup. -/
theorem isConeSemigroup_irreducibleDelta {C : AddSubmonoid (Fin p →₀ ℕ)}
    {m : MonomialOrder (Fin p)} {f : Fin p →₀ ℕ} (hf : f ∈ C) (hf0 : f ≠ 0) :
    IsConeSemigroup C (irreducibleDelta C m f) := by
  refine ⟨irreducibleDelta_le C m f, ?_⟩
  change (gaps C (irreducibleDelta C m f)).Finite
  exact (finite_coneBox C f).subset (gaps_irreducibleDelta_subset_coneBox hf hf0)

/-- For nonzero `f ∈ C`, `irreducibleDelta C m f` has a Frobenius element. -/
theorem hasFrobenius_irreducibleDelta {C : AddSubmonoid (Fin p →₀ ℕ)}
    {m : MonomialOrder (Fin p)} {f : Fin p →₀ ℕ} (hf : f ∈ C) (hf0 : f ≠ 0) :
    HasFrobenius C (irreducibleDelta C m f) :=
  ⟨isConeSemigroup_irreducibleDelta hf hf0,
    ⟨f, by rw [gaps_irreducibleDelta hf0]; exact ⟨hf, Or.inl rfl⟩⟩⟩

/-- For nonzero `f ∈ C`, the Frobenius element of `irreducibleDelta C m f` is `f`. -/
theorem frobenius_irreducibleDelta {C : AddSubmonoid (Fin p →₀ ℕ)}
    {m : MonomialOrder (Fin p)} {f : Fin p →₀ ℕ} (hf : f ∈ C) (hf0 : f ≠ 0) :
    frobenius C (irreducibleDelta C m f) m = f := by
  refine (frobenius_eq_iff (hasFrobenius_irreducibleDelta hf hf0)).mpr ⟨?_, fun x hx ↦ ?_⟩
  · rw [gaps_irreducibleDelta hf0]; exact ⟨hf, Or.inl rfl⟩
  · exact coneLe_imp_toSyn_le m (gaps_irreducibleDelta_subset_coneBox hf hf0 hx).2

private lemma sub_sub_of_mem_coneBox {C : AddSubmonoid (Fin p →₀ ℕ)} {f x : Fin p →₀ ℕ}
    (hx : x ∈ coneBox C f) : f - (f - x) = x :=
  Finsupp.ext fun i ↦ by
    have hi := coneLe_imp_le hx.2 i; simp only [Finsupp.tsub_apply]; omega

private lemma coneBox_sdiff_maps_and_inj {C S : AddSubmonoid (Fin p →₀ ℕ)} {f : Fin p →₀ ℕ}
    (hf : f ∈ gaps C S) :
    Set.MapsTo (fun x ↦ f - x) (coneBox C f ∩ S) (coneBox C f \ S) ∧
      Set.InjOn (fun x ↦ f - x) (coneBox C f) := by
  refine ⟨fun x ⟨hxB, hxS⟩ ↦ ⟨sub_mem_coneBox hxB, fun hsubS ↦
    hf.2 (add_sub_of_mem_coneBox hxB ▸ S.add_mem hxS hsubS)⟩, fun x hxB y hyB hxy ↦ ?_⟩
  exact Finsupp.ext fun i ↦ by
    have hi : f i - x i = f i - y i := by
      simpa [Finsupp.tsub_apply] using congrArg (fun v : Fin p →₀ ℕ ↦ v i) hxy
    have := coneLe_imp_le hxB.2 i; have := coneLe_imp_le hyB.2 i; omega

private lemma genus_eq_ceil_half_coneBox_of_sub_mem {C S : AddSubmonoid (Fin p →₀ ℕ)}
    (hS : IsConeSemigroup C S) {f : Fin p →₀ ℕ} (hf : f ∈ gaps C S)
    (hsub : gaps C S ⊆ coneBox C f) (hsubS : ∀ x ∈ gaps C S, 2 • x ≠ f → f - x ∈ S) :
    genus C S = ((coneBox C f).ncard + 1) / 2 := by
  have hBfin := finite_coneBox C f
  have hpart := Set.ncard_inter_add_ncard_sdiff_eq_ncard (coneBox C f) (S : Set (Fin p →₀ ℕ)) hBfin
  have ⟨hmaps, hinj⟩ := coneBox_sdiff_maps_and_inj hf
  have ha_le_b : (coneBox C f ∩ S).ncard ≤ (coneBox C f \ S).ncard :=
    Set.ncard_le_ncard_of_injOn (fun x ↦ f - x) hmaps (hinj.mono Set.inter_subset_left) hBfin.sdiff
  have hG_eq : gaps C S = coneBox C f \ S :=
    Set.Subset.antisymm (fun _ hx ↦ ⟨hsub hx, hx.2⟩) (fun _ hx ↦ ⟨hx.1.1, hx.2⟩)
  set D : Set (Fin p →₀ ℕ) := {x : Fin p →₀ ℕ | x ∈ coneBox C f ∧ 2 • x = f}
  have hmaps_S : Set.MapsTo (fun x ↦ f - x) (gaps C S \ D) (coneBox C f ∩ S) := fun x ⟨hxG, hxD⟩ ↦
    ⟨sub_mem_coneBox (hsub hxG), hsubS x hxG (fun h2 ↦ hxD ⟨hsub hxG, h2⟩)⟩
  have hDiff_le : (gaps C S \ D).ncard ≤ (coneBox C f ∩ S).ncard :=
    Set.ncard_le_ncard_of_injOn (fun x ↦ f - x) hmaps_S (hinj.mono fun _ hx ↦ hsub hx.1)
      (hBfin.inter_of_left _)
  have hD_le : (gaps C S ∩ D).ncard ≤ 1 :=
    (Set.ncard_le_one (hS.finite_gaps.inter_of_left D)).mpr fun a ha b hb ↦ Finsupp.ext fun i ↦ by
      have ha2 : 2 * a i = f i := by
        simpa using congrArg (fun v : Fin p →₀ ℕ ↦ v i) ha.2.2
      have hb2 : 2 * b i = f i := by
        simpa using congrArg (fun v : Fin p →₀ ℕ ↦ v i) hb.2.2
      omega
  have hsplit := Set.ncard_inter_add_ncard_sdiff_eq_ncard (gaps C S) D hS.finite_gaps
  rw [hG_eq] at hsplit hDiff_le hD_le
  rw [genus_def, hG_eq]
  omega

/-- For nonzero `f ∈ C`, the genus of `irreducibleDelta C m f` equals
`((coneBox C f).ncard + 1) / 2`. -/
theorem genus_irreducibleDelta {C : AddSubmonoid (Fin p →₀ ℕ)}
    {m : MonomialOrder (Fin p)} {f : Fin p →₀ ℕ} (hf : f ∈ C) (hf0 : f ≠ 0) :
    genus C (irreducibleDelta C m f) = ((coneBox C f).ncard + 1) / 2 := by
  refine genus_eq_ceil_half_coneBox_of_sub_mem (isConeSemigroup_irreducibleDelta hf hf0)
    (by rw [gaps_irreducibleDelta hf0]; exact ⟨hf, Or.inl rfl⟩)
    (gaps_irreducibleDelta_subset_coneBox hf hf0) fun x hxG hx2 ↦ ?_
  have hxB := gaps_irreducibleDelta_subset_coneBox hf hf0 hxG
  rw [mem_irreducibleDelta_of_ne_zero hf0]
  have hx0 : x ≠ 0 := fun h0 ↦ zero_notMem_gaps C _ (h0 ▸ hxG)
  refine ⟨(sub_mem_coneBox hxB).1, ?_, ?_⟩
  · intro hfx_eq
    exact hx0 (Finsupp.ext fun i ↦ by
      have hsum : x i + (f i - x i) = f i := by
        simpa using congrArg (fun v : Fin p →₀ ℕ ↦ v i) (add_sub_of_mem_coneBox hxB)
      have hfx_i : f i - x i = f i := by
        simpa using congrArg (fun v : Fin p →₀ ℕ ↦ v i) hfx_eq
      simp only [FunLike.coe_zero, Pi.zero_apply]; omega)
  · rintro ⟨hfx0, -, h2fx⟩
    rw [gaps_irreducibleDelta hf0] at hxG
    rcases hxG.2 with rfl | ⟨-, -, h2x⟩
    · exact hfx0 (by simp)
    · have hlt : m.toSyn (2 • x) < m.toSyn f :=
        lt_of_le_of_ne h2x (mt m.toSyn.injective.eq_iff.mp hx2)
      have hsum_syn : m.toSyn (2 • x) + m.toSyn (2 • (f - x)) = m.toSyn f + m.toSyn f := by
        rw [← map_add, ← smul_add, add_sub_of_mem_coneBox hxB, two_nsmul, map_add]
      exact lt_irrefl _ (hsum_syn ▸ add_lt_add_of_lt_of_le hlt h2fx)

private lemma gaps_subset_coneBox_of_specialGaps_eq_singleton
    {C S : AddSubmonoid (Fin p →₀ ℕ)} (hS : IsConeSemigroup C S) {f : Fin p →₀ ℕ}
    (hSG : specialGaps C S = {f}) : gaps C S ⊆ coneBox C f := by
  classical
  intro h hh; by_contra hnot
  set T : Set (Fin p →₀ ℕ) := {x : Fin p →₀ ℕ | x ∈ gaps C S ∧ ¬ coneLe C x f}
  have hTfin : T.Finite := hS.finite_gaps.subset fun _ hx ↦ hx.1
  have hTne : hTfin.toFinset.Nonempty :=
    ⟨h, hTfin.mem_toFinset.mpr ⟨hh, fun hcone ↦ hnot ⟨hh.1, hcone⟩⟩⟩
  obtain ⟨x, hxF, hxmax⟩ := Finset.exists_max_image hTfin.toFinset Finsupp.degree hTne
  obtain ⟨hx_gaps, hx_not⟩ := hTfin.mem_toFinset.mp hxF
  have hx0 : x ≠ 0 := fun h0 ↦ zero_notMem_gaps C S (h0 ▸ hx_gaps)
  have hx_deg : 0 < x.degree :=
    Nat.pos_of_ne_zero (mt (Finsupp.degree_eq_zero_iff x).mp hx0)
  have h2xS : 2 • x ∈ S := by
    by_contra h2x_not
    have h2x_notCone : ¬ coneLe C (2 • x) f := fun hcone ↦
      hx_not (coneLe_trans ⟨x, hx_gaps.1, (two_nsmul x).symm⟩ hcone)
    have hle := hxmax (2 • x)
      (hTfin.mem_toFinset.mpr ⟨⟨nsmul_mem hx_gaps.1 2, h2x_not⟩, h2x_notCone⟩)
    rw [two_nsmul, map_add] at hle; omega
  have hxsS : ∀ s ∈ S, s ≠ 0 → x + s ∈ S := fun s hs hs0 ↦ by
    by_contra hxs_not
    have hxs_notCone : ¬ coneLe C (x + s) f := fun hcone ↦
      hx_not (coneLe_trans ⟨s, hS.le hs, rfl⟩ hcone)
    have hle := hxmax (x + s)
      (hTfin.mem_toFinset.mpr ⟨⟨C.add_mem hx_gaps.1 (hS.le hs), hxs_not⟩, hxs_notCone⟩)
    have hs_deg : 0 < s.degree := Nat.pos_of_ne_zero (mt (Finsupp.degree_eq_zero_iff s).mp hs0)
    rw [map_add] at hle; omega
  have hxSG : x ∈ specialGaps C S := ⟨hx_gaps, h2xS, hxsS⟩
  rw [hSG, Set.mem_singleton_iff] at hxSG
  exact hx_not (hxSG ▸ coneLe_refl C f)

private lemma sub_mem_semigroup_of_specialGaps_eq_singleton
    {C S : AddSubmonoid (Fin p →₀ ℕ)} {m : MonomialOrder (Fin p)}
    (hF : HasFrobenius C S) (hSG : specialGaps C S = {frobenius C S m})
    (hsub : gaps C S ⊆ coneBox C (frobenius C S m)) :
    ∀ h ∈ gaps C S, 2 • h ≠ frobenius C S m → frobenius C S m - h ∈ S := by
  classical
  set f := frobenius C S m
  by_contra! hex
  set U : Set (Fin p →₀ ℕ) := {h : Fin p →₀ ℕ | h ∈ gaps C S ∧ 2 • h ≠ f ∧ f - h ∈ gaps C S}
  have hUfin : U.Finite := hF.1.finite_gaps.subset fun _ hx ↦ hx.1
  have hUne : hUfin.toFinset.Nonempty := by
    obtain ⟨h, hhG, hh2, hhS⟩ := hex
    exact ⟨h, hUfin.mem_toFinset.mpr ⟨hhG, hh2, (sub_mem_coneBox (hsub hhG)).1, hhS⟩⟩
  obtain ⟨h, hhF, hhmax⟩ := Finset.exists_max_image hUfin.toFinset m.toSyn hUne
  obtain ⟨hhG, hh2, hfhG⟩ := hUfin.mem_toFinset.mp hhF
  have hhB : h ∈ coneBox C f := hsub hhG
  have hhf : h ≠ f := fun heq ↦ zero_notMem_gaps C S (by simp [heq] at hfhG)
  have h2fh : 2 • (f - h) ≠ f := fun h2eq ↦ hh2 (by
    rw [two_nsmul] at h2eq
    have hsum : (f - h) + (f - h) = h + (f - h) :=
      h2eq.trans (add_sub_of_mem_coneBox hhB).symm
    have heq := add_right_cancel hsum
    rw [two_nsmul, ← heq]; exact h2eq)
  have hfhU : f - h ∈ hUfin.toFinset :=
    hUfin.mem_toFinset.mpr ⟨hfhG, h2fh, (sub_sub_of_mem_coneBox hhB).symm ▸ hhG⟩
  have hfh_ne : f - h ≠ h := fun heq ↦ hh2 (by
    rw [two_nsmul]; nth_rw 2 [← heq]; exact add_sub_of_mem_coneBox hhB)
  have hfh_lt : m.toSyn (f - h) < m.toSyn h :=
    lt_of_le_of_ne (hhmax (f - h) hfhU) (mt m.toSyn.injective.eq_iff.mp hfh_ne)
  have hf_lt_2h : m.toSyn f < m.toSyn (2 • h) := by
    have hsum : f = (f - h) + h := by rw [add_comm, add_sub_of_mem_coneBox hhB]
    rw [hsum, two_nsmul, map_add, map_add]
    exact add_lt_add_left hfh_lt _
  have h2hS : 2 • h ∈ S := mem_of_frobenius_lt (m := m) hF (nsmul_mem hhG.1 2) hf_lt_2h
  have hhsS : ∀ s ∈ S, s ≠ 0 → h + s ∈ S := fun s hs hs0 ↦ by
    by_contra hhs_not
    have hhsG : h + s ∈ gaps C S := ⟨C.add_mem hhG.1 (hF.1.le hs), hhs_not⟩
    have hhsB : h + s ∈ coneBox C f := hsub hhsG
    have h2hs : 2 • (h + s) ≠ f := fun h2eq ↦ by
      have h2s0 : 2 • s ≠ 0 := fun h0 ↦ hs0 (Finsupp.ext fun i ↦ by
        have := congrArg (fun v : Fin p →₀ ℕ ↦ v i) h0
        simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, FunLike.coe_zero,
          Pi.zero_apply] at this ⊢; omega)
      have hlt : m.toSyn f < m.toSyn (2 • (h + s)) := by
        refine lt_trans hf_lt_2h ?_
        rw [smul_add, map_add]; exact lt_add_of_pos_right _ (zero_toSyn_lt h2s0)
      exact (ne_of_lt hlt) (congrArg m.toSyn h2eq.symm)
    have hfhs_notS : f - (h + s) ∉ S := fun hmem ↦ by
      have hsum : s + (f - (h + s)) = f - h := by
        have h1 := add_sub_of_mem_coneBox hhsB
        rw [add_assoc] at h1
        exact add_left_cancel (h1.trans (add_sub_of_mem_coneBox hhB).symm)
      exact hfhG.2 (hsum ▸ S.add_mem hs hmem)
    have hle := hhmax (h + s)
      (hUfin.mem_toFinset.mpr ⟨hhsG, h2hs, (sub_mem_coneBox hhsB).1, hfhs_notS⟩)
    exact (not_lt_of_ge hle) (by rw [map_add]; exact lt_add_of_pos_right _ (zero_toSyn_lt hs0))
  have hhSG : h ∈ specialGaps C S := ⟨hhG, h2hS, hhsS⟩
  rw [hSG, Set.mem_singleton_iff] at hhSG
  exact hhf hhSG

/-- Characterization of irreducibility for any proper `C`-semigroup `S` with Frobenius `f`:
`IsIrreducibleConeSemigroup C S ↔ genus C S = ((coneBox C f).ncard + 1) / 2`. -/
theorem isIrreducibleConeSemigroup_iff_genus_eq_ceil_half_coneBox
    {C S : AddSubmonoid (Fin p →₀ ℕ)} (m : MonomialOrder (Fin p)) (hF : HasFrobenius C S) :
    IsIrreducibleConeSemigroup C S ↔
      genus C S = ((coneBox C (frobenius C S m)).ncard + 1) / 2 := by
  have hS := hF.1; have hSC : S < C := (hasFrobenius_iff_lt.mp hF).2
  set f := frobenius C S m
  have hf_notS : f ∉ S := (frobenius_mem_gaps (m := m) hF).2
  have hf_SG := frobenius_mem_specialGaps (m := m) hF
  have hBfin := finite_coneBox C f
  have hpart := Set.ncard_inter_add_ncard_sdiff_eq_ncard (coneBox C f) (S : Set (Fin p →₀ ℕ)) hBfin
  have ⟨hmaps, hinj⟩ := coneBox_sdiff_maps_and_inj (frobenius_mem_gaps (m := m) hF)
  have ha_le_b : (coneBox C f ∩ S).ncard ≤ (coneBox C f \ S).ncard :=
    Set.ncard_le_ncard_of_injOn (fun x ↦ f - x) hmaps (hinj.mono Set.inter_subset_left) hBfin.sdiff
  have hb_le_g : (coneBox C f \ S).ncard ≤ genus C S :=
    genus_def C S ▸ Set.ncard_le_ncard (fun _ ⟨hxB, hxS⟩ ↦ ⟨hxB.1, hxS⟩) hS.finite_gaps
  rw [isIrreducibleConeSemigroup_iff_ncard_specialGaps_eq_one hS hSC]
  constructor
  · intro hcard
    obtain ⟨w, hw⟩ := Set.ncard_eq_one.mp hcard
    have hfw : f = w := Set.mem_singleton_iff.mp (hw ▸ hf_SG)
    have hSG : specialGaps C S = {f} := hfw ▸ hw
    have hsub := gaps_subset_coneBox_of_specialGaps_eq_singleton hS hSG
    exact genus_eq_ceil_half_coneBox_of_sub_mem hS (frobenius_mem_gaps (m := m) hF) hsub
      (sub_mem_semigroup_of_specialGaps_eq_singleton hF hSG hsub)
  · intro hgen
    have hb_eq_g : (coneBox C f \ S).ncard = genus C S := by omega
    have hb_le_a1 : (coneBox C f \ S).ncard ≤ (coneBox C f ∩ S).ncard + 1 := by omega
    have hsub_G : coneBox C f \ S ⊆ gaps C S := fun _ hx ↦ ⟨hx.1.1, hx.2⟩
    have hG_eq : gaps C S = coneBox C f \ S :=
      (Set.eq_of_subset_of_ncard_le hsub_G (genus_def C S ▸ hb_eq_g.ge) hS.finite_gaps).symm
    set I : Set (Fin p →₀ ℕ) := (fun x ↦ f - x) '' (coneBox C f ∩ S)
    have hI_sub : I ⊆ gaps C S := by
      rintro y ⟨x, hx, rfl⟩; have hy := hmaps hx; exact ⟨hy.1.1, hy.2⟩
    have hI_card : I.ncard = (coneBox C f ∩ S).ncard :=
      (hinj.mono Set.inter_subset_left).ncard_image
    have hSG_eq : specialGaps C S = {f} := by
      refine Set.eq_singleton_iff_unique_mem.mpr ⟨hf_SG, fun x hxSG ↦ ?_⟩
      by_contra hxf
      have hxG := hxSG.1
      have hxB : x ∈ coneBox C f := (hG_eq ▸ hxG).1
      have hx_notI : x ∉ I := by
        rintro ⟨y, hy, hyx⟩
        have hsum : x + y = f := by rw [← hyx, add_comm, add_sub_of_mem_coneBox hy.1]
        have hy0 : y ≠ 0 := fun h0 ↦ hxf (by simpa [h0] using hsum)
        exact hf_notS (hsum ▸ hxSG.2.2 y hy.2 hy0)
      have hx2 : 2 • x ≠ f := fun h2 ↦ hf_notS (h2 ▸ hxSG.2.1)
      set y := f - x
      have hyB := sub_mem_coneBox hxB
      have hyx : y ≠ x := fun heq ↦ hx2 (by
        rw [two_nsmul]; nth_rw 2 [← heq]; exact add_sub_of_mem_coneBox hxB)
      have hyG : y ∈ gaps C S :=
        ⟨hyB.1, fun hyS ↦ hx_notI ⟨y, ⟨hyB, hyS⟩, sub_sub_of_mem_coneBox hxB⟩⟩
      have hy_notI : y ∉ I := by
        rintro ⟨z, hz, hzy⟩
        have hxz : x = z := by
          have := congrArg (fun v ↦ f - v) hzy
          simpa [y, sub_sub_of_mem_coneBox hxB, sub_sub_of_mem_coneBox hz.1] using this.symm
        exact hxG.2 (hxz ▸ hz.2)
      have hpair : ({x, y} : Set (Fin p →₀ ℕ)) ⊆ gaps C S \ I := by
        rintro z (rfl | rfl)
        · exact ⟨hxG, hx_notI⟩
        · exact ⟨hyG, hy_notI⟩
      have h2_le : 2 ≤ (gaps C S \ I).ncard := by
        rw [← Set.ncard_pair hyx.symm]; exact Set.ncard_le_ncard hpair hS.finite_gaps.sdiff
      have hsplit := Set.ncard_sdiff_add_ncard_of_subset hI_sub hS.finite_gaps
      rw [hI_card, ← genus_def] at hsplit; omega
    rw [hSG_eq, Set.ncard_singleton]

/-- For nonzero `f ∈ C`, `irreducibleDelta C m f` is an irreducible `C`-semigroup. -/
theorem isIrreducibleConeSemigroup_irreducibleDelta {C : AddSubmonoid (Fin p →₀ ℕ)}
    {m : MonomialOrder (Fin p)} {f : Fin p →₀ ℕ} (hf : f ∈ C) (hf0 : f ≠ 0) :
    IsIrreducibleConeSemigroup C (irreducibleDelta C m f) := by
  have hF := hasFrobenius_irreducibleDelta (C := C) (m := m) hf hf0
  rw [isIrreducibleConeSemigroup_iff_genus_eq_ceil_half_coneBox m hF,
    frobenius_irreducibleDelta hf hf0, genus_irreducibleDelta hf hf0]

end OrdinaryAndIrreducibility

/-! ### `degLex` specialization in arbitrary dimension and dimension `2` -/

section DegLexSpecialization

variable {p : ℕ}

/-- Every submonoid `C ⊆ Fin p →₀ ℕ` has finite initial segments with respect to `degLex`. -/
theorem hasFiniteInitialSegments_degLex (C : AddSubmonoid (Fin p →₀ ℕ)) :
    HasFiniteInitialSegments C (MonomialOrder.degLex (σ := Fin p)) := by
  intro f _
  refine (Finsupp.finite_of_degree_le (σ := Fin p) f.degree).subset fun x hx ↦ ?_
  exact Finsupp.DegLex.monotone_degree ((MonomialOrder.degLex_le_iff).mp hx.2)

/-- The uniform vector `fun _ ↦ 1` is a primary weight for `degLex` on `Fin p →₀ ℕ`. -/
theorem isPrimaryWeight_degLex (p : ℕ) :
    IsPrimaryWeight (MonomialOrder.degLex (σ := Fin p)) (fun _ ↦ 1) := by
  refine ⟨fun _ ↦ one_pos, fun x y hlt ↦ ?_⟩
  rw [primaryWeight_eq_degree_of_ones, primaryWeight_eq_degree_of_ones, Nat.cast_lt] at hlt
  rw [MonomialOrder.degLex_lt_iff, Finsupp.DegLex.lt_iff, ofDegLex_toDegLex, ofDegLex_toDegLex]
  exact Or.inl hlt

/-- Explicit characterization of strict `degLex` inequality on `Fin 2 →₀ ℕ` via `vec2`. -/
theorem degLex_vec2_lt_iff (a₁ a₂ b₁ b₂ : ℕ) :
    (MonomialOrder.degLex (σ := Fin 2)).toSyn (vec2 a₁ a₂) <
        (MonomialOrder.degLex (σ := Fin 2)).toSyn (vec2 b₁ b₂) ↔
      a₁ + a₂ < b₁ + b₂ ∨ (a₁ + a₂ = b₁ + b₂ ∧ a₁ < b₁) := by
  rw [MonomialOrder.degLex_lt_iff, Finsupp.DegLex.lt_iff, ofDegLex_toDegLex, ofDegLex_toDegLex,
    degree_vec2, degree_vec2, Finsupp.Lex.lt_iff]
  refine or_congr_right (and_congr_right fun hdeg ↦ ⟨?_, fun h0 ↦
    ⟨0, fun j hj ↦ (Fin.not_lt_zero j hj).elim, by simpa using h0⟩⟩)
  rintro ⟨i, hi_eq, hi_lt⟩
  fin_cases i
  · simpa using hi_lt
  · have h0 : a₁ = b₁ := by simpa using hi_eq 0 (by decide)
    have h1 : a₂ < b₂ := by simpa using hi_lt
    omega

/-- Explicit characterization of non-strict `degLex` inequality on `Fin 2 →₀ ℕ` via `vec2`. -/
theorem degLex_vec2_le_iff (a₁ a₂ b₁ b₂ : ℕ) :
    (MonomialOrder.degLex (σ := Fin 2)).toSyn (vec2 a₁ a₂) ≤
        (MonomialOrder.degLex (σ := Fin 2)).toSyn (vec2 b₁ b₂) ↔
      a₁ + a₂ < b₁ + b₂ ∨ (a₁ + a₂ = b₁ + b₂ ∧ a₁ ≤ b₁) := by
  rw [le_iff_lt_or_eq, degLex_vec2_lt_iff,
    (MonomialOrder.degLex (σ := Fin 2)).toSyn.injective.eq_iff, vec2_inj]
  omega

private lemma finite_pair_sum_le (M : ℕ) : ({q : ℕ × ℕ | q.1 + q.2 ≤ M}).Finite :=
  (Set.finite_Iic M |>.prod (Set.finite_Iic M)).subset fun _ h ↦
    ⟨Nat.le_of_add_right_le h, Nat.le_of_add_left_le h⟩

private lemma ncard_pair_sum_eq_and_lt (d a : ℕ) (ha : a ≤ d + 1) :
    ({q : ℕ × ℕ | q.1 + q.2 = d ∧ q.1 < a}).ncard = a := by
  let f : ℕ → ℕ × ℕ := fun u ↦ (u, d - u)
  have himg : f '' (Finset.range a : Set ℕ) = {q : ℕ × ℕ | q.1 + q.2 = d ∧ q.1 < a} := by
    ext ⟨u, v⟩
    simp only [f, Set.mem_image, Finset.mem_coe, Finset.mem_range, Set.mem_ofPred_eq,
      Prod.mk.injEq]
    exact ⟨fun ⟨w, hw, hw1, hw2⟩ ↦ by omega, fun ⟨hsum, hu⟩ ↦ ⟨u, hu, rfl, by omega⟩⟩
  rw [← himg, Set.ncard_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).1),
    Set.ncard_coe_finset, Finset.card_range]

private lemma ncard_pair_sum_lt (d : ℕ) :
    ({p : ℕ × ℕ | p.1 + p.2 < d}).ncard = d * (d + 1) / 2 := by
  induction d with
  | zero => simp
  | succ d ih =>
    have hsplit : {p : ℕ × ℕ | p.1 + p.2 < d + 1} =
        {p : ℕ × ℕ | p.1 + p.2 < d} ∪ {p : ℕ × ℕ | p.1 + p.2 = d} := by
      ext p; simp only [Set.mem_ofPred_eq, Set.mem_union]; omega
    have hdisj : Disjoint {p : ℕ × ℕ | p.1 + p.2 < d} {p : ℕ × ℕ | p.1 + p.2 = d} :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ by simp only [Set.mem_ofPred_eq] at h1 h2; omega
    have hfin1 : ({p : ℕ × ℕ | p.1 + p.2 < d}).Finite :=
      (finite_pair_sum_le d).subset fun _ h ↦ le_of_lt (Set.mem_ofPred_eq.mp h)
    have hfin2 : ({p : ℕ × ℕ | p.1 + p.2 = d}).Finite :=
      (finite_pair_sum_le d).subset fun _ h ↦ le_of_eq (Set.mem_ofPred_eq.mp h)
    have heq : {p : ℕ × ℕ | p.1 + p.2 = d} = {p : ℕ × ℕ | p.1 + p.2 = d ∧ p.1 < d + 1} := by
      ext ⟨u, v⟩; simp only [Set.mem_ofPred_eq]; omega
    rw [hsplit, Set.ncard_union_eq hdisj hfin1 hfin2, ih, heq,
      ncard_pair_sum_eq_and_lt d (d + 1) le_rfl]
    have hnum : (d + 1) * (d + 1 + 1) = d * (d + 1) + (d + 1) * 2 := by ring
    rw [hnum, Nat.add_mul_div_right _ _ (by decide)]

/-- The number of elements of `Fin 2 →₀ ℕ` strictly below `vec2 a b` in `degLex` equals
`(a + b) * (a + b + 1) / 2 + a`. -/
theorem ncard_lt_top_degLex_vec2 (a b : ℕ) :
    ({x : Fin 2 →₀ ℕ |
        (MonomialOrder.degLex (σ := Fin 2)).toSyn x <
          (MonomialOrder.degLex (σ := Fin 2)).toSyn (vec2 a b)}).ncard =
      (a + b) * (a + b + 1) / 2 + a := by
  let P : Set (ℕ × ℕ) := {q : ℕ × ℕ | q.1 + q.2 < a + b ∨ (q.1 + q.2 = a + b ∧ q.1 < a)}
  have himg : (fun q : ℕ × ℕ ↦ vec2 q.1 q.2) '' P =
      {x : Fin 2 →₀ ℕ |
        (MonomialOrder.degLex (σ := Fin 2)).toSyn x <
          (MonomialOrder.degLex (σ := Fin 2)).toSyn (vec2 a b)} := by
    ext x; simp only [Set.mem_image, P, Set.mem_ofPred_eq]
    refine ⟨fun ⟨q, hq, hqx⟩ ↦ hqx ▸ (degLex_vec2_lt_iff q.1 q.2 a b).mpr hq,
      fun hx ↦ ⟨(x 0, x 1), (degLex_vec2_lt_iff (x 0) (x 1) a b).mp (eq_vec2 x ▸ hx),
        (eq_vec2 x).symm⟩⟩
  have hinj : Function.Injective (fun q : ℕ × ℕ ↦ vec2 q.1 q.2) := fun q₁ q₂ h ↦ by
    rw [vec2_inj] at h; exact Prod.ext h.1 h.2
  rw [← himg, Set.ncard_image_of_injective _ hinj]
  have hdisj : Disjoint {q : ℕ × ℕ | q.1 + q.2 < a + b}
      {q : ℕ × ℕ | q.1 + q.2 = a + b ∧ q.1 < a} :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ by simp only [Set.mem_ofPred_eq] at h1 h2; omega
  have hfin1 : ({q : ℕ × ℕ | q.1 + q.2 < a + b}).Finite :=
    (finite_pair_sum_le (a + b)).subset fun _ h ↦ le_of_lt (Set.mem_ofPred_eq.mp h)
  have hfin2 : ({q : ℕ × ℕ | q.1 + q.2 = a + b ∧ q.1 < a}).Finite :=
    (finite_pair_sum_le (a + b)).subset fun _ h ↦ le_of_eq (Set.mem_ofPred_eq.mp h).1
  change ({q : ℕ × ℕ | q.1 + q.2 < a + b} ∪
    {q : ℕ × ℕ | q.1 + q.2 = a + b ∧ q.1 < a}).ncard = _
  rw [Set.ncard_union_eq hdisj hfin1 hfin2, ncard_pair_sum_lt,
    ncard_pair_sum_eq_and_lt (a + b) a (by omega)]

/-- Closed-form formula for the `degLex` Frobenius rank of `vec2 a b` in `⊤`. -/
theorem frobeniusRank_top_degLex_vec2 (a b : ℕ) :
    frobeniusRank ⊤ (MonomialOrder.degLex (σ := Fin 2)) (vec2 a b) =
      (a + b) * (a + b + 1) / 2 + a := by
  by_cases hab : vec2 a b = 0
  · obtain ⟨rfl, rfl⟩ := vec2_eq_zero_iff.mp hab; simp
  · let m := MonomialOrder.degLex (σ := Fin 2)
    let L : Set (Fin 2 →₀ ℕ) := {x : Fin 2 →₀ ℕ | m.toSyn x < m.toSyn (vec2 a b)}
    let R : Set (Fin 2 →₀ ℕ) :=
      {x : Fin 2 →₀ ℕ |
        x ∈ (⊤ : AddSubmonoid (Fin 2 →₀ ℕ)) ∧ x ≠ 0 ∧ m.toSyn x ≤ m.toSyn (vec2 a b)}
    have hfinL : L.Finite :=
      (hasFiniteInitialSegments_degLex ⊤ (vec2 a b) trivial).subset fun _ hx ↦ ⟨trivial, hx.le⟩
    have hfinR : R.Finite :=
      (hasFiniteInitialSegments_degLex ⊤).finite_nonzero_initialSegment (f := vec2 a b) trivial
    have heq : insert (vec2 a b) L = insert 0 R := by
      ext x
      by_cases hx0 : x = 0
      · subst hx0; simp [L, R, zero_toSyn_lt hab]
      · by_cases hxf : x = vec2 a b
        · subst hxf; simp [L, R, hab]
        · simp only [Set.mem_insert_iff, L, R, Set.mem_ofPred_eq, hxf, false_or, hx0, ne_eq,
            not_false_eq_true, true_and, AddSubmonoid.mem_top]
          exact lt_iff_le_and_ne.trans (and_iff_left (mt (fun h ↦ m.toSyn.injective h) hxf))
    have hcard := congrArg Set.ncard heq
    rw [Set.ncard_insert_of_notMem (s := L) (fun h ↦ lt_irrefl _ (Set.mem_ofPred_eq.mp h)) hfinL,
      Set.ncard_insert_of_notMem (s := R) (fun h ↦ (Set.mem_ofPred_eq.mp h).2.1 rfl)
        hfinR] at hcard
    have hR : R.ncard = L.ncard := by omega
    rw [frobeniusRank_def]
    exact hR.trans (ncard_lt_top_degLex_vec2 a b)

/-- For nonzero `vec2 c₁ c₂`, the ray multiplicity along `coordRay2 0` of
`ordinarySemigroup ⊤ degLex (vec2 c₁ c₂)` is `vec2 (c₁ + c₂) 0`. -/
theorem rayMultiplicity_ordinary_top_degLex_zero {c₁ c₂ : ℕ} (hc0 : vec2 c₁ c₂ ≠ 0) :
    rayMultiplicity ⊤ (ordinarySemigroup ⊤ (MonomialOrder.degLex (σ := Fin 2)) (vec2 c₁ c₂))
        (coordRay2 0) = vec2 (c₁ + c₂) 0 := by
  have hτ := isExtremalRay_coordRay2 0
  have hS := isConeSemigroup_ordinarySemigroup (hasFiniteInitialSegments_degLex ⊤)
    (c := vec2 c₁ c₂) trivial
  have hc_sum : 0 < c₁ + c₂ := by have := mt vec2_eq_zero_iff.mpr hc0; omega
  refine (rayMultiplicity_eq_iff hτ hS).mpr ⟨?_, ?_, ?_, fun y hyτ hyS hy0 ↦ ?_⟩
  · rw [mem_ray_iff_exists_nsmul hτ]; exact ⟨c₁ + c₂, by simp⟩
  · refine Or.inr ⟨trivial, ?_⟩; rw [degLex_vec2_le_iff]; exact Or.inr ⟨by omega, by omega⟩
  · simp only [ne_eq, vec2_eq_zero_iff]; omega
  · obtain ⟨k, rfl⟩ := (mem_ray_iff_exists_nsmul hτ).mp hyτ
    rw [rayGen_coordRay2_zero hτ, nsmul_vec2, mul_one, mul_zero] at hyS hy0 ⊢
    rcases hyS with h0 | ⟨-, hle⟩
    · exact (hy0 h0).elim
    · rw [degLex_vec2_le_iff] at hle; simp [show c₁ + c₂ ≤ k by omega]

private lemma rayMultiplicity_coordRay2_one_aux {c₁ c₂ k₀ : ℕ} (hk₀ : 0 < k₀)
    (hle₀ : (MonomialOrder.degLex (σ := Fin 2)).toSyn (vec2 c₁ c₂) ≤
      (MonomialOrder.degLex (σ := Fin 2)).toSyn (vec2 0 k₀))
    (hmin : ∀ k : ℕ, 0 < k →
      (MonomialOrder.degLex (σ := Fin 2)).toSyn (vec2 c₁ c₂) ≤
        (MonomialOrder.degLex (σ := Fin 2)).toSyn (vec2 0 k) → k₀ ≤ k) :
    rayMultiplicity ⊤ (ordinarySemigroup ⊤ (MonomialOrder.degLex (σ := Fin 2)) (vec2 c₁ c₂))
        (coordRay2 1) = vec2 0 k₀ := by
  have hτ := isExtremalRay_coordRay2 1
  have hS := isConeSemigroup_ordinarySemigroup (hasFiniteInitialSegments_degLex ⊤)
    (c := vec2 c₁ c₂) trivial
  refine (rayMultiplicity_eq_iff hτ hS).mpr ⟨?_, Or.inr ⟨trivial, hle₀⟩, ?_, fun y hyτ hyS hy0 ↦ ?_⟩
  · rw [mem_ray_iff_exists_nsmul hτ]; exact ⟨k₀, by simp⟩
  · simp only [ne_eq, vec2_eq_zero_iff]; omega
  · obtain ⟨k, rfl⟩ := (mem_ray_iff_exists_nsmul hτ).mp hyτ
    rw [rayGen_coordRay2_one hτ, nsmul_vec2, mul_zero, mul_one] at hyS hy0 ⊢
    rcases hyS with h0 | ⟨-, hle⟩
    · exact (hy0 h0).elim
    · have hkpos : 0 < k := by
        by_contra hk0; exact hy0 (by rw [Nat.le_zero.mp (not_lt.mp hk0)]; simp)
      simp [hmin k hkpos hle]

/-- For nonzero `vec2 c₁ c₂`, the ray multiplicity along `coordRay2 1` of
`ordinarySemigroup ⊤ degLex (vec2 c₁ c₂)` is `vec2 0 (c₁ + c₂)` if `c₁ = 0`, else
`vec2 0 (c₁ + c₂ + 1)`. -/
theorem rayMultiplicity_ordinary_top_degLex_one {c₁ c₂ : ℕ} (hc0 : vec2 c₁ c₂ ≠ 0) :
    rayMultiplicity ⊤ (ordinarySemigroup ⊤ (MonomialOrder.degLex (σ := Fin 2)) (vec2 c₁ c₂))
        (coordRay2 1) =
      if c₁ = 0 then vec2 0 (c₁ + c₂) else vec2 0 (c₁ + c₂ + 1) := by
  have hc_sum : 0 < c₁ + c₂ := by have := mt vec2_eq_zero_iff.mpr hc0; omega
  split_ifs with hc1
  · refine rayMultiplicity_coordRay2_one_aux hc_sum (by rw [degLex_vec2_le_iff]; omega)
      fun k _ hk ↦ ?_
    rw [degLex_vec2_le_iff] at hk; omega
  · refine rayMultiplicity_coordRay2_one_aux (by omega) (by rw [degLex_vec2_le_iff]; omega)
      fun k _ hk ↦ ?_
    rw [degLex_vec2_le_iff] at hk; omega

end DegLexSpecialization

end ConeSemigroup
