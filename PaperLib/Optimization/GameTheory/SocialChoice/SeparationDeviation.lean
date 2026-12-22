module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Basic.Sign.Defs

import Mathlib.Tactic.Positivity

/-!
# Separation–Deviation Model and Normalized Projected Aggregation Distances

This module formalizes the foundational mathematical objects of the Separation–Deviation (SD)
group-decision framework and normalized projected distances for incomplete cardinal and ordinal
evaluations:

1. **Consistent pairwise separation gaps (`PaperLib.SocialChoice.IsConsistentGap`)**:
   triangle additivity $p_{ij} + p_{jk} = p_{ik}$ and its characterization via score potentials
   $p_{ij} = \omega_i - \omega_j$ (Hochbaum–Levin, 2006).
2. **Incomplete evaluations and the Separation–Deviation objective
   (`PaperLib.SocialChoice.evalDomain`, `PaperLib.SocialChoice.commonDomain`,
   `PaperLib.SocialChoice.separationGap`, `PaperLib.SocialChoice.sdObjective`)**:
   convexity of the SD objective under convex separation and deviation penalty functions
   (Hochbaum, 2004, 2006, 2010).
3. **Normalized Projected Cook–Kress distance (`PaperLib.SocialChoice.npckDist`)**:
   exact definition on $V \to \mathrm{Option}\,\mathbb{R}$, nonnegativity, symmetry, boundary
   vanishing for $|S| \le 1$, normalization bound $0 \le d_{\mathrm{NPCK}} \le 1$, zero-distance
   characterization, sharpness witness achieving $1$, and embedding of consensus rating into the
   convex SD model (Cook–Kress, 1985; Moreno-Centeno, 2010).
4. **Normalized Projected Kemeny–Snell distance (`PaperLib.SocialChoice.npksDist`) and convexified
   penalty (`PaperLib.SocialChoice.npksConvexPenalty`)**:
   exact definition over arbitrary linearly ordered rank codomains, nonnegativity, symmetry,
   normalization $0 \le d_{\mathrm{NPKS}} \le 1$, two-element exact formula, sharpness witness,
   and convexity and integer relaxation bounds for the piecewise-linear penalty $h_{ij}(z)$
   (Kemeny–Snell, 1962; Moreno-Centeno, 2010).

## Main declarations

- `PaperLib.SocialChoice.IsConsistentGap`,
  `PaperLib.SocialChoice.isConsistentGap_iff_exists_potential`.
- `PaperLib.SocialChoice.evalDomain`, `PaperLib.SocialChoice.commonDomain`,
  `PaperLib.SocialChoice.separationGap`, `PaperLib.SocialChoice.sdObjective`,
  `PaperLib.SocialChoice.convexOn_sdObjective`.
- `PaperLib.SocialChoice.npckConst`, `PaperLib.SocialChoice.npckDist`,
  `PaperLib.SocialChoice.npckDist_nonneg`, `PaperLib.SocialChoice.npckDist_self`,
  `PaperLib.SocialChoice.npckDist_comm`, `PaperLib.SocialChoice.npckDist_le_one`,
  `PaperLib.SocialChoice.npckDist_eq_zero_iff`,
  `PaperLib.SocialChoice.npckDist_opposite_eq_one`,
  `PaperLib.SocialChoice.npckConsensus_eq_sdObjective`.
- `PaperLib.SocialChoice.ordinalSign`, `PaperLib.SocialChoice.ordinalGap`,
  `PaperLib.SocialChoice.npksConst`, `PaperLib.SocialChoice.npksDist`,
  `PaperLib.SocialChoice.npksDist_nonneg`, `PaperLib.SocialChoice.npksDist_self`,
  `PaperLib.SocialChoice.npksDist_comm`, `PaperLib.SocialChoice.npksDist_le_one`,
  `PaperLib.SocialChoice.npksDist_eq_zero_iff`, `PaperLib.SocialChoice.npksDist_pair_eq`,
  `PaperLib.SocialChoice.npksDist_reverse_eq_one`.
- `PaperLib.SocialChoice.npksConvexPenalty`, `PaperLib.SocialChoice.convexOn_npksConvexPenalty`,
  `PaperLib.SocialChoice.npksConvexPenalty_eq_on_sign`,
  `PaperLib.SocialChoice.npksConvexPenalty_int_ge`.

## References

- W. D. Cook and M. Kress, *Ordinal ranking with intensity of preference*, Management Science
  31 (1985), no. 1, 26–32.
- D. S. Hochbaum, *Selection, provisioning, shared fixed costs, maximum closure, and implications
  on algorithmic methods today*, Management Science 50 (2004), no. 6, 709–723.
- D. S. Hochbaum, *The separation-deviation model for group decision making*, Operations Research
  54 (2006), no. 2, 265–279.
- D. S. Hochbaum and A. Levin, *Methodologies and algorithms for group-rankings decision*,
  Management Science 52 (2006), no. 9, 1394–1408.
- D. S. Hochbaum, *The separation-deviation methodology for group decision making and aggregate
  ranking*, in *Tutorials in Operations Research*, INFORMS, 2010, pp. 116–141.
- J. G. Kemeny and J. L. Snell, *Mathematical Models in the Social Sciences*, Ginn, Boston, 1962.
- E. Moreno-Centeno, *The Separation-Deviation Model for Group Decision Making*, Ph.D. thesis,
  University of California, Berkeley, 2010.
* Dorit S. Hochbaum, Erick Moreno-Centeno, *Joint aggregation of cardinal and ordinal
  evaluations with an application to a student paper competition*, arXiv:2101.04765 (2021)
  (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.SocialChoice

/-! ### Section 1: Consistent Pairwise Separation Gaps -/

section ConsistentGaps

variable {V G : Type*} [AddCommGroup G]

/-- A matrix of pairwise separation gaps `p : V → V → G` is consistent if and only if
`p i j + p j k = p i k` for all `i, j, k : V`. -/
def IsConsistentGap (p : V → V → G) : Prop :=
  ∀ i j k : V, p i j + p j k = p i k

/-- Definitional unfolding of `PaperLib.SocialChoice.IsConsistentGap`. -/
lemma isConsistentGap_def (p : V → V → G) :
    IsConsistentGap p = (∀ i j k : V, p i j + p j k = p i k) := by
  rw [IsConsistentGap]

/-- Equivalence characterization of `PaperLib.SocialChoice.IsConsistentGap`. -/
@[grind =]
lemma isConsistentGap_iff (p : V → V → G) :
    IsConsistentGap p ↔ ∀ i j k : V, p i j + p j k = p i k := by
  rw [isConsistentGap_def]

/-- Diagonal entries of a consistent separation-gap matrix vanish. -/
theorem IsConsistentGap.diag_eq_zero {p : V → V → G} (hp : IsConsistentGap p) (i : V) :
    p i i = 0 := by
  have h := hp i i i
  exact add_eq_left.mp h

/-- Consistent separation gaps are skew-symmetric: `p j i = -p i j`. -/
theorem IsConsistentGap.neg_swap {p : V → V → G} (hp : IsConsistentGap p) (i j : V) :
    p j i = -p i j := by
  have h := hp i j i
  rw [hp.diag_eq_zero] at h
  exact eq_neg_of_add_eq_zero_right h

/-- Every difference matrix `fun i j ↦ ω i - ω j` is consistent. -/
theorem isConsistentGap_sub (ω : V → G) : IsConsistentGap (fun i j ↦ ω i - ω j) :=
  fun i j k ↦ sub_add_sub_cancel (ω i) (ω j) (ω k)

/-- **Potential Characterization of Consistent Separation Gaps** (Hochbaum–Levin, 2006):
`p` is consistent if and only if there exists a score vector `ω : V → G` such that
`p i j = ω i - ω j` for all `i, j : V`. -/
theorem isConsistentGap_iff_exists_potential (p : V → V → G) :
    IsConsistentGap p ↔ ∃ ω : V → G, ∀ i j : V, p i j = ω i - ω j := by
  constructor
  · intro hp
    rcases isEmpty_or_nonempty V with hV | hne
    · exact ⟨fun i ↦ hV.elim i, fun i ↦ hV.elim i⟩
    · obtain ⟨i₀⟩ := hne
      refine ⟨fun i ↦ p i i₀, fun i j ↦ ?_⟩
      have h := hp i j i₀
      exact eq_sub_of_add_eq h
  · rintro ⟨ω, hω⟩ i j k
    rw [hω i j, hω j k, hω i k]
    exact sub_add_sub_cancel (ω i) (ω j) (ω k)

end ConsistentGaps

/-! ### Section 2: Incomplete Evaluations and the Separation–Deviation Model -/

section SeparationGap

variable {V : Type*}

/-- Implied pairwise separation gap `a i - a j` when both `i` and `j` are evaluated,
totalized to `0` when either object is unevaluated. -/
def separationGap {G : Type*} [Sub G] [Zero G] (a : V → Option G) (i j : V) : G :=
  match a i, a j with
  | some vi, some vj => vi - vj
  | _, _ => 0

lemma separationGap_def {G : Type*} [Sub G] [Zero G] (a : V → Option G) (i j : V) :
    separationGap a i j =
      match a i, a j with
      | some vi, some vj => vi - vj
      | _, _ => 0 := by
  rw [separationGap.eq_def]
  rfl

@[simp]
theorem separationGap_of_some {G : Type*} [Sub G] [Zero G] {a : V → Option G} {i j : V}
    {vi vj : G} (hi : a i = some vi) (hj : a j = some vj) :
    separationGap a i j = vi - vj := by
  simp [separationGap_def, hi, hj]

theorem separationGap_some {G : Type*} [Sub G] [Zero G] (x : V → G) (i j : V) :
    separationGap (fun k ↦ some (x k)) i j = x i - x j :=
  separationGap_of_some rfl rfl

@[simp]
theorem separationGap_self {G : Type*} [AddGroup G] (a : V → Option G) (i : V) :
    separationGap a i i = 0 := by
  cases h : a i <;> simp [separationGap_def, h]

end SeparationGap

section IncompleteEvaluations

variable {V : Type*} [Fintype V]

/-- Finite subset of objects in `V` evaluated by a partial evaluation `a : V → Option α`. -/
def evalDomain {α : Type*} (a : V → Option α) : Finset V :=
  Finset.univ.filter fun i : V ↦ (a i).isSome

lemma evalDomain_def {α : Type*} (a : V → Option α) :
    evalDomain a = Finset.univ.filter (fun i : V ↦ (a i).isSome) := by
  rw [evalDomain]

@[simp, grind =]
lemma mem_evalDomain_iff {α : Type*} {a : V → Option α} {i : V} :
    i ∈ evalDomain a ↔ (a i).isSome := by
  rw [evalDomain_def, Finset.mem_filter]
  exact ⟨And.right, fun h ↦ ⟨Finset.mem_univ i, h⟩⟩

@[simp]
lemma evalDomain_some {α : Type*} (x : V → α) :
    evalDomain (fun i ↦ some (x i)) = Finset.univ := by
  ext i
  simp

/-- Common evaluated object set `evalDomain a₁ ∩ evalDomain a₂` of two partial evaluations. -/
def commonDomain {α β : Type*} (a₁ : V → Option α) (a₂ : V → Option β) : Finset V :=
  Finset.univ.filter fun i : V ↦ (a₁ i).isSome && (a₂ i).isSome

lemma commonDomain_def {α β : Type*} (a₁ : V → Option α) (a₂ : V → Option β) :
    commonDomain a₁ a₂ = Finset.univ.filter (fun i : V ↦ (a₁ i).isSome && (a₂ i).isSome) := by
  rw [commonDomain]

@[simp, grind =]
lemma mem_commonDomain_iff {α β : Type*} {a₁ : V → Option α} {a₂ : V → Option β} {i : V} :
    i ∈ commonDomain a₁ a₂ ↔ (a₁ i).isSome ∧ (a₂ i).isSome := by
  rw [commonDomain_def, Finset.mem_filter]
  simp

theorem commonDomain_eq_inter [DecidableEq V] {α β : Type*}
    (a₁ : V → Option α) (a₂ : V → Option β) :
    commonDomain a₁ a₂ = evalDomain a₁ ∩ evalDomain a₂ := by
  ext i
  simp [Finset.mem_inter]

theorem commonDomain_comm {α β : Type*} (a₁ : V → Option α) (a₂ : V → Option β) :
    commonDomain a₁ a₂ = commonDomain a₂ a₁ := by
  ext i
  simp [and_comm]

@[simp]
theorem commonDomain_self {α : Type*} (a : V → Option α) :
    commonDomain a a = evalDomain a := by
  ext i
  simp

@[simp]
theorem commonDomain_some_right {α β : Type*} (a : V → Option α) (x : V → β) :
    commonDomain a (fun i ↦ some (x i)) = evalDomain a := by
  ext i
  simp

@[simp]
theorem commonDomain_some_left {α β : Type*} (x : V → α) (a : V → Option β) :
    commonDomain (fun i ↦ some (x i)) a = evalDomain a := by
  ext i
  simp

/-- Separation–Deviation (SD) objective function on complete real score vectors `x : V → ℝ`
for separation penalty functions `f k i j` and deviation penalty functions `g k i`
(Hochbaum, 2004, 2006, 2010; Hochbaum–Levin, 2006). -/
def sdObjective {K : Type*} [Fintype K]
    (f : K → V → V → ℝ → ℝ) (g : K → V → ℝ → ℝ)
    (a : K → V → Option ℝ) (x : V → ℝ) : ℝ :=
  ∑ k : K, ∑ i : V, ∑ j : V, f k i j (x i - x j - separationGap (a k) i j) +
    ∑ k : K, ∑ i : V, g k i (x i - (a k i).getD 0)

lemma sdObjective_def {K : Type*} [Fintype K]
    (f : K → V → V → ℝ → ℝ) (g : K → V → ℝ → ℝ)
    (a : K → V → Option ℝ) (x : V → ℝ) :
    sdObjective f g a x =
      ∑ k : K, ∑ i : V, ∑ j : V, f k i j (x i - x j - separationGap (a k) i j) +
        ∑ k : K, ∑ i : V, g k i (x i - (a k i).getD 0) := by
  rw [sdObjective]

private lemma convexOn_comp_affine_coord {ι : Type*} (h : ℝ → ℝ) (hh : ConvexOn ℝ Set.univ h)
    (L : (ι → ℝ) →ₗ[ℝ] ℝ) (c : ℝ) :
    ConvexOn ℝ Set.univ (fun x : ι → ℝ ↦ h (L x - c)) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have hlin : L (a • x + b • y) - c = a * (L x - c) + b * (L y - c) := by
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    calc a * L x + b * L y - c = a * L x + b * L y - (a + b) * c := by rw [hab, one_mul]
      _ = a * (L x - c) + b * (L y - c) := by ring
  dsimp only
  rw [hlin]
  exact hh.2 (Set.mem_univ _) (Set.mem_univ _) ha hb hab

private lemma convexOn_finset_sum {ι E : Type*} [AddCommMonoid E] [Module ℝ E]
    {s : Finset ι} {t : Set E} (ht : Convex ℝ t) {f : ι → E → ℝ}
    (hf : ∀ i ∈ s, ConvexOn ℝ t (f i)) :
    ConvexOn ℝ t (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using convexOn_const (0 : ℝ) ht
  | insert a s ha ih =>
    have heq : (fun x ↦ ∑ i ∈ insert a s, f i x) = f a + (fun x ↦ ∑ i ∈ s, f i x) := by
      funext x
      exact Finset.sum_insert ha
    rw [heq]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Convexity of the Separation–Deviation objective: if all separation penalties `f k i j` and
deviation penalties `g k i` are convex on `ℝ`, then `sdObjective f g a` is convex on `V → ℝ`. -/
theorem convexOn_sdObjective {K : Type*} [Fintype K]
    {f : K → V → V → ℝ → ℝ} {g : K → V → ℝ → ℝ}
    (hf : ∀ k i j, ConvexOn ℝ Set.univ (f k i j))
    (hg : ∀ k i, ConvexOn ℝ Set.univ (g k i))
    (a : K → V → Option ℝ) :
    ConvexOn ℝ Set.univ (sdObjective f g a) := by
  classical
  have h1 : ConvexOn ℝ Set.univ
      (fun x : V → ℝ ↦ ∑ k : K, ∑ i : V, ∑ j : V,
        f k i j (x i - x j - separationGap (a k) i j)) := by
    refine convexOn_finset_sum (E := V → ℝ) convex_univ fun k _ ↦
      convexOn_finset_sum (E := V → ℝ) convex_univ fun i _ ↦
        convexOn_finset_sum (E := V → ℝ) convex_univ fun j _ ↦ ?_
    let L : (V → ℝ) →ₗ[ℝ] ℝ :=
      { toFun := fun x ↦ x i - x j
        map_add' := fun x y ↦ by dsimp; ring
        map_smul' := fun c x ↦ by dsimp; ring }
    simpa [L] using convexOn_comp_affine_coord (f k i j) (hf k i j) L (separationGap (a k) i j)
  have h2 : ConvexOn ℝ Set.univ
      (fun x : V → ℝ ↦ ∑ k : K, ∑ i : V, g k i (x i - (a k i).getD 0)) := by
    refine convexOn_finset_sum (E := V → ℝ) convex_univ fun k _ ↦
      convexOn_finset_sum (E := V → ℝ) convex_univ fun i _ ↦ ?_
    let L : (V → ℝ) →ₗ[ℝ] ℝ :=
      { toFun := fun x ↦ x i
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    simpa [L] using convexOn_comp_affine_coord (g k i) (hg k i) L ((a k i).getD 0)
  have heq : sdObjective f g a =
      (fun x : V → ℝ ↦ ∑ k : K, ∑ i : V, ∑ j : V,
        f k i j (x i - x j - separationGap (a k) i j)) +
      (fun x : V → ℝ ↦ ∑ k : K, ∑ i : V, g k i (x i - (a k i).getD 0)) := by
    funext x
    rw [sdObjective_def]
    rfl
  rw [heq]
  exact h1.add h2

end IncompleteEvaluations

/-! ### Section 3: Normalized Projected Cook–Kress Distance (`npckDist`) -/

section NPCK

/-- Normalization constant for the Normalized Projected Cook–Kress distance on `m` shared
evaluated objects and rating range `R`, defined as
`(4 * R * ⌈m / 2⌉ * ⌊m / 2⌋)⁻¹` when `2 ≤ m` and `0 < R`, and `0` otherwise. -/
noncomputable def npckConst (R : ℝ) (m : ℕ) : ℝ :=
  if m ≤ 1 ∨ R ≤ 0 then 0
  else (4 * R * (((m + 1) / 2 : ℕ) : ℝ) * ((m / 2 : ℕ) : ℝ))⁻¹

lemma npckConst_def (R : ℝ) (m : ℕ) :
    npckConst R m =
      if m ≤ 1 ∨ R ≤ 0 then 0
      else (4 * R * (((m + 1) / 2 : ℕ) : ℝ) * ((m / 2 : ℕ) : ℝ))⁻¹ := by
  rw [npckConst]

@[simp]
theorem npckConst_eq_zero_of_le_one (R : ℝ) {m : ℕ} (hm : m ≤ 1) : npckConst R m = 0 := by
  simp [npckConst_def, hm]

@[simp]
theorem npckConst_eq_zero_of_nonpos {R : ℝ} (hR : R ≤ 0) (m : ℕ) : npckConst R m = 0 := by
  simp [npckConst_def, hR]

theorem npckConst_nonneg (R : ℝ) (m : ℕ) : 0 ≤ npckConst R m := by
  rw [npckConst_def]
  split_ifs with h
  · exact le_rfl
  · rcases not_or.mp h with ⟨_, hR⟩
    have hR' : 0 < R := lt_of_not_ge hR
    positivity

theorem npckConst_eq_inv_ceil_floor {R : ℝ} (hR : 0 < R) {m : ℕ} (hm : 2 ≤ m) :
    npckConst R m =
      (4 * R * (⌈(m : ℝ) / 2⌉ : ℝ) * (⌊(m : ℝ) / 2⌋ : ℝ))⁻¹ := by
  rw [npckConst_def]
  split_ifs with h
  · exact absurd h (by push Not; exact ⟨by omega, hR⟩)
  have hceil : (⌈(m : ℝ) / 2⌉ : ℤ) = ((m + 1) / 2 : ℕ) := by
    rcases Nat.even_or_odd' m with ⟨k, rfl | rfl⟩
    · have hk1 : (2 * k + 1) / 2 = k := by omega
      rw [hk1, Int.ceil_eq_iff]
      push_cast
      constructor <;> linarith
    · have hk1 : (2 * k + 1 + 1) / 2 = k + 1 := by omega
      rw [hk1, Int.ceil_eq_iff]
      push_cast
      constructor <;> linarith
  have hfloor : (⌊(m : ℝ) / 2⌋ : ℤ) = (m / 2 : ℕ) := by
    rcases Nat.even_or_odd' m with ⟨k, rfl | rfl⟩
    · have hk0 : (2 * k) / 2 = k := by omega
      rw [hk0, Int.floor_eq_iff]
      push_cast
      constructor <;> linarith
    · have hk0 : (2 * k + 1) / 2 = k := by omega
      rw [hk0, Int.floor_eq_iff]
      push_cast
      constructor <;> linarith
  congr 1
  rw [hceil, hfloor]
  norm_cast

/-- **Normalized Projected Cook–Kress Distance** (Cook–Kress, 1985; Moreno-Centeno, 2010)
between two partial cardinal ratings `a₁, a₂ : V → Option ℝ` with rating range `R`. -/
noncomputable def npckDist {V : Type*} [Fintype V] (R : ℝ)
    (a₁ a₂ : V → Option ℝ) : ℝ :=
  let S := commonDomain a₁ a₂
  npckConst R S.card *
    ∑ i ∈ S, ∑ j ∈ S, |separationGap a₁ i j - separationGap a₂ i j|

lemma npckDist_def {V : Type*} [Fintype V] (R : ℝ) (a₁ a₂ : V → Option ℝ) :
    npckDist R a₁ a₂ =
      npckConst R (commonDomain a₁ a₂).card *
        ∑ i ∈ commonDomain a₁ a₂, ∑ j ∈ commonDomain a₁ a₂,
          |separationGap a₁ i j - separationGap a₂ i j| := by
  rw [npckDist]

theorem npckDist_nonneg {V : Type*} [Fintype V] (R : ℝ) (a₁ a₂ : V → Option ℝ) :
    0 ≤ npckDist R a₁ a₂ := by
  rw [npckDist_def]
  refine mul_nonneg (npckConst_nonneg R _) (Finset.sum_nonneg fun _ _ ↦ ?_)
  exact Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

@[simp]
theorem npckDist_self {V : Type*} [Fintype V] (R : ℝ) (a : V → Option ℝ) :
    npckDist R a a = 0 := by
  simp [npckDist_def]

theorem npckDist_comm {V : Type*} [Fintype V] (R : ℝ) (a₁ a₂ : V → Option ℝ) :
    npckDist R a₁ a₂ = npckDist R a₂ a₁ := by
  rw [npckDist_def, npckDist_def, commonDomain_comm a₁ a₂]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ abs_sub_comm _ _

@[simp]
theorem npckDist_eq_zero_of_card_le_one {V : Type*} [Fintype V] (R : ℝ)
    {a₁ a₂ : V → Option ℝ} (hcard : (commonDomain a₁ a₂).card ≤ 1) :
    npckDist R a₁ a₂ = 0 := by
  rw [npckDist_def, npckConst_eq_zero_of_le_one R hcard, zero_mul]

private lemma prod_le_ceil_half_mul_floor_half {p q m : ℕ} (hpq : p + q = m) :
    p * q ≤ ((m + 1) / 2) * (m / 2) := by
  have h1 : 4 * (p * q) ≤ m * m := by
    zify
    have hm : (m : ℤ) = p + q := by exact_mod_cast hpq.symm
    rw [hm]
    nlinarith [sq_nonneg ((p : ℤ) - q)]
  rcases Nat.even_or_odd' m with ⟨k, rfl | rfl⟩
  · have ha : (2 * k + 1) / 2 = k := by omega
    have hb : (2 * k) / 2 = k := by omega
    rw [ha, hb]
    nlinarith
  · have ha : (2 * k + 1 + 1) / 2 = k + 1 := by omega
    have hb : (2 * k + 1) / 2 = k := by omega
    rw [ha, hb]
    have h4 : 4 * (p * q) ≤ 4 * (k * k + k) + 1 := by nlinarith
    have h4' : 4 * (p * q) ≤ 4 * (k * k + k) := by omega
    nlinarith

private lemma sum_abs_sub_extreme_bound {V : Type*}
    {S : Finset V} {R : ℝ} (hR : 0 ≤ R) {δ : V → ℝ}
    (hextr : ∀ i ∈ S, δ i = -R ∨ δ i = R) :
    ∑ i ∈ S, ∑ j ∈ S, |δ i - δ j| ≤
      4 * R * (((S.card + 1) / 2 : ℕ) : ℝ) * ((S.card / 2 : ℕ) : ℝ) := by
  classical
  let A := S.filter fun i ↦ δ i = R
  let B := S.filter fun i ↦ δ i ≠ R
  have hpart : S = A ∪ B := by
    ext i; simp only [A, B, Finset.mem_union, Finset.mem_filter]; tauto
  have hdisj : Disjoint A B := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1
  have hcard : A.card + B.card = S.card := by
    rw [← Finset.card_union_of_disjoint hdisj, ← hpart]
  have hBval : ∀ i ∈ B, δ i = -R := fun i hi ↦ by
    have hi' := Finset.mem_filter.mp hi
    exact (hextr i hi'.1).resolve_right hi'.2
  have hsplit : ∑ i ∈ S, ∑ j ∈ S, |δ i - δ j| =
      (∑ i ∈ A, (∑ j ∈ A, |δ i - δ j| + ∑ j ∈ B, |δ i - δ j|)) +
      (∑ i ∈ B, (∑ j ∈ A, |δ i - δ j| + ∑ j ∈ B, |δ i - δ j|)) := by
    conv_lhs => rw [hpart, Finset.sum_union hdisj]
    congr 1 <;> refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_union hdisj
  have hAA : ∑ i ∈ A, ∑ j ∈ A, |δ i - δ j| = 0 := Finset.sum_eq_zero fun i hi ↦
    Finset.sum_eq_zero fun j hj ↦ by
      rw [(Finset.mem_filter.mp hi).2, (Finset.mem_filter.mp hj).2, sub_self, abs_zero]
  have hBB : ∑ i ∈ B, ∑ j ∈ B, |δ i - δ j| = 0 := Finset.sum_eq_zero fun i hi ↦
    Finset.sum_eq_zero fun j hj ↦ by
      rw [hBval i hi, hBval j hj, sub_self, abs_zero]
  have hAB : ∑ i ∈ A, ∑ j ∈ B, |δ i - δ j| = (A.card : ℝ) * (B.card : ℝ) * (2 * R) := by
    have hinner : ∀ i ∈ A, ∑ j ∈ B, |δ i - δ j| = (B.card : ℝ) * (2 * R) := fun i hi ↦ by
      have hterm : ∀ j ∈ B, |δ i - δ j| = 2 * R := fun j hj ↦ by
        rw [(Finset.mem_filter.mp hi).2, hBval j hj]
        rw [show R - -R = 2 * R by ring, abs_of_nonneg (by linarith)]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, nsmul_eq_mul]
    ring
  have hBA : ∑ i ∈ B, ∑ j ∈ A, |δ i - δ j| = (B.card : ℝ) * (A.card : ℝ) * (2 * R) := by
    have hinner : ∀ i ∈ B, ∑ j ∈ A, |δ i - δ j| = (A.card : ℝ) * (2 * R) := fun i hi ↦ by
      have hterm : ∀ j ∈ A, |δ i - δ j| = 2 * R := fun j hj ↦ by
        rw [hBval i hi, (Finset.mem_filter.mp hj).2]
        rw [show -R - R = -(2 * R) by ring, abs_neg, abs_of_nonneg (by linarith)]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, nsmul_eq_mul]
    ring
  have heq : ∑ i ∈ S, ∑ j ∈ S, |δ i - δ j| = 4 * R * ((A.card * B.card : ℕ) : ℝ) := by
    rw [hsplit]
    simp only [Finset.sum_add_distrib]
    rw [hAA, hBB, hAB, hBA]
    push_cast
    ring
  rw [heq]
  have hmul := prod_le_ceil_half_mul_floor_half hcard
  have hreal : ((A.card * B.card : ℕ) : ℝ) ≤
      (((S.card + 1) / 2 : ℕ) : ℝ) * ((S.card / 2 : ℕ) : ℝ) := by
    exact_mod_cast hmul
  calc 4 * R * ((A.card * B.card : ℕ) : ℝ)
      ≤ 4 * R * ((((S.card + 1) / 2 : ℕ) : ℝ) * ((S.card / 2 : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_left hreal (by linarith)
    _ = 4 * R * (((S.card + 1) / 2 : ℕ) : ℝ) * ((S.card / 2 : ℕ) : ℝ) := by ring

private lemma sum_abs_sub_le_bound_aux {V : Type*}
    {S : Finset V} {R : ℝ} (hR : 0 < R) :
    ∀ (k : ℕ) (δ : V → ℝ),
      (∀ i ∈ S, δ i ∈ Set.Icc (-R) R) →
      (S.filter fun i ↦ δ i ≠ -R ∧ δ i ≠ R).card = k →
      ∑ i ∈ S, ∑ j ∈ S, |δ i - δ j| ≤
        4 * R * (((S.card + 1) / 2 : ℕ) : ℝ) * ((S.card / 2 : ℕ) : ℝ) := by
  classical
  intro k
  induction k with
  | zero =>
    intro δ _ hcard0
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hcard0
    refine sum_abs_sub_extreme_bound hR.le fun i hi ↦ ?_
    have hnot := hcard0 hi
    tauto
  | succ k ih =>
    intro δ hmem hcard
    have hne : (S.filter fun i ↦ δ i ≠ -R ∧ δ i ≠ R).Nonempty :=
      Finset.card_pos.mp (by rw [hcard]; omega)
    obtain ⟨i₀, hi₀⟩ := hne
    rw [Finset.mem_filter] at hi₀
    obtain ⟨hi₀S, hi₀_neg, hi₀_pos⟩ := hi₀
    let δ_neg : V → ℝ := Function.update δ i₀ (-R)
    let δ_pos : V → ℝ := Function.update δ i₀ R
    have hmem_neg : ∀ i ∈ S, δ_neg i ∈ Set.Icc (-R) R := fun i hi ↦ by
      by_cases h : i = i₀
      · subst h; simp [δ_neg, hR.le]
      · simpa [δ_neg, h] using hmem i hi
    have hmem_pos : ∀ i ∈ S, δ_pos i ∈ Set.Icc (-R) R := fun i hi ↦ by
      by_cases h : i = i₀
      · subst h; simp [δ_pos, hR.le]
      · simpa [δ_pos, h] using hmem i hi
    have hfilt_neg :
        (S.filter fun i ↦ δ_neg i ≠ -R ∧ δ_neg i ≠ R) =
          (S.filter fun i ↦ δ i ≠ -R ∧ δ i ≠ R).erase i₀ := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_erase, δ_neg]
      by_cases h : i = i₀
      · subst h; simp
      · simp [h]
    have hfilt_pos :
        (S.filter fun i ↦ δ_pos i ≠ -R ∧ δ_pos i ≠ R) =
          (S.filter fun i ↦ δ i ≠ -R ∧ δ i ≠ R).erase i₀ := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_erase, δ_pos]
      by_cases h : i = i₀
      · subst h; simp
      · simp [h]
    have hcard_er : ((S.filter fun i ↦ δ i ≠ -R ∧ δ i ≠ R).erase i₀).card = k := by
      rw [Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hi₀S, hi₀_neg, hi₀_pos⟩), hcard]
      omega
    have ih_neg := ih δ_neg hmem_neg ((congrArg Finset.card hfilt_neg).trans hcard_er)
    have ih_pos := ih δ_pos hmem_pos ((congrArg Finset.card hfilt_pos).trans hcard_er)
    let t := δ i₀
    have ht : t ∈ Set.Icc (-R) R := hmem i₀ hi₀S
    let α := (R - t) / (2 * R)
    let β := (R + t) / (2 * R)
    have hα : 0 ≤ α := div_nonneg (by linarith [ht.2]) (by linarith)
    have hβ : 0 ≤ β := div_nonneg (by linarith [ht.1]) (by linarith)
    have hsum_coef : α + β = 1 := by
      dsimp only [α, β]
      field_simp [hR.ne']
      ring
    have hconv_t : α * (-R) + β * R = t := by
      dsimp only [α, β]
      field_simp [hR.ne']
      ring
    have hpair : ∀ i ∈ S, ∀ j ∈ S,
        |δ i - δ j| ≤ α * |δ_neg i - δ_neg j| + β * |δ_pos i - δ_pos j| := by
      intro i _ j _
      by_cases hi : i = i₀ <;> by_cases hj : j = i₀
      · rw [hi, hj]
        simp [δ_neg, δ_pos]
      · rw [hi]
        simp only [δ_neg, δ_pos, Function.update_self, Function.update_of_ne hj]
        have hlin : δ i₀ - δ j = α * (-R - δ j) + β * (R - δ j) := by
          calc δ i₀ - δ j = (α * (-R) + β * R) - (α + β) * δ j := by
                rw [hconv_t, hsum_coef, one_mul]
            _ = α * (-R - δ j) + β * (R - δ j) := by ring
        rw [hlin]
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul, abs_of_nonneg hα, abs_of_nonneg hβ]
      · rw [hj]
        simp only [δ_neg, δ_pos, Function.update_self, Function.update_of_ne hi]
        have hlin : δ i - δ i₀ = α * (δ i - -R) + β * (δ i - R) := by
          calc δ i - δ i₀ = (α + β) * δ i - (α * (-R) + β * R) := by
                rw [hconv_t, hsum_coef, one_mul]
            _ = α * (δ i - -R) + β * (δ i - R) := by ring
        rw [hlin]
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul, abs_of_nonneg hα, abs_of_nonneg hβ]
      · simp only [δ_neg, δ_pos, Function.update_of_ne hi, Function.update_of_ne hj]
        exact (calc |δ i - δ j| = 1 * |δ i - δ j| := (one_mul _).symm
          _ = (α + β) * |δ i - δ j| := by rw [hsum_coef]
          _ = α * |δ i - δ j| + β * |δ i - δ j| := add_mul _ _ _).le
    have hsum_le : ∑ i ∈ S, ∑ j ∈ S, |δ i - δ j| ≤
        α * (∑ i ∈ S, ∑ j ∈ S, |δ_neg i - δ_neg j|) +
        β * (∑ i ∈ S, ∑ j ∈ S, |δ_pos i - δ_pos j|) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun i hi ↦ Finset.sum_le_sum fun j hj ↦ hpair i hi j hj
    have hbound :
        α * (∑ i ∈ S, ∑ j ∈ S, |δ_neg i - δ_neg j|) +
        β * (∑ i ∈ S, ∑ j ∈ S, |δ_pos i - δ_pos j|) ≤
          (α + β) * (4 * R * (((S.card + 1) / 2 : ℕ) : ℝ) * ((S.card / 2 : ℕ) : ℝ)) := by
      rw [add_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left ih_neg hα)
        (mul_le_mul_of_nonneg_left ih_pos hβ)
    rw [hsum_coef, one_mul] at hbound
    exact hsum_le.trans hbound

/-- **Normalization Bound for `npckDist`**: when all evaluated ratings on `commonDomain a₁ a₂`
lie in `[l, u]` with `u - l ≤ R` and `0 < R`, we have `npckDist R a₁ a₂ ≤ 1`. -/
theorem npckDist_le_one {V : Type*} [Fintype V] {R l u : ℝ} (hR : 0 < R) (hlu : u - l ≤ R)
    {a₁ a₂ : V → Option ℝ}
    (ha₁ : ∀ i ∈ commonDomain a₁ a₂, ∀ v, a₁ i = some v → v ∈ Set.Icc l u)
    (ha₂ : ∀ i ∈ commonDomain a₁ a₂, ∀ v, a₂ i = some v → v ∈ Set.Icc l u) :
    npckDist R a₁ a₂ ≤ 1 := by
  let S := commonDomain a₁ a₂
  by_cases hm : S.card ≤ 1
  · rw [npckDist_eq_zero_of_card_le_one R hm]; exact zero_le_one
  · classical
    let δ : V → ℝ := fun i ↦ (a₁ i).getD 0 - (a₂ i).getD 0
    have hδ_mem : ∀ i ∈ S, δ i ∈ Set.Icc (-R) R := by
      intro i hi
      have hmem := mem_commonDomain_iff.mp hi
      rcases Option.isSome_iff_exists.mp hmem.1 with ⟨v₁, hv₁⟩
      rcases Option.isSome_iff_exists.mp hmem.2 with ⟨v₂, hv₂⟩
      have h1 := ha₁ i hi v₁ hv₁
      have h2 := ha₂ i hi v₂ hv₂
      simp only [δ, hv₁, hv₂, Option.getD_some, Set.mem_Icc]
      constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
    have hsum_eq : ∑ i ∈ S, ∑ j ∈ S, |separationGap a₁ i j - separationGap a₂ i j| =
        ∑ i ∈ S, ∑ j ∈ S, |δ i - δ j| := by
      refine Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl fun j hj ↦ ?_
      have hi' := mem_commonDomain_iff.mp hi
      have hj' := mem_commonDomain_iff.mp hj
      rcases Option.isSome_iff_exists.mp hi'.1 with ⟨vi₁, hvi₁⟩
      rcases Option.isSome_iff_exists.mp hi'.2 with ⟨vi₂, hvi₂⟩
      rcases Option.isSome_iff_exists.mp hj'.1 with ⟨vj₁, hvj₁⟩
      rcases Option.isSome_iff_exists.mp hj'.2 with ⟨vj₂, hvj₂⟩
      simp only [separationGap_of_some hvi₁ hvj₁, separationGap_of_some hvi₂ hvj₂, δ,
        hvi₁, hvi₂, hvj₁, hvj₂, Option.getD_some]
      ring_nf
    have hbound := sum_abs_sub_le_bound_aux hR
      (S.filter fun i ↦ δ i ≠ -R ∧ δ i ≠ R).card δ hδ_mem rfl
    rw [npckDist_def]
    change npckConst R S.card * ∑ i ∈ S, ∑ j ∈ S, _ ≤ 1
    rw [hsum_eq, npckConst_def]
    split_ifs with h
    · exact absurd h (by push Not; exact ⟨by omega, hR⟩)
    · have hden_pos : 0 < 4 * R * (((S.card + 1) / 2 : ℕ) : ℝ) * ((S.card / 2 : ℕ) : ℝ) := by
        have ha : 0 < (S.card + 1) / 2 := by omega
        have hb : 0 < S.card / 2 := by omega
        positivity
      rw [← div_eq_inv_mul, div_le_one hden_pos]
      exact hbound

/-- For `2 ≤ (commonDomain a₁ a₂).card` and `0 < R`, `npckDist R a₁ a₂ = 0` holds if and only
if `a₁` and `a₂` agree on all pairwise separation gaps over `commonDomain a₁ a₂`. -/
theorem npckDist_eq_zero_iff {V : Type*} [Fintype V] {R : ℝ} (hR : 0 < R)
    {a₁ a₂ : V → Option ℝ} (hm : 2 ≤ (commonDomain a₁ a₂).card) :
    npckDist R a₁ a₂ = 0 ↔
      ∀ i ∈ commonDomain a₁ a₂, ∀ j ∈ commonDomain a₁ a₂,
        separationGap a₁ i j = separationGap a₂ i j := by
  have hc_pos : 0 < npckConst R (commonDomain a₁ a₂).card := by
    rw [npckConst_def]
    split_ifs with h
    · exact absurd h (by push Not; exact ⟨by omega, hR⟩)
    · have ha : 0 < ((commonDomain a₁ a₂).card + 1) / 2 := by omega
      have hb : 0 < (commonDomain a₁ a₂).card / 2 := by omega
      positivity
  rw [npckDist_def, mul_eq_zero, or_iff_right hc_pos.ne']
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)]
  constructor
  · intro h i hi j hj
    have hij := Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ abs_nonneg _) |>.mp (h i hi) j hj
    exact sub_eq_zero.mp (abs_eq_zero.mp hij)
  · intro h i hi
    exact Finset.sum_eq_zero fun j hj ↦ abs_eq_zero.mpr (sub_eq_zero.mpr (h i hi j hj))

/-- Embedding the incomplete-rating consensus objective `∑ k, npckDist R (a k) (some ∘ x)` into
the Separation–Deviation model `sdObjective` with convex absolute-value separation penalties and
zero deviation penalties (Hochbaum–Levin, 2006; Moreno-Centeno, 2010). -/
theorem npckConsensus_eq_sdObjective {K V : Type*} [Fintype K] [Fintype V]
    (R : ℝ) (a : K → V → Option ℝ) (x : V → ℝ) :
    (∑ k : K, npckDist R (a k) (fun i ↦ some (x i))) =
      sdObjective
        (fun k i j t ↦
          if (a k i).isSome ∧ (a k j).isSome then
            npckConst R (evalDomain (a k)).card * |t|
          else 0)
        (fun _ _ _ ↦ 0) a x := by
  rw [sdObjective_def]
  simp only [Finset.sum_const_zero, add_zero]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [npckDist_def, commonDomain_some_right, Finset.mul_sum]
  have hinner : ∀ i : V,
      (∑ j : V,
        if (a k i).isSome ∧ (a k j).isSome then
          npckConst R (evalDomain (a k)).card * |x i - x j - separationGap (a k) i j|
        else 0) =
      if (a k i).isSome then
        npckConst R (evalDomain (a k)).card *
          ∑ j ∈ evalDomain (a k), |separationGap (a k) i j - (x i - x j)|
      else 0 := by
    intro i
    by_cases hi : (a k i).isSome = true
    · simp only [hi, true_and, evalDomain_def, Finset.sum_filter, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      split_ifs
      · rw [abs_sub_comm]
      · rw [mul_zero]
    · simp [hi]
  simp_rw [hinner]
  rw [evalDomain_def, Finset.sum_filter]
  rfl

/-- Non-vacuity and sharpness witness on `Fin 4`: opposite extremal ratings achieve
`npckDist 2 a₁ a₂ = 1`. -/
theorem npckDist_opposite_eq_one :
    let a₁ : Fin 4 → Option ℝ := fun i ↦ some (if i.val < 2 then (0 : ℝ) else 2)
    let a₂ : Fin 4 → Option ℝ := fun i ↦ some (if i.val < 2 then (2 : ℝ) else 0)
    npckDist 2 a₁ a₂ = 1 := by
  intro a₁ a₂
  rw [npckDist_def]
  have hdom : commonDomain a₁ a₂ = Finset.univ := by
    ext i; simp [a₁, a₂]
  rw [hdom, Finset.card_univ, Fintype.card_fin]
  have hc : npckConst 2 4 = (32 : ℝ)⁻¹ := by
    rw [npckConst_def]
    norm_num
  rw [hc]
  have hsum :
      (∑ i : Fin 4, ∑ j : Fin 4, |separationGap a₁ i j - separationGap a₂ i j|) = 32 := by
    simp only [Fin.sum_univ_four]
    norm_num [a₁, a₂, separationGap_def]
  rw [hsum]
  norm_num

end NPCK

/-! ### Section 4: Normalized Projected Kemeny–Snell Distance and Convexification -/

section NPKS

/-- Sign of comparing two elements in a linear order (`-1` if `x < y`, `1` if `y < x`, `0` if
`x = y`), avoiding subtraction on `ℕ` or non-group order types. -/
def ordinalSign {α : Type*} [LinearOrder α] (x y : α) : SignType :=
  if x < y then -1 else if y < x then 1 else 0

lemma ordinalSign_def {α : Type*} [LinearOrder α] (x y : α) :
    ordinalSign x y = if x < y then -1 else if y < x then 1 else 0 := by
  rw [ordinalSign]

@[simp]
theorem ordinalSign_self {α : Type*} [LinearOrder α] (x : α) : ordinalSign x x = 0 := by
  simp [ordinalSign_def]

@[simp]
theorem ordinalSign_of_lt {α : Type*} [LinearOrder α] {x y : α} (h : x < y) :
    ordinalSign x y = -1 := by
  simp [ordinalSign_def, h]

@[simp]
theorem ordinalSign_of_gt {α : Type*} [LinearOrder α] {x y : α} (h : y < x) :
    ordinalSign x y = 1 := by
  simp [ordinalSign_def, h.not_gt, h]

theorem ordinalSign_swap {α : Type*} [LinearOrder α] (x y : α) :
    ordinalSign y x = -ordinalSign x y := by
  rcases lt_trichotomy x y with h | rfl | h
  · simp [h]
  · simp
  · simp [h]

theorem ordinalSign_eq_sign_sub {G : Type*} [AddCommGroup G] [LinearOrder G]
    [IsOrderedAddMonoid G] (x y : G) :
    ordinalSign x y = SignType.sign (x - y) := by
  rcases lt_trichotomy x y with h | rfl | h
  · simp [h, sub_neg.mpr h]
  · simp
  · simp [h, sub_pos.mpr h]

/-- Implied ordinal separation gap `SignType` of a partial ranking `b : V → Option α` on `(i, j)`,
totalized to `0` if either object is unranked. -/
def ordinalGap {V α : Type*} [LinearOrder α] (b : V → Option α) (i j : V) : SignType :=
  match b i, b j with
  | some bi, some bj => ordinalSign bi bj
  | _, _ => 0

lemma ordinalGap_def {V α : Type*} [LinearOrder α] (b : V → Option α) (i j : V) :
    ordinalGap b i j =
      match b i, b j with
      | some bi, some bj => ordinalSign bi bj
      | _, _ => 0 := by
  rw [ordinalGap.eq_def]
  rfl

@[simp]
theorem ordinalGap_of_some {V α : Type*} [LinearOrder α] {b : V → Option α} {i j : V}
    {bi bj : α} (hi : b i = some bi) (hj : b j = some bj) :
    ordinalGap b i j = ordinalSign bi bj := by
  simp [ordinalGap_def, hi, hj]

theorem ordinalGap_some {V α : Type*} [LinearOrder α] (y : V → α) (i j : V) :
    ordinalGap (fun k ↦ some (y k)) i j = ordinalSign (y i) (y j) := by
  rw [ordinalGap_def]

@[simp]
theorem ordinalGap_self {V α : Type*} [LinearOrder α] (b : V → Option α) (i : V) :
    ordinalGap b i i = 0 := by
  cases h : b i <;> simp [ordinalGap_def, h]

/-- Normalization constant `(m² - m)⁻¹` for the Normalized Projected Kemeny–Snell distance on
`m` common ranked objects (`0` when `m ≤ 1`). -/
noncomputable def npksConst (m : ℕ) : ℝ :=
  if m ≤ 1 then 0 else (((m * m - m : ℕ) : ℝ))⁻¹

lemma npksConst_def (m : ℕ) :
    npksConst m = if m ≤ 1 then 0 else (((m * m - m : ℕ) : ℝ))⁻¹ := by
  rw [npksConst]

@[simp]
theorem npksConst_eq_zero_of_le_one {m : ℕ} (hm : m ≤ 1) : npksConst m = 0 := by
  simp [npksConst_def, hm]

theorem npksConst_nonneg (m : ℕ) : 0 ≤ npksConst m := by
  rw [npksConst_def]
  split_ifs <;> positivity

@[simp]
theorem npksConst_two : npksConst 2 = (1 / 2 : ℝ) := by
  rw [npksConst_def]
  norm_num

/-- **Normalized Projected Kemeny–Snell Distance** (Kemeny–Snell, 1962; Moreno-Centeno, 2010)
between two partial rankings `b₁ : V → Option α` and `b₂ : V → Option β`. -/
noncomputable def npksDist {V α β : Type*} [Fintype V] [LinearOrder α] [LinearOrder β]
    (b₁ : V → Option α) (b₂ : V → Option β) : ℝ :=
  let S := commonDomain b₁ b₂
  npksConst S.card *
    ∑ i ∈ S, ∑ j ∈ S, (1 / 2 : ℝ) * |((ordinalGap b₁ i j : ℝ) - (ordinalGap b₂ i j : ℝ))|

lemma npksDist_def {V α β : Type*} [Fintype V] [LinearOrder α] [LinearOrder β]
    (b₁ : V → Option α) (b₂ : V → Option β) :
    npksDist b₁ b₂ =
      npksConst (commonDomain b₁ b₂).card *
        ∑ i ∈ commonDomain b₁ b₂, ∑ j ∈ commonDomain b₁ b₂,
          (1 / 2 : ℝ) * |((ordinalGap b₁ i j : ℝ) - (ordinalGap b₂ i j : ℝ))| := by
  rw [npksDist]

theorem npksDist_nonneg {V α β : Type*} [Fintype V] [LinearOrder α] [LinearOrder β]
    (b₁ : V → Option α) (b₂ : V → Option β) : 0 ≤ npksDist b₁ b₂ := by
  rw [npksDist_def]
  refine mul_nonneg ?_ ?_
  · exact npksConst_nonneg _
  · exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
      mul_nonneg (by norm_num) (abs_nonneg _)

@[simp]
theorem npksDist_self {V α : Type*} [Fintype V] [LinearOrder α] (b : V → Option α) :
    npksDist b b = 0 := by
  simp [npksDist_def]

theorem npksDist_comm {V α β : Type*} [Fintype V] [LinearOrder α] [LinearOrder β]
    (b₁ : V → Option α) (b₂ : V → Option β) :
    npksDist b₁ b₂ = npksDist b₂ b₁ := by
  rw [npksDist_def, npksDist_def, commonDomain_comm b₁ b₂]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [abs_sub_comm]

@[simp]
theorem npksDist_eq_zero_of_card_le_one {V α β : Type*} [Fintype V]
    [LinearOrder α] [LinearOrder β] {b₁ : V → Option α} {b₂ : V → Option β}
    (hcard : (commonDomain b₁ b₂).card ≤ 1) :
    npksDist b₁ b₂ = 0 := by
  rw [npksDist_def, npksConst_eq_zero_of_le_one hcard, zero_mul]

private lemma half_abs_sign_sub_le_one (s₁ s₂ : SignType) :
    (1 / 2 : ℝ) * |((s₁ : ℝ) - (s₂ : ℝ))| ≤ 1 := by
  cases s₁ <;> cases s₂ <;> norm_num

/-- **Normalization Bound for `npksDist`**: for every pair of partial rankings `b₁, b₂`, we have
`npksDist b₁ b₂ ≤ 1`. -/
theorem npksDist_le_one {V α β : Type*} [Fintype V] [LinearOrder α] [LinearOrder β]
    (b₁ : V → Option α) (b₂ : V → Option β) : npksDist b₁ b₂ ≤ 1 := by
  let S := commonDomain b₁ b₂
  by_cases hm : S.card ≤ 1
  · rw [npksDist_eq_zero_of_card_le_one hm]; exact zero_le_one
  · classical
    have hmul : 2 * S.card ≤ S.card * S.card := Nat.mul_le_mul_right S.card (by omega)
    have hm_pos : 0 < S.card * S.card - S.card := by omega
    have hsum_le :
        (∑ i ∈ S, ∑ j ∈ S, (1 / 2 : ℝ) * |((ordinalGap b₁ i j : ℝ) - (ordinalGap b₂ i j : ℝ))|) ≤
          ((S.card * S.card - S.card : ℕ) : ℝ) := by
      have hrewrite :
          (∑ i ∈ S, ∑ j ∈ S,
            (1 / 2 : ℝ) * |((ordinalGap b₁ i j : ℝ) - (ordinalGap b₂ i j : ℝ))|) =
          ∑ i ∈ S, ∑ j ∈ S.erase i,
            (1 / 2 : ℝ) * |((ordinalGap b₁ i j : ℝ) - (ordinalGap b₂ i j : ℝ))| := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        rw [← Finset.add_sum_erase S _ hi]
        simp [ordinalGap_self]
      rw [hrewrite]
      have hinner : ∀ i ∈ S,
          (∑ j ∈ S.erase i,
            (1 / 2 : ℝ) * |((ordinalGap b₁ i j : ℝ) - (ordinalGap b₂ i j : ℝ))|) ≤
            ((S.card - 1 : ℕ) : ℝ) := fun i hi ↦ by
        calc (∑ j ∈ S.erase i,
              (1 / 2 : ℝ) * |((ordinalGap b₁ i j : ℝ) - (ordinalGap b₂ i j : ℝ))|)
            ≤ ∑ _j ∈ S.erase i, (1 : ℝ) :=
              Finset.sum_le_sum fun j _ ↦ half_abs_sign_sub_le_one _ _
          _ = ((S.card - 1 : ℕ) : ℝ) := by
              rw [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_erase_of_mem hi]
      calc (∑ i ∈ S, ∑ j ∈ S.erase i,
            (1 / 2 : ℝ) * |((ordinalGap b₁ i j : ℝ) - (ordinalGap b₂ i j : ℝ))|)
          ≤ ∑ _i ∈ S, ((S.card - 1 : ℕ) : ℝ) := Finset.sum_le_sum hinner
        _ = (S.card : ℝ) * ((S.card - 1 : ℕ) : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ = ((S.card * S.card - S.card : ℕ) : ℝ) := by
            have heq : S.card * (S.card - 1) = S.card * S.card - S.card := by
              zify [Nat.le_mul_self S.card, show 1 ≤ S.card by omega]
              ring
            exact_mod_cast heq
    rw [npksDist_def]
    change npksConst S.card * ∑ i ∈ S, ∑ j ∈ S, _ ≤ 1
    rw [npksConst_def]
    split_ifs
    have hden_pos : (0 : ℝ) < ((S.card * S.card - S.card : ℕ) : ℝ) := by exact_mod_cast hm_pos
    rw [← div_eq_inv_mul, div_le_one hden_pos]
    exact hsum_le

/-- For `2 ≤ (commonDomain b₁ b₂).card`, `npksDist b₁ b₂ = 0` holds if and only if `b₁` and `b₂`
induce identical pairwise ordinal signs on `commonDomain b₁ b₂`. -/
theorem npksDist_eq_zero_iff {V α β : Type*} [Fintype V] [LinearOrder α] [LinearOrder β]
    {b₁ : V → Option α} {b₂ : V → Option β} (hm : 2 ≤ (commonDomain b₁ b₂).card) :
    npksDist b₁ b₂ = 0 ↔
      ∀ i ∈ commonDomain b₁ b₂, ∀ j ∈ commonDomain b₁ b₂,
        ordinalGap b₁ i j = ordinalGap b₂ i j := by
  have hmul : 2 * (commonDomain b₁ b₂).card ≤
      (commonDomain b₁ b₂).card * (commonDomain b₁ b₂).card :=
    Nat.mul_le_mul_right _ hm
  have hden_pos : 0 < ((commonDomain b₁ b₂).card * (commonDomain b₁ b₂).card -
      (commonDomain b₁ b₂).card : ℕ) := by
    omega
  have hc_pos : 0 < npksConst (commonDomain b₁ b₂).card := by
    rw [npksConst_def]
    split_ifs
    · omega
    · positivity
  rw [npksDist_def, mul_eq_zero, or_iff_right hc_pos.ne']
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)]
  constructor
  · intro h i hi j hj
    have hij := Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ by positivity) |>.mp (h i hi) j hj
    have hsub : ((ordinalGap b₁ i j : ℝ) - (ordinalGap b₂ i j : ℝ)) = 0 := by
      rcases mul_eq_zero.mp hij with hhalf | habs
      · norm_num at hhalf
      · exact abs_eq_zero.mp habs
    have hcast : (ordinalGap b₁ i j : ℝ) = (ordinalGap b₂ i j : ℝ) := sub_eq_zero.mp hsub
    cases hg1 : ordinalGap b₁ i j <;> cases hg2 : ordinalGap b₂ i j <;>
      simp_all [SignType.cast] ; norm_num at hcast
  · intro h i hi
    exact Finset.sum_eq_zero fun j hj ↦ by rw [h i hi j hj, sub_self, abs_zero, mul_zero]

/-- Exact evaluation of `npksDist` when the first ranking `b` ranks exactly two distinct
objects `u ≠ v` with `b u = some r₁`, `b v = some r₂`, `r₁ < r₂`, and `y : V → α` is complete:
the distance equals `0` if `y u < y v`, `1/2` if `y u = y v`, and `1` if `y v < y u`. -/
theorem npksDist_pair_eq {V α β : Type*} [Fintype V] [LinearOrder α] [LinearOrder β]
    {b : V → Option α} {u v : V} (huv : u ≠ v)
    {ru rv : α} (hbu : b u = some ru) (hbv : b v = some rv) (hr : ru < rv)
    (hdom : ∀ w : V, (b w).isSome → w = u ∨ w = v) (y : V → β) :
    npksDist b (fun w ↦ some (y w)) =
      if y u < y v then 0 else if y u = y v then (1 / 2 : ℝ) else 1 := by
  classical
  have hS : commonDomain b (fun w ↦ some (y w)) = {u, v} := by
    ext w
    simp only [mem_commonDomain_iff, Option.isSome_some, and_true, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · exact hdom w
    · rintro (rfl | rfl) <;> [simp [hbu]; simp [hbv]]
  have hcard : (commonDomain b (fun w ↦ some (y w))).card = 2 := by
    rw [hS, Finset.card_pair huv]
  rw [npksDist_def]
  change npksConst (commonDomain b (fun w ↦ some (y w))).card *
    ∑ i ∈ commonDomain b (fun w ↦ some (y w)),
      ∑ j ∈ commonDomain b (fun w ↦ some (y w)), _ = _
  rw [hcard, npksConst_two, hS, Finset.sum_pair huv]
  simp only [Finset.sum_pair huv, ordinalGap_self, ordinalGap_of_some hbu hbv,
    ordinalGap_of_some hbv hbu, ordinalGap_some]
  rcases lt_trichotomy (y u) (y v) with hlt | heq | hgt
  · simp [hlt, hr]
  · simp [heq, hr]
    norm_num
  · simp [hgt, hgt.not_gt, hgt.ne', hr]
    norm_num

/-- Non-vacuity and sharpness witness: strictly opposite complete rankings on `Fin 3` achieve
`npksDist b₁ b₂ = 1`. -/
theorem npksDist_reverse_eq_one :
    let b₁ : Fin 3 → Option ℕ := fun i ↦ some i.val
    let b₂ : Fin 3 → Option ℕ := fun i ↦ some (2 - i.val)
    npksDist b₁ b₂ = 1 := by
  intro b₁ b₂
  rw [npksDist_def]
  have hdom : commonDomain b₁ b₂ = Finset.univ := by
    ext i; simp [b₁, b₂]
  rw [hdom, Finset.card_univ, Fintype.card_fin]
  have hc : npksConst 3 = (6 : ℝ)⁻¹ := by
    rw [npksConst_def]
    norm_num
  rw [hc]
  have hsum :
      (∑ i : Fin 3, ∑ j : Fin 3,
        (1 / 2 : ℝ) * |((ordinalGap b₁ i j : ℝ) - (ordinalGap b₂ i j : ℝ))|) = 6 := by
    simp only [Fin.sum_univ_three]
    norm_num [b₁, b₂, ordinalGap_def, ordinalSign_def]
  rw [hsum]
  norm_num

/-- Convexified piecewise-linear Kemeny–Snell penalty function `h(s, z)` matching
`1/2 * |sign(z) - s|` on `z ∈ {-1, 0, 1}` and providing a convex upper bound on integers. -/
noncomputable def npksConvexPenalty (s : SignType) (z : ℝ) : ℝ :=
  match s with
  | .neg => max 0 ((z + 1) / 2)
  | .zero => max (-z / 2) (z / 2)
  | .pos => max ((1 - z) / 2) 0

lemma npksConvexPenalty_def (s : SignType) (z : ℝ) :
    npksConvexPenalty s z =
      match s with
      | .neg => max 0 ((z + 1) / 2)
      | .zero => max (-z / 2) (z / 2)
      | .pos => max ((1 - z) / 2) 0 := by
  rw [npksConvexPenalty.eq_def]
  rfl

theorem npksConvexPenalty_nonneg (s : SignType) (z : ℝ) : 0 ≤ npksConvexPenalty s z := by
  rw [npksConvexPenalty_def]
  cases s with
  | neg => exact le_max_left _ _
  | zero =>
    by_cases hz : 0 ≤ z
    · exact le_trans (by linarith) (le_max_right (-z / 2) (z / 2))
    · exact le_trans (by linarith) (le_max_left (-z / 2) (z / 2))
  | pos => exact le_max_right _ _

private lemma convexOn_max {f g : ℝ → ℝ} (hf : ConvexOn ℝ Set.univ f)
    (hg : ConvexOn ℝ Set.univ g) : ConvexOn ℝ Set.univ (fun z ↦ max (f z) (g z)) :=
  ⟨convex_univ, fun _ hx _ hy _ _ ha hb hab ↦ max_le
    ((hf.2 hx hy ha hb hab).trans (add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) ha)
      (mul_le_mul_of_nonneg_left (le_max_left _ _) hb)))
    ((hg.2 hx hy ha hb hab).trans (add_le_add (mul_le_mul_of_nonneg_left (le_max_right _ _) ha)
      (mul_le_mul_of_nonneg_left (le_max_right _ _) hb)))⟩

/-- The piecewise-linear penalty `npksConvexPenalty s` is convex on `ℝ` for every `s`. -/
theorem convexOn_npksConvexPenalty (s : SignType) : ConvexOn ℝ Set.univ (npksConvexPenalty s) := by
  have hconst : ∀ c : ℝ, ConvexOn ℝ Set.univ (fun _ : ℝ ↦ c) := fun c ↦ convexOn_const c convex_univ
  have hlin : ∀ a b : ℝ, ConvexOn ℝ Set.univ (fun z : ℝ ↦ a * z + b) := fun a b ↦ by
    refine ⟨convex_univ, fun x _ y _ u v _ _ huv ↦ ?_⟩
    have heq : a * (u * x + v * y) + b = u * (a * x + b) + v * (a * y + b) := by
      calc a * (u * x + v * y) + b = a * (u * x + v * y) + (u + v) * b := by rw [huv, one_mul]
        _ = u * (a * x + b) + v * (a * y + b) := by ring
    dsimp only
    exact heq.le
  cases s with
  | neg =>
    have heq : npksConvexPenalty .neg =
        fun z : ℝ ↦ max (0 : ℝ) ((1 / 2 : ℝ) * z + 1 / 2) := by
      funext z
      rw [npksConvexPenalty_def]
      dsimp only
      congr 1
      ring
    rw [heq]
    exact convexOn_max (hconst 0) (hlin (1 / 2) (1 / 2))
  | zero =>
    have heq : npksConvexPenalty .zero =
        fun z : ℝ ↦ max ((-1 / 2 : ℝ) * z + 0) ((1 / 2 : ℝ) * z + 0) := by
      funext z
      rw [npksConvexPenalty_def]
      dsimp only
      congr 1 <;> ring
    rw [heq]
    exact convexOn_max (hlin (-1 / 2) 0) (hlin (1 / 2) 0)
  | pos =>
    have heq : npksConvexPenalty .pos =
        fun z : ℝ ↦ max ((-1 / 2 : ℝ) * z + 1 / 2) (0 : ℝ) := by
      funext z
      rw [npksConvexPenalty_def]
      dsimp only
      congr 1
      ring
    rw [heq]
    exact convexOn_max (hlin (-1 / 2) (1 / 2)) (hconst 0)

/-- Exact agreement of `npksConvexPenalty s₁ (s₂ : ℝ)` with `(1 / 2) * |s₂ - s₁|` on `{-1, 0, 1}`.
-/
@[simp]
theorem npksConvexPenalty_eq_on_sign (s₁ s₂ : SignType) :
    npksConvexPenalty s₁ (s₂ : ℝ) = (1 / 2 : ℝ) * |(s₂ : ℝ) - (s₁ : ℝ)| := by
  cases s₁ <;> cases s₂ <;> simp [npksConvexPenalty_def] <;> norm_num

/-- On all integers `z : ℤ`, `npksConvexPenalty s (z : ℝ)` upper-bounds the exact discontinuous
rank-reversal penalty `(1 / 2) * |sign(z) - s|`. -/
theorem npksConvexPenalty_int_ge (s : SignType) (z : ℤ) :
    (1 / 2 : ℝ) * |((SignType.sign z : SignType) : ℝ) - (s : ℝ)| ≤
      npksConvexPenalty s (z : ℝ) := by
  have hneg : ((SignType.neg : SignType) : ℝ) = -1 := rfl
  have hzero : ((SignType.zero : SignType) : ℝ) = 0 := rfl
  have hpos : ((SignType.pos : SignType) : ℝ) = 1 := rfl
  rcases lt_trichotomy z 0 with hz | rfl | hz
  · have hz1 : (z : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hz
    rw [sign_neg hz, npksConvexPenalty_def, SignType.coe_neg, SignType.coe_one]
    cases s with
    | neg =>
      rw [hneg]
      refine le_max_of_le_left ?_
      norm_num
    | zero =>
      rw [hzero]
      refine le_max_of_le_left ?_
      norm_num
      linarith
    | pos =>
      rw [hpos]
      refine le_max_of_le_left ?_
      norm_num
      linarith
  · rw [sign_zero, npksConvexPenalty_def, Int.cast_zero, SignType.coe_zero]
    cases s with
    | neg =>
      rw [hneg]
      refine le_max_of_le_right ?_
      norm_num
    | zero =>
      rw [hzero]
      refine le_max_of_le_left ?_
      norm_num
    | pos =>
      rw [hpos]
      refine le_max_of_le_left ?_
      norm_num
  · have hz1 : (1 : ℝ) ≤ (z : ℝ) := by exact_mod_cast Int.add_one_le_of_lt hz
    rw [sign_pos hz, npksConvexPenalty_def, SignType.coe_one]
    cases s with
    | neg =>
      rw [hneg]
      refine le_max_of_le_right ?_
      norm_num
      linarith
    | zero =>
      rw [hzero]
      refine le_max_of_le_right ?_
      norm_num
      linarith
    | pos =>
      rw [hpos]
      refine le_max_of_le_right ?_
      norm_num

end NPKS

end PaperLib.SocialChoice

end
