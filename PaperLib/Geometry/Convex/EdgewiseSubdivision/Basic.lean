module

public import PaperLib.AlgebraicTopology.SimplicialComplex.KuhnTriangulation.Grid
public import PaperLib.LinearAlgebra.AffineSpace.SimplexChart
public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Data.Fin.Tuple.Sort

/-!
# Combinatorial and Affine Structure of Edgewise Simplex Subdivisions

Combinatorial color-scheme parametrization, cumulative grid vertex enumeration, cumulative
difference-vector coordinates, and subsimplex geometry of the Edelsbrunner--Grayson edgewise
$n$-subdivision of a $d$-simplex $s$ (H. Edelsbrunner and D. R. Grayson, *Edgewise subdivision of
a simplex*, Discrete Comput. Geom. 24 (2000), 707--719), built on `Affine.Simplex`,
`Affine.Simplex.closedSimplex`, `CumulativeGridPoint`, and `IsGridKuhnSimplex`:

- **Color-scheme parametrization** (`edgewiseSortPerm`, `edgewisePerm`, `edgewiseBase`,
  `colorSchemeOfGridKuhnSimplex`, `gridKuhnSimplexEquivColorScheme`, `card_gridKuhnSimplex`):
  explicit equivalence between color schemes $\chi : \mathrm{Fin}(d) \to \mathrm{Fin}(n)$ and grid
  Kuhn $d$-simplices $(b, \pi)$ at resolution $n$, yielding exact count $n^d$.
- **Cumulative grid vertices and stars-and-bars count** (`cumulativeGridPointEquivPowersetCard`,
  `card_cumulativeGridPoint`, `affineCombination_kuhnToSimplex_eq`,
  `iUnion_range_edgewiseSubsimplex_points`, `ncard_iUnion_range_edgewiseSubsimplex_points`):
  equivalence between $V_{d, n}$ and $d$-element subsets of $\mathrm{Fin}(n + d)$ of cardinality
  $\binom{n + d}{d}$, cumulative difference expansion on $s$, and identification of the union of
  subsimplex vertex sets with the embedded cumulative grid.
- **Edelsbrunner--Grayson subsimplices and difference vectors** (`edgewiseSubsimplex`,
  `edgewiseSubsimplex_points_succ_vsub_castSucc`, `extremePoints_closedSimplex`,
  `edgewiseSubsimplex_closedSimplex_injective`, `edgewiseSubsimplices`,
  `edgewiseSubdivisionFinset`, `mem_closedSimplex_iff_exists_monotone`): consecutive subsimplex
  vertex differences equal scaled permuted consecutive differences
  $n^{-1}(p_{\pi(k)} - p_{\pi(k) + 1})$ of $s$, yielding affine independence, monotone cumulative
  coordinate characterization of $\Delta(s)$, and injectivity of closed subsimplices.

## Main declarations

- `Affine.Simplex.isGridKuhnSimplex_iff_monotone_and_bounds`,
  `Affine.Simplex.colorSchemeOfGridKuhnSimplex`, `Affine.Simplex.edgewiseSortPerm`,
  `Affine.Simplex.edgewisePerm`, `Affine.Simplex.edgewiseBase`,
  `Affine.Simplex.isGridKuhnSimplex_of_colorScheme`,
  `Affine.Simplex.gridKuhnSimplexEquivColorScheme`, `Affine.Simplex.card_gridKuhnSimplex`.
- `Affine.Simplex.cumulativeGridPointEquivPowersetCard`, `Affine.Simplex.card_cumulativeGridPoint`,
  `Affine.Simplex.affineCombination_kuhnToSimplex_eq`,
  `Affine.Simplex.affineCombination_kuhnToSimplex_injective`,
  `Affine.Simplex.mem_closedSimplex_iff_exists_monotone`.
- `Affine.Simplex.affineIndependent_iff_linearIndependent_castSucc_sub_succ`,
  `Affine.Simplex.linearIndependent_points_castSucc_sub_succ`, `Affine.Simplex.edgewiseSubsimplex`,
  `Affine.Simplex.edgewiseSubsimplex_points_succ_vsub_castSucc`,
  `Affine.Simplex.extremePoints_closedSimplex`,
  `Affine.Simplex.edgewiseSubsimplex_closedSimplex_injective`,
  `Affine.Simplex.edgewiseSubsimplices`, `Affine.Simplex.edgewiseSubdivisionFinset`,
  `Affine.Simplex.iUnion_range_edgewiseSubsimplex_points`,
  `Affine.Simplex.ncard_iUnion_range_edgewiseSubsimplex_points`.

## References

* Ye-Chao Liu, Jannis Halbey, Sebastian Pokutta, Sébastien Designolle, *Unified Toolbox for
  Multipartite Entanglement Certification*, arXiv:2507.17435 (2026) (source licensed under CC BY
  4.0).
-/

public section

open Function Set

namespace Affine.Simplex

/-! ### 1. Color-scheme parametrization of grid Kuhn simplices -/

section ColorScheme

/-- Explicit order-and-bound characterization of `IsGridKuhnSimplex d n b π`: `b` is monotone with
coordinates in `[0, n - 1]`, and `π⁻¹` strictly reverses tied indices of `b`. -/
theorem isGridKuhnSimplex_iff_monotone_and_bounds {d n : ℕ} {b : Fin d → ℤ}
    {π : Equiv.Perm (Fin d)} :
    IsGridKuhnSimplex d n b π ↔
      Monotone b ∧ (∀ r : Fin d, 0 ≤ b r ∧ b r + 1 ≤ (n : ℤ)) ∧
        ∀ ⦃r₁ r₂ : Fin d⦄, r₁ < r₂ → b r₁ = b r₂ → π.symm r₂ < π.symm r₁ := by
  constructor
  · intro h
    have h0 := h 0; have hlast := h (Fin.last d)
    simp only [isCumulativeGridPoint_iff, kuhnVertex_zero, kuhnVertex_last] at h0 hlast
    refine ⟨h0.1, fun r ↦ ⟨(h0.2 r).1, (hlast.2 r).2⟩, fun r₁ r₂ hr hbr ↦ ?_⟩
    have hk := (h (π.symm r₁).succ).1 hr.le
    simp only [kuhnVertex_apply, Fin.val_succ, hbr] at hk
    split_ifs at hk with hlt1 hlt2
    · exact lt_of_le_of_ne (Fin.le_def.mpr (Nat.lt_succ_iff.mp hlt2)) fun heq ↦
        hr.ne (π.symm.injective heq.symm)
    all_goals omega
  · rintro ⟨hmono, hbds, hties⟩ k
    rw [isCumulativeGridPoint_iff]
    refine ⟨fun r₁ r₂ hr ↦ ?_, fun r ↦ ?_⟩
    · rcases hr.eq_or_lt with rfl | hlt
      · exact le_rfl
      · rcases (hmono hr).lt_or_eq with hblt | hbeq
        · simp only [kuhnVertex_apply]; split_ifs <;> omega
        · have hπ : (π.symm r₂ : ℕ) < (π.symm r₁ : ℕ) := hties hlt hbeq
          simp only [kuhnVertex_apply, hbeq]; split_ifs <;> omega
    · have := hbds r; simp only [kuhnVertex_apply]; split_ifs <;> omega

/-- The Edelsbrunner--Grayson color scheme $\chi : \mathrm{Fin}(d) \to \mathrm{Fin}(n)$ of a grid
Kuhn $d$-simplex $(b, \pi)$ at resolution $n$, sending $j$ to
$b(\pi(j)) \in \{0, \dots, n - 1\}$. -/
def colorSchemeOfGridKuhnSimplex {d n : ℕ} {b : Fin d → ℤ} {π : Equiv.Perm (Fin d)}
    (h : IsGridKuhnSimplex d n b π) (j : Fin d) : Fin n :=
  ⟨(b (π j)).toNat, by have := (isGridKuhnSimplex_iff_monotone_and_bounds.mp h).2.1 (π j); omega⟩

/-- Definitional equation for `Affine.Simplex.colorSchemeOfGridKuhnSimplex`. -/
theorem colorSchemeOfGridKuhnSimplex_def {d n : ℕ} {b : Fin d → ℤ} {π : Equiv.Perm (Fin d)}
    (h : IsGridKuhnSimplex d n b π) (j : Fin d) :
    colorSchemeOfGridKuhnSimplex h j = ⟨(b (π j)).toNat, by
      have := (isGridKuhnSimplex_iff_monotone_and_bounds.mp h).2.1 (π j); omega⟩ := by rfl

/-- Underlying natural value of `Affine.Simplex.colorSchemeOfGridKuhnSimplex`. -/
@[simp, grind =] theorem val_colorSchemeOfGridKuhnSimplex {d n : ℕ} {b : Fin d → ℤ}
    {π : Equiv.Perm (Fin d)} (h : IsGridKuhnSimplex d n b π) (j : Fin d) :
    (colorSchemeOfGridKuhnSimplex h j : ℕ) = (b (π j)).toNat := by rfl

/-- Integer cast of `Affine.Simplex.colorSchemeOfGridKuhnSimplex` recovers $b(\pi(j))$. -/
@[grind =] theorem intCast_val_colorSchemeOfGridKuhnSimplex {d n : ℕ} {b : Fin d → ℤ}
    {π : Equiv.Perm (Fin d)} (h : IsGridKuhnSimplex d n b π) (j : Fin d) :
    ((colorSchemeOfGridKuhnSimplex h j : ℕ) : ℤ) = b (π j) := by
  have hb := (isGridKuhnSimplex_iff_monotone_and_bounds.mp h).2.1 (π j)
  rw [val_colorSchemeOfGridKuhnSimplex, Int.toNat_of_nonneg hb.1]

/-- The tie-breaking sorting permutation $\sigma_\chi \in \mathfrak{S}_d$ of a color scheme
$\chi : \mathrm{Fin}(d) \to \mathrm{Fin}(n)$, sorting $\chi$ into nondecreasing order while
breaking ties in strictly decreasing index order. -/
def edgewiseSortPerm {d n : ℕ} (χ : Fin d → Fin n) : Equiv.Perm (Fin d) :=
  Tuple.sort (fun j : Fin d ↦ toLex (χ j, OrderDual.toDual j))

/-- Definitional equation for `Affine.Simplex.edgewiseSortPerm`. -/
theorem edgewiseSortPerm_def {d n : ℕ} (χ : Fin d → Fin n) :
    edgewiseSortPerm χ = Tuple.sort (fun j : Fin d ↦ toLex (χ j, OrderDual.toDual j)) := by rfl

/-- The Kuhn permutation $\pi_\chi = \sigma_\chi^{-1} \in \mathfrak{S}_d$ associated to a color
scheme $\chi : \mathrm{Fin}(d) \to \mathrm{Fin}(n)$. -/
def edgewisePerm {d n : ℕ} (χ : Fin d → Fin n) : Equiv.Perm (Fin d) := (edgewiseSortPerm χ).symm

/-- Definitional equation for `Affine.Simplex.edgewisePerm`. -/
theorem edgewisePerm_def {d n : ℕ} (χ : Fin d → Fin n) :
    edgewisePerm χ = (edgewiseSortPerm χ).symm := by rfl

/-- The inverse of `Affine.Simplex.edgewisePerm` is `Affine.Simplex.edgewiseSortPerm`. -/
@[simp, grind =] theorem edgewisePerm_symm {d n : ℕ} (χ : Fin d → Fin n) :
    (edgewisePerm χ).symm = edgewiseSortPerm χ := by rfl

/-- The monotone base tuple $b_\chi : \mathrm{Fin}(d) \to \mathbb{Z}$ associated to a color scheme
$\chi : \mathrm{Fin}(d) \to \mathrm{Fin}(n)$, given by $b_\chi(r) = \chi(\sigma_\chi(r))$. -/
def edgewiseBase {d n : ℕ} (χ : Fin d → Fin n) (r : Fin d) : ℤ :=
  ((χ (edgewiseSortPerm χ r) : ℕ) : ℤ)

/-- Definitional equation for `Affine.Simplex.edgewiseBase`. -/
theorem edgewiseBase_def {d n : ℕ} (χ : Fin d → Fin n) :
    edgewiseBase χ = fun r ↦ ((χ (edgewiseSortPerm χ r) : ℕ) : ℤ) := by rfl

/-- Coordinate evaluation of `Affine.Simplex.edgewiseBase`. -/
@[simp, grind =] theorem edgewiseBase_apply {d n : ℕ} (χ : Fin d → Fin n) (r : Fin d) :
    edgewiseBase χ r = ((χ (edgewiseSortPerm χ r) : ℕ) : ℤ) := by rfl

/-- Evaluating `edgewiseBase χ` along `edgewisePerm χ` recovers $\chi(j)$. -/
@[grind =] theorem edgewiseBase_edgewisePerm_apply {d n : ℕ} (χ : Fin d → Fin n) (j : Fin d) :
    edgewiseBase χ (edgewisePerm χ j) = ((χ j : ℕ) : ℤ) := by
  simp [edgewiseBase_apply, edgewisePerm_def]

private lemma strictMono_comp_perm_of_monotone_lex {α : Type*} [PartialOrder α] {d : ℕ}
    (f : Fin d → α) (σ : Equiv.Perm (Fin d))
    (hm : Monotone ((fun j : Fin d ↦ toLex (f j, OrderDual.toDual j)) ∘ σ)) :
    StrictMono ((fun j : Fin d ↦ toLex (f j, OrderDual.toDual j)) ∘ σ) := by
  refine hm.strictMono_of_injective fun r₁ r₂ h ↦ ?_
  exact σ.injective (OrderDual.toDual.injective (congrArg Prod.snd (congrArg ofLex h)))

private lemma strictMono_lex_comp_edgewiseSortPerm {d n : ℕ} (χ : Fin d → Fin n) :
    StrictMono ((fun j : Fin d ↦ toLex (χ j, OrderDual.toDual j)) ∘ edgewiseSortPerm χ) := by
  rw [edgewiseSortPerm_def]
  exact strictMono_comp_perm_of_monotone_lex χ _
    (Tuple.monotone_sort (fun j : Fin d ↦ toLex (χ j, OrderDual.toDual j)))

/-- For every color scheme $\chi$, the base tuple `edgewiseBase χ` is monotone. -/
theorem monotone_edgewiseBase {d n : ℕ} (χ : Fin d → Fin n) : Monotone (edgewiseBase χ) :=
  fun _ _ hr ↦ Int.ofNat_le.mpr
    (Prod.Lex.monotone_fst _ _ (Tuple.monotone_sort (fun j ↦ toLex (χ j, OrderDual.toDual j)) hr))

/-- Every coordinate of `edgewiseBase χ` is nonnegative. -/
theorem edgewiseBase_nonneg {d n : ℕ} (χ : Fin d → Fin n) (r : Fin d) : 0 ≤ edgewiseBase χ r := by
  rw [edgewiseBase_apply]; exact Nat.cast_nonneg _

/-- Every coordinate of `edgewiseBase χ` satisfies `edgewiseBase χ r + 1 ≤ n`. -/
theorem edgewiseBase_add_one_le {d n : ℕ} (χ : Fin d → Fin n) (r : Fin d) :
    edgewiseBase χ r + 1 ≤ (n : ℤ) := by
  rw [edgewiseBase_apply]; have := (χ (edgewiseSortPerm χ r)).isLt; omega

/-- Every color scheme $\chi : \mathrm{Fin}(d) \to \mathrm{Fin}(n)$ determines a valid grid Kuhn
$d$-simplex `(edgewiseBase χ, edgewisePerm χ)` at resolution $n$. -/
theorem isGridKuhnSimplex_of_colorScheme {d n : ℕ} (χ : Fin d → Fin n) :
    IsGridKuhnSimplex d n (edgewiseBase χ) (edgewisePerm χ) := by
  rw [isGridKuhnSimplex_iff_monotone_and_bounds]
  refine ⟨monotone_edgewiseBase χ,
    fun r ↦ ⟨edgewiseBase_nonneg χ r, edgewiseBase_add_one_le χ r⟩, fun r₁ r₂ hr hbr ↦ ?_⟩
  have hsm := strictMono_lex_comp_edgewiseSortPerm χ hr
  rw [Function.comp_apply, Function.comp_apply, Prod.Lex.toLex_lt_toLex] at hsm
  have hχeq : χ (edgewiseSortPerm χ r₁) = χ (edgewiseSortPerm χ r₂) :=
    Fin.ext (by simpa [edgewiseBase_apply] using hbr)
  exact (hsm.resolve_left fun hlt ↦ hlt.ne hχeq).2

/-- Extracting the color scheme of `(edgewiseBase χ, edgewisePerm χ)` recovers $\chi$. -/
@[simp] theorem colorSchemeOfGridKuhnSimplex_of_colorScheme {d n : ℕ} (χ : Fin d → Fin n) :
    colorSchemeOfGridKuhnSimplex (isGridKuhnSimplex_of_colorScheme χ) = χ := by
  ext j; rw [val_colorSchemeOfGridKuhnSimplex, edgewiseBase_edgewisePerm_apply, Int.toNat_natCast]

/-- Reconstructing `edgewisePerm` from `colorSchemeOfGridKuhnSimplex h` recovers $\pi$. -/
@[simp] theorem edgewisePerm_colorSchemeOfGridKuhnSimplex {d n : ℕ} {b : Fin d → ℤ}
    {π : Equiv.Perm (Fin d)} (h : IsGridKuhnSimplex d n b π) :
    edgewisePerm (colorSchemeOfGridKuhnSimplex h) = π := by
  obtain ⟨hmono, _, hties⟩ := isGridKuhnSimplex_iff_monotone_and_bounds.mp h
  let χ := colorSchemeOfGridKuhnSimplex h
  let g : Fin d → Fin n ×ₗ (Fin d)ᵒᵈ := fun j ↦ toLex (χ j, OrderDual.toDual j)
  suffices hsort : π.symm = Tuple.sort g by
    rw [edgewisePerm_def, edgewiseSortPerm_def, ← hsort, Equiv.symm_symm]
  have hg_sm : StrictMono (g ∘ π.symm) := fun r₁ r₂ hr ↦ by
    simp only [g, Function.comp_apply, Prod.Lex.toLex_lt_toLex]
    have h1 : ((χ (π.symm r₁) : ℕ) : ℤ) = b r₁ := by
      simpa [χ] using intCast_val_colorSchemeOfGridKuhnSimplex h (π.symm r₁)
    have h2 : ((χ (π.symm r₂) : ℕ) : ℤ) = b r₂ := by
      simpa [χ] using intCast_val_colorSchemeOfGridKuhnSimplex h (π.symm r₂)
    rcases (hmono hr.le).lt_or_eq with hlt | heq
    · left; rw [← Fin.val_fin_lt]; omega
    · right; exact ⟨Fin.ext (by omega), hties hr heq⟩
  exact Tuple.eq_sort_iff.mpr ⟨hg_sm.monotone, fun _ _ _ hge ↦
    (OrderDual.toDual.injective (congrArg Prod.snd (congrArg ofLex hge))).le⟩

/-- Reconstructing `edgewiseBase` from `colorSchemeOfGridKuhnSimplex h` recovers $b$. -/
@[simp] theorem edgewiseBase_colorSchemeOfGridKuhnSimplex {d n : ℕ} {b : Fin d → ℤ}
    {π : Equiv.Perm (Fin d)} (h : IsGridKuhnSimplex d n b π) :
    edgewiseBase (colorSchemeOfGridKuhnSimplex h) = b := by
  ext r
  have hsymm : edgewiseSortPerm (colorSchemeOfGridKuhnSimplex h) = π.symm := by
    rw [← edgewisePerm_symm, edgewisePerm_colorSchemeOfGridKuhnSimplex h]
  rw [edgewiseBase_apply, hsymm, intCast_val_colorSchemeOfGridKuhnSimplex, π.apply_symm_apply]

/-- Canonical equivalence between grid Kuhn $d$-simplices at resolution $n$ and color schemes
$\chi : \mathrm{Fin}(d) \to \mathrm{Fin}(n)$. -/
def gridKuhnSimplexEquivColorScheme (d n : ℕ) :
    { p : (Fin d → ℤ) × Equiv.Perm (Fin d) // IsGridKuhnSimplex d n p.1 p.2 } ≃
      (Fin d → Fin n) where
  toFun p := colorSchemeOfGridKuhnSimplex p.property
  invFun χ := ⟨(edgewiseBase χ, edgewisePerm χ), isGridKuhnSimplex_of_colorScheme χ⟩
  left_inv p := Subtype.ext (Prod.ext (edgewiseBase_colorSchemeOfGridKuhnSimplex p.property)
    (edgewisePerm_colorSchemeOfGridKuhnSimplex p.property))
  right_inv χ := colorSchemeOfGridKuhnSimplex_of_colorScheme χ

/-- Definitional equation for `Affine.Simplex.gridKuhnSimplexEquivColorScheme`. -/
theorem gridKuhnSimplexEquivColorScheme_def (d n : ℕ) :
    (gridKuhnSimplexEquivColorScheme d n : _ → Fin d → Fin n) =
      fun p ↦ colorSchemeOfGridKuhnSimplex p.property := by rfl

/-- Forward application of `Affine.Simplex.gridKuhnSimplexEquivColorScheme`. -/
@[simp, grind =] theorem gridKuhnSimplexEquivColorScheme_apply {d n : ℕ}
    (p : { p : (Fin d → ℤ) × Equiv.Perm (Fin d) // IsGridKuhnSimplex d n p.1 p.2 }) :
    gridKuhnSimplexEquivColorScheme d n p = colorSchemeOfGridKuhnSimplex p.property := by rfl

/-- Inverse application of `Affine.Simplex.gridKuhnSimplexEquivColorScheme`. -/
@[simp, grind =] theorem gridKuhnSimplexEquivColorScheme_symm_apply {d n : ℕ} (χ : Fin d → Fin n) :
    (gridKuhnSimplexEquivColorScheme d n).symm χ =
      ⟨(edgewiseBase χ, edgewisePerm χ), isGridKuhnSimplex_of_colorScheme χ⟩ := by rfl

/-- Finite type structure on grid Kuhn $d$-simplices at resolution $n$. -/
instance instFintypeGridKuhnSimplex (d n : ℕ) :
    Fintype { p : (Fin d → ℤ) × Equiv.Perm (Fin d) // IsGridKuhnSimplex d n p.1 p.2 } :=
  Fintype.ofEquiv (Fin d → Fin n) (gridKuhnSimplexEquivColorScheme d n).symm

/-- The number of grid Kuhn $d$-simplices at resolution $n$ equals $n^d$. -/
@[simp] theorem card_gridKuhnSimplex (d n : ℕ) :
    Fintype.card { p : (Fin d → ℤ) × Equiv.Perm (Fin d) // IsGridKuhnSimplex d n p.1 p.2 } =
      n ^ d := by
  rw [Fintype.card_congr (gridKuhnSimplexEquivColorScheme d n), Fintype.card_fun,
    Fintype.card_fin, Fintype.card_fin]

end ColorScheme

/-! ### 2. Stars-and-bars count of cumulative grid points -/

section CumulativeGridCount

private lemma strictMono_shift_of_cumulativeGridPoint {d n : ℕ} (z : CumulativeGridPoint d n) :
    StrictMono (fun r : Fin d ↦ (⟨(z.val r).toNat + (r : ℕ), by
      have := z.property.2 r; have := r.isLt; omega⟩ : Fin (n + d))) := by
  intro r₁ r₂ hr
  rw [← Fin.val_fin_lt]; dsimp only
  have hmono := z.property.1 hr.le; have hb1 := (z.property.2 r₁).1; have hb2 := (z.property.2 r₂).1
  have hr' : (r₁ : ℕ) < (r₂ : ℕ) := hr
  omega

private lemma nat_sub_mono_of_strictMono {d m : ℕ} {e : Fin d → Fin m} (he : StrictMono e) :
    ∀ ⦃r₁ r₂ : Fin d⦄, r₁ ≤ r₂ → ((e r₁ : ℕ) : ℤ) - (r₁ : ℤ) ≤ ((e r₂ : ℕ) : ℤ) - (r₂ : ℤ) := by
  intro r₁ r₂ hr
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (Fin.le_def.mp hr)
  induction k generalizing r₂ with
  | zero => rw [show r₁ = r₂ from Fin.ext (by omega)]
  | succ k ih =>
    let r' : Fin d := ⟨(r₁ : ℕ) + k, by have := r₂.isLt; omega⟩
    have hr1 : r₁ ≤ r' := Fin.le_def.mpr (Nat.le_add_right _ _)
    have hstep := ih hr1 rfl
    have helt : (e r' : ℕ) < (e r₂ : ℕ) :=
      he (Fin.lt_def.mpr (by change (r₁ : ℕ) + k < (r₂ : ℕ); omega))
    have hr'_val : (r' : ℕ) = (r₁ : ℕ) + k := rfl
    omega

private lemma isCumulativeGridPoint_of_orderEmb {d n : ℕ} (e : Fin d ↪o Fin (n + d)) :
    IsCumulativeGridPoint d n (fun r : Fin d ↦ ((e r : ℕ) : ℤ) - (r : ℤ)) := by
  rw [isCumulativeGridPoint_iff]
  have hmono : Monotone (fun r : Fin d ↦ ((e r : ℕ) : ℤ) - (r : ℤ)) :=
    nat_sub_mono_of_strictMono e.strictMono
  refine ⟨hmono, fun r ↦ ⟨?_, ?_⟩⟩
  · let r0 : Fin d := ⟨0, pos_of_gt r.isLt⟩
    have hbase : (0 : ℤ) ≤ ((e r0 : ℕ) : ℤ) - (r0 : ℤ) := by
      change (0 : ℤ) ≤ ((e r0 : ℕ) : ℤ) - 0; omega
    exact hbase.trans (hmono (Fin.le_def.mpr (Nat.zero_le _)))
  · let rlast : Fin d := ⟨d - 1, by have := r.isLt; omega⟩
    have hrl : r ≤ rlast := Fin.le_def.mpr (Nat.le_sub_one_of_lt r.isLt)
    have htop : ((e r : ℕ) : ℤ) - (r : ℤ) ≤ ((e rlast : ℕ) : ℤ) - (rlast : ℤ) := hmono hrl
    have helast := (e rlast).isLt
    have hrl_val : (rlast : ℕ) = d - 1 := rfl
    have := r.isLt
    omega

/-- Stars-and-bars equivalence between cumulative grid points `CumulativeGridPoint d n` and
$d$-element subsets of `Fin (n + d)`, sending $z$ to
$\{z(r) + r \mid r \in \mathrm{Fin}(d)\}$. -/
def cumulativeGridPointEquivPowersetCard (d n : ℕ) :
    CumulativeGridPoint d n ≃
      Finset.powersetCard d (Finset.univ : Finset (Fin (n + d))) where
  toFun z :=
    let f : Fin d → Fin (n + d) := fun r ↦
      ⟨(z.val r).toNat + (r : ℕ), by have := z.property.2 r; have := r.isLt; omega⟩
    ⟨Finset.univ.image f, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by
      rw [Finset.card_image_of_injective _ (strictMono_shift_of_cumulativeGridPoint z).injective,
        Finset.card_fin]⟩⟩
  invFun S :=
    let e := S.val.orderEmbOfFin (Finset.mem_powersetCard.mp S.property).2
    ⟨fun r ↦ ((e r : ℕ) : ℤ) - (r : ℤ), isCumulativeGridPoint_of_orderEmb e⟩
  left_inv z := by
    let f : Fin d → Fin (n + d) := fun r ↦
      ⟨(z.val r).toNat + (r : ℕ), by have := z.property.2 r; have := r.isLt; omega⟩
    have hcard : (Finset.univ.image f).card = d := by
      rw [Finset.card_image_of_injective _ (strictMono_shift_of_cumulativeGridPoint z).injective,
        Finset.card_fin]
    have huniq : f = (Finset.univ.image f).orderEmbOfFin hcard :=
      Finset.orderEmbOfFin_unique hcard (fun r ↦ Finset.mem_image_of_mem f (Finset.mem_univ r))
        (strictMono_shift_of_cumulativeGridPoint z)
    ext r
    change (((Finset.univ.image f).orderEmbOfFin hcard r : ℕ) : ℤ) - (r : ℤ) = z.val r
    rw [← huniq]; have := (z.property.2 r).1; dsimp [f]; omega
  right_inv S := by
    let hcard : S.val.card = d := (Finset.mem_powersetCard.mp S.property).2
    let e := S.val.orderEmbOfFin hcard
    ext a
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨r, rfl⟩
      have hge : (0 : ℤ) ≤ ((e r : ℕ) : ℤ) - (r : ℤ) :=
        ((isCumulativeGridPoint_of_orderEmb e).2 r).1
      have heq : (⟨(((e r : ℕ) : ℤ) - (r : ℤ)).toNat + (r : ℕ),
          by have := (e r).isLt; omega⟩ : Fin (n + d)) = e r := by
        ext; dsimp; omega
      rw [heq]
      exact Finset.orderEmbOfFin_mem S.val hcard r
    · intro ha
      have hmem : a ∈ Set.range e := by rwa [Finset.range_orderEmbOfFin]
      obtain ⟨r, rfl⟩ := hmem
      refine ⟨r, ?_⟩
      have hge : (0 : ℤ) ≤ ((e r : ℕ) : ℤ) - (r : ℤ) :=
        ((isCumulativeGridPoint_of_orderEmb e).2 r).1
      ext; dsimp [e] at hge ⊢; omega

/-- Definitional equation for the underlying map of
`Affine.Simplex.cumulativeGridPointEquivPowersetCard`. -/
theorem cumulativeGridPointEquivPowersetCard_def (d n : ℕ) (z : CumulativeGridPoint d n) :
    (cumulativeGridPointEquivPowersetCard d n z).val =
      Finset.univ.image (fun r : Fin d ↦
        (⟨(z.val r).toNat + (r : ℕ), by
          have := z.property.2 r; have := r.isLt; omega⟩ : Fin (n + d))) := by
  rfl

/-- The cumulative simplex grid $V_{d, n}$ has cardinality $\binom{n + d}{d}$. -/
@[simp] theorem card_cumulativeGridPoint (d n : ℕ) :
    Fintype.card (CumulativeGridPoint d n) = (n + d).choose d := by
  rw [Fintype.card_congr (cumulativeGridPointEquivPowersetCard d n), Fintype.card_coe,
    Finset.card_powersetCard, Finset.card_fin]

end CumulativeGridCount

/-! ### 3. Cumulative difference coordinates and Edelsbrunner--Grayson subsimplices -/

section Subsimplices

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

private def realExtendedCoord {d : ℕ} (u : Fin d → ℝ) : Fin (d + 2) → ℝ :=
  Fin.cons 0 (Fin.snoc (α := fun _ ↦ ℝ) u 1)

private lemma realExtendedCoord_zero {d : ℕ} (u : Fin d → ℝ) : realExtendedCoord u 0 = 0 :=
  Fin.cons_zero 0 _

private lemma realExtendedCoord_succ_castSucc {d : ℕ} (u : Fin d → ℝ) (r : Fin d) :
    realExtendedCoord u r.castSucc.succ = u r := by
  rw [realExtendedCoord, Fin.cons_succ, Fin.snoc_castSucc]

private lemma realExtendedCoord_last {d : ℕ} (u : Fin d → ℝ) :
    realExtendedCoord u (Fin.last (d + 1)) = 1 := by
  rw [← Fin.succ_last, realExtendedCoord, Fin.cons_succ, Fin.snoc_last]

private def cumulWeights {d : ℕ} (u : Fin d → ℝ) (i : Fin (d + 1)) : ℝ :=
  realExtendedCoord u i.succ - realExtendedCoord u i.castSucc

private def partialSumWeights {d : ℕ} (w : Fin (d + 1) → ℝ) (r : Fin d) : ℝ :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin (d + 1) ↦ (i : ℕ) ≤ (r : ℕ)), w i

private lemma fin_sum_succ_sub_castSucc_real {G : Type*} [AddCommGroup G] :
    ∀ {m : ℕ} (f : Fin (m + 1) → G),
      (∑ i : Fin m, (f i.succ - f i.castSucc)) = f (Fin.last m) - f 0
  | 0, _ => by simp
  | m + 1, f => by
    rw [Fin.sum_univ_castSucc]
    have ih := fin_sum_succ_sub_castSucc_real (fun i : Fin (m + 1) ↦ f i.castSucc)
    have hcongr : (∑ i : Fin m, (f i.castSucc.succ - f i.castSucc.castSucc)) =
        ∑ i : Fin m, (f i.succ.castSucc - f i.castSucc.castSucc) :=
      Finset.sum_congr rfl fun i _ ↦ by rw [Fin.castSucc_succ]
    rw [hcongr, ih, Fin.castSucc_zero, Fin.succ_last]; abel

private lemma sum_cumulWeights {d : ℕ} (u : Fin d → ℝ) :
    ∑ i : Fin (d + 1), cumulWeights u i = 1 := by
  simp_rw [cumulWeights]
  rw [fin_sum_succ_sub_castSucc_real, realExtendedCoord_last, realExtendedCoord_zero, sub_zero]

private lemma cumulWeights_nonneg_iff {d : ℕ} {u : Fin d → ℝ} :
    (∀ i : Fin (d + 1), 0 ≤ cumulWeights u i) ↔
      Monotone u ∧ ∀ r : Fin d, 0 ≤ u r ∧ u r ≤ 1 := by
  have hmono : (∀ i : Fin (d + 1), 0 ≤ cumulWeights u i) ↔ Monotone (realExtendedCoord u) := by
    rw [Fin.monotone_iff_le_succ]
    exact forall_congr' fun i ↦ ⟨fun h ↦ by simp only [cumulWeights] at h; linarith,
      fun h ↦ by simp only [cumulWeights]; linarith⟩
  rw [hmono]
  constructor
  · intro hm
    refine ⟨fun r₁ r₂ hr ↦ ?_, fun r ↦ ⟨?_, ?_⟩⟩
    · simpa [realExtendedCoord_succ_castSucc] using
        hm (Fin.succ_le_succ_iff.mpr (Fin.castSucc_le_castSucc_iff.mpr hr))
    · simpa [realExtendedCoord_zero, realExtendedCoord_succ_castSucc] using
        hm (Fin.zero_le r.castSucc.succ)
    · have h := hm (Fin.succ_le_succ_iff.mpr (Fin.le_last r.castSucc))
      rwa [realExtendedCoord_succ_castSucc, Fin.succ_last, realExtendedCoord_last] at h
  · rintro ⟨hmu, hbds⟩ a b hab
    cases a using Fin.cases with
    | zero =>
      cases b using Fin.cases with
      | zero => exact le_rfl
      | succ b' =>
        cases b' using Fin.lastCases with
        | last =>
          rw [realExtendedCoord_zero, Fin.succ_last, realExtendedCoord_last]
          norm_num
        | cast r =>
          rw [realExtendedCoord_zero, realExtendedCoord_succ_castSucc]
          exact (hbds r).1
    | succ a' =>
      cases b using Fin.cases with
      | zero => exact absurd hab (not_le_of_gt (Fin.succ_pos a'))
      | succ b' =>
        have hab' : a' ≤ b' := Fin.succ_le_succ_iff.mp hab
        cases a' using Fin.lastCases with
        | last => rw [← le_antisymm (Fin.le_last b') hab']
        | cast r₁ =>
          cases b' using Fin.lastCases with
          | last =>
            rw [realExtendedCoord_succ_castSucc, Fin.succ_last, realExtendedCoord_last]
            exact (hbds r₁).2
          | cast r₂ =>
            rw [realExtendedCoord_succ_castSucc, realExtendedCoord_succ_castSucc]
            exact hmu (Fin.castSucc_le_castSucc_iff.mp hab')

private lemma partialSumWeights_cumulWeights {d : ℕ} (u : Fin d → ℝ) :
    partialSumWeights (cumulWeights u) = u := by
  ext r
  let m : ℕ := (r : ℕ) + 1
  have hm : m ≤ d + 1 := Nat.succ_le_of_lt (Nat.lt_succ_of_lt r.isLt)
  have hfilter : (Finset.univ.filter fun i : Fin (d + 1) ↦ (i : ℕ) ≤ (r : ℕ)) =
      Finset.univ.map (Fin.castLEOrderEmb hm).toEmbedding := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      RelEmbedding.coe_toEmbedding, Fin.coe_castLEOrderEmb]
    exact ⟨fun hi ↦ ⟨⟨i.val, Nat.lt_succ_of_le hi⟩, rfl⟩,
      fun ⟨j, hj⟩ ↦ hj ▸ Nat.lt_succ_iff.mp j.isLt⟩
  rw [partialSumWeights, hfilter, Finset.sum_map]
  let f : Fin (m + 1) → ℝ :=
    fun j ↦ realExtendedCoord u (Fin.castLE (Nat.add_le_add_right hm 1) j)
  have hterm : ∀ j : Fin m,
      cumulWeights u ((Fin.castLEOrderEmb hm).toEmbedding j) = f j.succ - f j.castSucc :=
    fun _ ↦ rfl
  simp_rw [hterm]
  rw [fin_sum_succ_sub_castSucc_real, show f (Fin.last m) = u r by
    rw [show f (Fin.last m) = realExtendedCoord u (Fin.castLE _ (Fin.last m)) from rfl,
      show Fin.castLE (Nat.add_le_add_right hm 1) (Fin.last m) = r.castSucc.succ by ext; simp [m],
      realExtendedCoord_succ_castSucc], show f 0 = 0 from realExtendedCoord_zero u, sub_zero]

private lemma cumulWeights_partialSumWeights {d : ℕ} {w : Fin (d + 1) → ℝ} (hw : ∑ i, w i = 1) :
    cumulWeights (partialSumWeights w) = w := by
  ext i
  have hext : ∀ p : Fin (d + 2), realExtendedCoord (partialSumWeights w) p =
      ∑ j ∈ Finset.univ.filter (fun j : Fin (d + 1) ↦ (j : ℕ) < (p : ℕ)), w j := fun p ↦ by
    cases p using Fin.cases with
    | zero => simp [realExtendedCoord_zero]
    | succ p' =>
      cases p' using Fin.lastCases with
      | last =>
        rw [Fin.succ_last, realExtendedCoord_last]
        have hall : (Finset.univ.filter fun j : Fin (d + 1) ↦
            (j : ℕ) < (Fin.last (d + 1) : ℕ)) = Finset.univ := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, Fin.val_last, true_and, iff_true]
          exact j.isLt
        rw [hall, hw]
      | cast r => rw [realExtendedCoord_succ_castSucc, partialSumWeights]; simp
  rw [cumulWeights, hext i.succ, hext i.castSucc]
  have hsplit : (Finset.univ.filter fun j : Fin (d + 1) ↦ (j : ℕ) < (i.succ : ℕ)) =
      insert i (Finset.univ.filter fun j : Fin (d + 1) ↦ (j : ℕ) < (i.castSucc : ℕ)) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.val_succ,
      Fin.val_castSucc, Fin.ext_iff]; omega
  rw [hsplit, Finset.sum_insert (by simp), add_sub_cancel_right]

private lemma sum_cumulWeights_smul {d : ℕ} (u : Fin d → ℝ) (p : Fin (d + 1) → E) :
    ∑ i : Fin (d + 1), cumulWeights u i • p i =
      p (Fin.last d) + ∑ r : Fin d, u r • (p r.castSucc - p r.succ) := by
  simp_rw [cumulWeights, sub_smul, Finset.sum_sub_distrib]
  rw [Fin.sum_univ_castSucc (n := d) (fun i ↦ realExtendedCoord u i.succ • p i),
    Fin.sum_univ_succ (n := d) (fun i ↦ realExtendedCoord u i.castSucc • p i)]
  have hsucc : ∀ r : Fin d, realExtendedCoord u r.succ.castSucc = u r := fun r ↦ by
    rw [Fin.castSucc_succ, realExtendedCoord_succ_castSucc]
  simp_rw [realExtendedCoord_succ_castSucc, hsucc, Fin.succ_last, realExtendedCoord_last,
    Fin.castSucc_zero, realExtendedCoord_zero, one_smul, zero_smul, zero_add, smul_sub,
    Finset.sum_sub_distrib]
  abel

private lemma kuhnToSimplex_eq_cumulWeights {d n : ℕ} (hn : 1 ≤ n)
    (z : CumulativeGridPoint d n) :
    kuhnToSimplex z = cumulWeights (fun r : Fin d ↦ (z.val r : ℝ) / (n : ℝ)) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hext : ∀ p : Fin (d + 2), (kuhnExtendedCoord d n z.val p : ℝ) / (n : ℝ) =
      realExtendedCoord (fun r : Fin d ↦ (z.val r : ℝ) / (n : ℝ)) p := fun p ↦ by
    cases p using Fin.cases with
    | zero => simp [realExtendedCoord_zero]
    | succ p' =>
      cases p' using Fin.lastCases with
      | last =>
        rw [Fin.succ_last, kuhnExtendedCoord_last, Int.cast_natCast, realExtendedCoord_last,
          div_self hn0]
      | cast r => rw [kuhnExtendedCoord_succ_castSucc, realExtendedCoord_succ_castSucc]
  ext i
  rw [kuhnToSimplex_apply, kuhnBarycentricWeight_def, Int.cast_sub, sub_div, hext i.succ,
    hext i.castSucc, cumulWeights]

/-- Cumulative difference-vector expansion of the geometric grid embedding on a $d$-simplex $s$. -/
theorem affineCombination_kuhnToSimplex_eq {d n : ℕ} (s : Affine.Simplex ℝ E d) (hn : 1 ≤ n)
    (z : CumulativeGridPoint d n) :
    Finset.univ.affineCombination ℝ s.points (kuhnToSimplex z) =
      (∑ r : Fin d, ((z.val r : ℝ) / (n : ℝ)) • (s.points r.castSucc -ᵥ s.points r.succ)) +ᵥ
        s.points (Fin.last d) := by
  rw [s.affineCombination_univ_eq_sum_smul (sum_kuhnToSimplex hn z),
    kuhnToSimplex_eq_cumulWeights hn z, sum_cumulWeights_smul]
  simp only [vsub_eq_sub, vadd_eq_add, add_comm]

/-- Every embedded cumulative grid point belongs to the closed simplex $\Delta(s)$. -/
theorem affineCombination_kuhnToSimplex_mem_closedSimplex {d n : ℕ} (s : Affine.Simplex ℝ E d)
    (hn : 1 ≤ n) (z : CumulativeGridPoint d n) :
    Finset.univ.affineCombination ℝ s.points (kuhnToSimplex z) ∈ s.closedSimplex :=
  s.mem_closedSimplex_iff.mpr ⟨kuhnToSimplex z, kuhnToSimplex_nonneg z, sum_kuhnToSimplex hn z,
    (s.affineCombination_univ_eq_sum_smul (sum_kuhnToSimplex hn z)).symm⟩

/-- For $1 \le n$, the geometric embedding of `CumulativeGridPoint d n` into $\Delta(s)$ is
injective. -/
theorem affineCombination_kuhnToSimplex_injective {d n : ℕ} (s : Affine.Simplex ℝ E d)
    (hn : 1 ≤ n) :
    Injective (fun z : CumulativeGridPoint d n ↦
      Finset.univ.affineCombination ℝ s.points (kuhnToSimplex z)) := by
  intro z₁ z₂ h; dsimp only at h
  rw [s.affineCombination_univ_eq_sum_smul (sum_kuhnToSimplex hn z₁),
    s.affineCombination_univ_eq_sum_smul (sum_kuhnToSimplex hn z₂)] at h
  have hw := s.barycentric_coords_injective (sum_kuhnToSimplex hn z₁) (sum_kuhnToSimplex hn z₂) h
  rw [kuhnToSimplex_eq_cumulWeights hn z₁, kuhnToSimplex_eq_cumulWeights hn z₂] at hw
  have hu := congrArg partialSumWeights hw
  rw [partialSumWeights_cumulWeights, partialSumWeights_cumulWeights] at hu
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  ext r
  exact_mod_cast (div_left_inj₀ hn0).mp (congrFun hu r)

/-- Monotone cumulative-coordinate characterization of membership in the closed simplex
$\Delta(s)$. -/
theorem mem_closedSimplex_iff_exists_monotone {d : ℕ} (s : Affine.Simplex ℝ E d) {x : E} :
    x ∈ s.closedSimplex ↔
      ∃ u : Fin d → ℝ, (Monotone u ∧ ∀ r : Fin d, 0 ≤ u r ∧ u r ≤ 1) ∧
        s.points (Fin.last d) + ∑ r : Fin d, u r • (s.points r.castSucc - s.points r.succ) = x := by
  rw [s.mem_closedSimplex_iff]
  constructor
  · rintro ⟨w, hw_nn, hw_sum, rfl⟩
    refine ⟨partialSumWeights w, ?_, ?_⟩
    · rw [← cumulWeights_nonneg_iff, cumulWeights_partialSumWeights hw_sum]; exact hw_nn
    · rw [← sum_cumulWeights_smul, cumulWeights_partialSumWeights hw_sum]
  · rintro ⟨u, hu, rfl⟩
    exact ⟨cumulWeights u, cumulWeights_nonneg_iff.mpr hu, sum_cumulWeights u,
      sum_cumulWeights_smul u s.points⟩

/-- A tuple of $d + 1$ points $p : \mathrm{Fin}(d + 1) \to E$ is affinely independent over
$\mathbb{R}$ if and only if its $d$ consecutive difference vectors $p(r) - p(r + 1)$ are linearly
independent over $\mathbb{R}$. -/
theorem affineIndependent_iff_linearIndependent_castSucc_sub_succ {d : ℕ}
    (p : Fin (d + 1) → E) :
    AffineIndependent ℝ p ↔ LinearIndependent ℝ (fun r : Fin d ↦ p r.castSucc - p r.succ) := by
  rw [affineIndependent_iff_eq_of_fintype_affineCombination_eq, Fintype.linearIndependent_iff]
  constructor
  · intro haind c hc r
    have hsum : ∑ i : Fin (d + 1), cumulWeights c i • p i =
        ∑ i : Fin (d + 1), cumulWeights 0 i • p i := by
      rw [sum_cumulWeights_smul, sum_cumulWeights_smul, hc]; simp
    rw [← Finset.affineCombination_eq_linear_combination Finset.univ p _ (sum_cumulWeights c),
      ← Finset.affineCombination_eq_linear_combination Finset.univ p _ (sum_cumulWeights 0)]
      at hsum
    have heq := congrArg partialSumWeights
      (haind (cumulWeights c) (cumulWeights 0) (sum_cumulWeights c) (sum_cumulWeights 0) hsum)
    rw [partialSumWeights_cumulWeights, partialSumWeights_cumulWeights] at heq
    exact congrFun heq r
  · intro hlin w₁ w₂ hw₁ hw₂ heq
    rw [Finset.affineCombination_eq_linear_combination Finset.univ p w₁ hw₁,
      Finset.affineCombination_eq_linear_combination Finset.univ p w₂ hw₂,
      ← cumulWeights_partialSumWeights hw₁, ← cumulWeights_partialSumWeights hw₂,
      sum_cumulWeights_smul, sum_cumulWeights_smul, add_right_inj, ← sub_eq_zero,
      ← Finset.sum_sub_distrib] at heq
    simp_rw [← sub_smul] at heq
    have hdiff : partialSumWeights w₁ = partialSumWeights w₂ := funext fun r ↦
      sub_eq_zero.mp (hlin (fun j ↦ partialSumWeights w₁ j - partialSumWeights w₂ j) heq r)
    rw [← cumulWeights_partialSumWeights hw₁, ← cumulWeights_partialSumWeights hw₂, hdiff]

/-- For every $d$-simplex $s$ in $E$, the $d$ consecutive vertex-difference vectors
$s.\mathrm{points}(r) - s.\mathrm{points}(r + 1)$ are linearly independent over $\mathbb{R}$. -/
theorem linearIndependent_points_castSucc_sub_succ {d : ℕ} (s : Affine.Simplex ℝ E d) :
    LinearIndependent ℝ (fun r : Fin d ↦ s.points r.castSucc - s.points r.succ) :=
  (affineIndependent_iff_linearIndependent_castSucc_sub_succ s.points).mp s.independent

private lemma edgewiseVertices_succ_sub_castSucc {d n : ℕ} (s : Affine.Simplex ℝ E d)
    (hn : 1 ≤ n) (χ : Fin d → Fin n) (k : Fin d) :
    Finset.univ.affineCombination ℝ s.points
        (kuhnToSimplex (gridKuhnVertex (isGridKuhnSimplex_of_colorScheme χ) k.succ)) -
      Finset.univ.affineCombination ℝ s.points
        (kuhnToSimplex (gridKuhnVertex (isGridKuhnSimplex_of_colorScheme χ) k.castSucc)) =
      (n : ℝ)⁻¹ • (s.points (edgewisePerm χ k).castSucc - s.points (edgewisePerm χ k).succ) := by
  rw [s.affineCombination_kuhnToSimplex_eq hn, s.affineCombination_kuhnToSimplex_eq hn]
  simp only [coe_gridKuhnVertex, vsub_eq_sub, vadd_eq_add, add_sub_add_right_eq_sub,
    ← Finset.sum_sub_distrib, ← sub_smul, ← sub_div]
  have hstep := kuhnVertex_succ_sub_castSucc (edgewiseBase χ) (edgewisePerm χ) k
  have hterm : ∀ r : Fin d, ((kuhnVertex (edgewiseBase χ) (edgewisePerm χ) k.succ r : ℝ) -
      (kuhnVertex (edgewiseBase χ) (edgewisePerm χ) k.castSucc r : ℝ)) =
      ((Pi.single (M := fun _ : Fin d ↦ ℤ) (edgewisePerm χ k) 1 r : ℤ) : ℝ) := fun r ↦ by
    rw [← Int.cast_sub, ← Pi.sub_apply, hstep]
  simp_rw [hterm]
  rw [Finset.sum_eq_single (edgewisePerm χ k)]
  · simp [div_eq_inv_mul]
  · intro r _ hr; rw [Pi.single_eq_of_ne hr, Int.cast_zero, zero_div, zero_smul]
  · intro habs; exact absurd (Finset.mem_univ _) habs

/-- For $1 \le n$ and any color scheme $\chi : \mathrm{Fin}(d) \to \mathrm{Fin}(n)$, the $d + 1$
vertices of the Kuhn subsimplex associated to $\chi$ are affinely independent over $\mathbb{R}$. -/
theorem affineIndependent_edgewiseVertices {d n : ℕ} (s : Affine.Simplex ℝ E d) (hn : 1 ≤ n)
    (χ : Fin d → Fin n) :
    AffineIndependent ℝ (fun k : Fin (d + 1) ↦
      Finset.univ.affineCombination ℝ s.points
        (kuhnToSimplex (gridKuhnVertex (isGridKuhnSimplex_of_colorScheme χ) k))) := by
  rw [affineIndependent_iff_linearIndependent_castSucc_sub_succ, Fintype.linearIndependent_iff]
  have hli := Fintype.linearIndependent_iff.mp
    ((linearIndependent_equiv (edgewisePerm χ)).mpr s.linearIndependent_points_castSucc_sub_succ)
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  intro c hc k
  have hneg : ∀ j : Fin d, Finset.univ.affineCombination ℝ s.points
        (kuhnToSimplex (gridKuhnVertex (isGridKuhnSimplex_of_colorScheme χ) j.castSucc)) -
      Finset.univ.affineCombination ℝ s.points
        (kuhnToSimplex (gridKuhnVertex (isGridKuhnSimplex_of_colorScheme χ) j.succ)) =
      (-(n : ℝ)⁻¹) •
        (s.points (edgewisePerm χ j).castSucc - s.points (edgewisePerm χ j).succ) := fun j ↦ by
    rw [← neg_sub, edgewiseVertices_succ_sub_castSucc s hn χ j, neg_smul]
  simp_rw [hneg, smul_smul] at hc
  exact (mul_eq_zero.mp (hli (fun j ↦ c j * -(n : ℝ)⁻¹) hc k)).resolve_right
    (neg_ne_zero.mpr (inv_ne_zero hn0))

/-- The Edelsbrunner--Grayson edgewise subsimplex $s_\chi$ of a $d$-simplex $s$ at resolution
$n \ge 1$ indexed by a color scheme $\chi : \mathrm{Fin}(d) \to \mathrm{Fin}(n)$. -/
noncomputable def edgewiseSubsimplex {d n : ℕ} (s : Affine.Simplex ℝ E d) (hn : 1 ≤ n)
    (χ : Fin d → Fin n) : Affine.Simplex ℝ E d where
  points k := Finset.univ.affineCombination ℝ s.points
    (kuhnToSimplex (gridKuhnVertex (isGridKuhnSimplex_of_colorScheme χ) k))
  independent := s.affineIndependent_edgewiseVertices hn χ

/-- Definitional equation for `Affine.Simplex.edgewiseSubsimplex`. -/
theorem edgewiseSubsimplex_def {d n : ℕ} (s : Affine.Simplex ℝ E d) (hn : 1 ≤ n)
    (χ : Fin d → Fin n) : s.edgewiseSubsimplex hn χ = ⟨fun k ↦ Finset.univ.affineCombination ℝ
      s.points (kuhnToSimplex (gridKuhnVertex (isGridKuhnSimplex_of_colorScheme χ) k)),
      s.affineIndependent_edgewiseVertices hn χ⟩ := by rfl

/-- Vertex formula for `Affine.Simplex.edgewiseSubsimplex`. -/
@[simp, grind =] theorem edgewiseSubsimplex_points {d n : ℕ} (s : Affine.Simplex ℝ E d) (hn : 1 ≤ n)
    (χ : Fin d → Fin n) (k : Fin (d + 1)) :
    (s.edgewiseSubsimplex hn χ).points k = Finset.univ.affineCombination ℝ s.points
      (kuhnToSimplex (gridKuhnVertex (isGridKuhnSimplex_of_colorScheme χ) k)) := by rfl

/-- Edelsbrunner--Grayson consecutive vertex-difference formula (`-ᵥ` form): consecutive vertices
of `s.edgewiseSubsimplex hn χ` differ by $(n^{-1}) \cdot (p_{\pi(k)} - p_{\pi(k) + 1})$. -/
theorem edgewiseSubsimplex_points_succ_vsub_castSucc {d n : ℕ} (s : Affine.Simplex ℝ E d)
    (hn : 1 ≤ n) (χ : Fin d → Fin n) (k : Fin d) :
    (s.edgewiseSubsimplex hn χ).points k.succ -ᵥ (s.edgewiseSubsimplex hn χ).points k.castSucc =
      (n : ℝ)⁻¹ • (s.points (edgewisePerm χ k).castSucc -ᵥ s.points (edgewisePerm χ k).succ) := by
  simpa only [edgewiseSubsimplex_points, vsub_eq_sub] using
    edgewiseVertices_succ_sub_castSucc s hn χ k

/-- Edelsbrunner--Grayson consecutive vertex-difference formula (`-` form). -/
theorem edgewiseSubsimplex_points_succ_sub_castSucc {d n : ℕ} (s : Affine.Simplex ℝ E d)
    (hn : 1 ≤ n) (χ : Fin d → Fin n) (k : Fin d) :
    (s.edgewiseSubsimplex hn χ).points k.succ - (s.edgewiseSubsimplex hn χ).points k.castSucc =
      (n : ℝ)⁻¹ • (s.points (edgewisePerm χ k).castSucc - s.points (edgewisePerm χ k).succ) := by
  simpa only [edgewiseSubsimplex_points] using edgewiseVertices_succ_sub_castSucc s hn χ k

/-- The extreme points of the closed simplex $\Delta(s)$ are precisely the vertices of $s$. -/
@[simp] theorem extremePoints_closedSimplex {d : ℕ} (s : Affine.Simplex ℝ E d) :
    s.closedSimplex.extremePoints ℝ = Set.range s.points := by
  refine Subset.antisymm (extremePoints_convexHull_subset (𝕜 := ℝ) (A := Set.range s.points)) ?_
  rintro _ ⟨i, rfl⟩
  rw [mem_extremePoints_iff_left]
  refine ⟨s.point_mem_closedSimplex i, fun x hx y hy ⟨a, b, ha, hb, hab, heq⟩ ↦ ?_⟩
  obtain ⟨α, hα0, hα1, rfl⟩ := s.mem_closedSimplex_iff.mp hx
  obtain ⟨β, hβ0, hβ1, rfl⟩ := s.mem_closedSimplex_iff.mp hy
  have hcomb : ∑ j : Fin (d + 1), (a * α j + b * β j) • s.points j =
      ∑ j : Fin (d + 1), (Pi.single (M := fun _ : Fin (d + 1) ↦ ℝ) i 1 j) • s.points j := by
    simp only [add_smul, mul_smul, Finset.sum_add_distrib, ← Finset.smul_sum, heq,
      Pi.single_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte]
  have hsum : ∑ j : Fin (d + 1), (a * α j + b * β j) = 1 := by
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hα1, hβ1, mul_one, hab]
  have hw := s.barycentric_coords_injective hsum (Fintype.sum_pi_single' i (1 : ℝ)) hcomb
  have hα_zero : ∀ j ≠ i, α j = 0 := fun j hj ↦ by
    have hj_eq := congrFun hw j; rw [Pi.single_eq_of_ne hj] at hj_eq; nlinarith [hα0 j, hβ0 j]
  have hα_i : α i = 1 := by
    rwa [Finset.sum_eq_single i (fun j _ hj ↦ hα_zero j hj) (by simp)] at hα1
  have hα_single : α = Pi.single (M := fun _ : Fin (d + 1) ↦ ℝ) i 1 := funext fun j ↦ by
    rcases eq_or_ne j i with rfl | hj
    · simp [hα_i]
    · simp [hj, hα_zero j hj]
  rw [hα_single]; simp [Pi.single_apply]

/-- Distinct color schemes determine distinct closed subsimplices in $\Delta(s)$. -/
theorem edgewiseSubsimplex_closedSimplex_injective {d n : ℕ} (s : Affine.Simplex ℝ E d)
    (hn : 1 ≤ n) :
    Injective (fun χ : Fin d → Fin n ↦ (s.edgewiseSubsimplex hn χ).closedSimplex) := by
  intro χ₁ χ₂ hcl
  have hext := congrArg (fun A : Set E ↦ A.extremePoints ℝ) hcl
  rw [extremePoints_closedSimplex, extremePoints_closedSimplex] at hext
  let emb : CumulativeGridPoint d n → E :=
    fun z ↦ Finset.univ.affineCombination ℝ s.points (kuhnToSimplex z)
  have hrange_emb : ∀ χ : Fin d → Fin n, Set.range (s.edgewiseSubsimplex hn χ).points =
      emb '' Set.range (gridKuhnVertex (isGridKuhnSimplex_of_colorScheme χ)) := fun χ ↦ by
    ext x; simp [emb, edgewiseSubsimplex_points]
  rw [hrange_emb χ₁, hrange_emb χ₂] at hext
  have hval := congrArg (Set.image Subtype.val)
    ((s.affineCombination_kuhnToSimplex_injective hn).image_injective hext)
  simp only [← Set.range_comp, Function.comp_def, coe_gridKuhnVertex] at hval
  obtain ⟨hb, hπ⟩ := kuhnVertex_range_eq_iff.mp hval
  exact (gridKuhnSimplexEquivColorScheme d n).symm.injective (Subtype.ext (Prod.ext hb hπ))

/-- Distinct color schemes determine distinct subsimplices `s.edgewiseSubsimplex hn χ`. -/
theorem edgewiseSubsimplex_injective {d n : ℕ} (s : Affine.Simplex ℝ E d) (hn : 1 ≤ n) :
    Injective (s.edgewiseSubsimplex hn) := fun _ _ h ↦
  s.edgewiseSubsimplex_closedSimplex_injective hn (congrArg closedSimplex h)

/-- The $n^d$-element `Finset` of Edelsbrunner--Grayson subsimplices of $s$ at resolution
$n \ge 1$. -/
noncomputable def edgewiseSubsimplices {d n : ℕ} (s : Affine.Simplex ℝ E d) (hn : 1 ≤ n) :
    Finset (Affine.Simplex ℝ E d) :=
  Finset.univ.map ⟨s.edgewiseSubsimplex hn, s.edgewiseSubsimplex_injective hn⟩

/-- Definitional equation for `Affine.Simplex.edgewiseSubsimplices`. -/
theorem edgewiseSubsimplices_def {d n : ℕ} (s : Affine.Simplex ℝ E d) (hn : 1 ≤ n) :
    s.edgewiseSubsimplices hn =
      Finset.univ.map ⟨s.edgewiseSubsimplex hn, s.edgewiseSubsimplex_injective hn⟩ := by rfl

/-- Membership in `Affine.Simplex.edgewiseSubsimplices`. -/
@[simp, grind =] theorem mem_edgewiseSubsimplices_iff {d n : ℕ} {s : Affine.Simplex ℝ E d}
    {hn : 1 ≤ n} {t : Affine.Simplex ℝ E d} :
    t ∈ s.edgewiseSubsimplices hn ↔ ∃ χ : Fin d → Fin n, s.edgewiseSubsimplex hn χ = t := by
  simp [edgewiseSubsimplices_def]

/-- Exact cardinality $n^d$ of `Affine.Simplex.edgewiseSubsimplices`. -/
@[simp] theorem card_edgewiseSubsimplices {d n : ℕ} (s : Affine.Simplex ℝ E d) (hn : 1 ≤ n) :
    (s.edgewiseSubsimplices hn).card = n ^ d := by simp [edgewiseSubsimplices_def]

/-- The $n^d$-element `Finset` of closed subsimplices of the Edelsbrunner--Grayson $n$-subdivision
of $s$ (constructed via `Finset.map` without requiring decidable equality on $E$). -/
noncomputable def edgewiseSubdivisionFinset {d n : ℕ} (s : Affine.Simplex ℝ E d) (hn : 1 ≤ n) :
    Finset (Set E) :=
  Finset.univ.map ⟨fun χ : Fin d → Fin n ↦ (s.edgewiseSubsimplex hn χ).closedSimplex,
    s.edgewiseSubsimplex_closedSimplex_injective hn⟩

/-- Definitional equation for `Affine.Simplex.edgewiseSubdivisionFinset`. -/
theorem edgewiseSubdivisionFinset_def {d n : ℕ} (s : Affine.Simplex ℝ E d) (hn : 1 ≤ n) :
    s.edgewiseSubdivisionFinset hn =
      Finset.univ.map ⟨fun χ : Fin d → Fin n ↦ (s.edgewiseSubsimplex hn χ).closedSimplex,
        s.edgewiseSubsimplex_closedSimplex_injective hn⟩ := by rfl

/-- Membership in `Affine.Simplex.edgewiseSubdivisionFinset`. -/
@[simp, grind =] theorem mem_edgewiseSubdivisionFinset_iff {d n : ℕ} {s : Affine.Simplex ℝ E d}
    {hn : 1 ≤ n} {A : Set E} : A ∈ s.edgewiseSubdivisionFinset hn ↔
      ∃ χ : Fin d → Fin n, (s.edgewiseSubsimplex hn χ).closedSimplex = A := by
  simp [edgewiseSubdivisionFinset_def]

/-- Exact cardinality $n^d$ of `Affine.Simplex.edgewiseSubdivisionFinset`. -/
@[simp] theorem card_edgewiseSubdivisionFinset {d n : ℕ} (s : Affine.Simplex ℝ E d) (hn : 1 ≤ n) :
    (s.edgewiseSubdivisionFinset hn).card = n ^ d := by simp [edgewiseSubdivisionFinset_def]

/-- The range of closed subsimplices `(s.edgewiseSubsimplex hn χ).closedSimplex` has exact
cardinality $n^d$. -/
@[simp] theorem ncard_range_edgewiseSubsimplex_closedSimplex {d n : ℕ} (s : Affine.Simplex ℝ E d)
    (hn : 1 ≤ n) :
    Set.ncard (Set.range fun χ : Fin d → Fin n ↦ (s.edgewiseSubsimplex hn χ).closedSimplex) =
      n ^ d := by
  rw [Set.ncard_range_of_injective (s.edgewiseSubsimplex_closedSimplex_injective hn),
    Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]

/-- The union of the vertex sets of all Edelsbrunner--Grayson subsimplices of $s$ at resolution
$n \ge 1$ coincides with the geometric image of the cumulative grid $V_{d, n}$. -/
theorem iUnion_range_edgewiseSubsimplex_points {d n : ℕ} (s : Affine.Simplex ℝ E d) (hn : 1 ≤ n) :
    (⋃ χ : Fin d → Fin n, Set.range (s.edgewiseSubsimplex hn χ).points) =
      (fun z : CumulativeGridPoint d n ↦
        Finset.univ.affineCombination ℝ s.points (kuhnToSimplex z)) '' Set.univ := by
  ext x
  simp only [Set.mem_iUnion, Set.mem_range, edgewiseSubsimplex_points, Set.image_univ]
  refine ⟨fun ⟨χ, k, hx⟩ ↦ ⟨gridKuhnVertex (isGridKuhnSimplex_of_colorScheme χ) k, hx⟩, ?_⟩
  rintro ⟨z, rfl⟩
  let b : Fin d → ℤ := fun r ↦ min ((n : ℤ) - 1) (z.val r)
  have hgk : IsGridKuhnSimplex d n b Fin.revPerm := by
    rw [isGridKuhnSimplex_iff_monotone_and_bounds]
    refine ⟨fun _ _ hr ↦ min_le_min_left _ (z.property.1 hr),
      fun r ↦ by have := z.property.2 r; dsimp [b]; omega, fun _ _ hr _ ↦ ?_⟩
    simpa [Fin.revPerm_symm, Fin.revPerm_apply] using Fin.rev_lt_rev.mpr hr
  let p : Fin d → Prop := fun j ↦ z.val (Fin.rev j) = (n : ℤ)
  have hp : ∀ ⦃i j : Fin d⦄, i ≤ j → p j → p i := fun i j hij hj ↦ by
    have := z.property.1 (Fin.rev_anti hij); have :=
        (z.property.2 (Fin.rev i)).2; dsimp [p] at hj ⊢; omega
  classical
  let k : Fin (d + 1) :=
    ⟨(Finset.univ.filter p).card, Nat.lt_succ_of_le ((Finset.card_le_univ _).trans (by simp))⟩
  have hm_iff : ∀ r : Fin d, (Fin.rev r : ℕ) < (k : ℕ) ↔ z.val r = (n : ℤ) := fun r ↦ by
    simpa [k, p, Fin.rev_rev] using
      Fin.lt_card_filter_univ_iff_apply_of_imp p (fun i j hij hpi ↦ hp hij hpi) (j := Fin.rev r)
  refine ⟨colorSchemeOfGridKuhnSimplex hgk, k, congrArg
    (fun w : CumulativeGridPoint d n ↦ Finset.univ.affineCombination ℝ s.points (kuhnToSimplex w))
    (Subtype.ext (funext fun r ↦ ?_))⟩
  simp only [coe_gridKuhnVertex, kuhnVertex_apply, edgewiseBase_colorSchemeOfGridKuhnSimplex,
    edgewisePerm_colorSchemeOfGridKuhnSimplex, Fin.revPerm_symm, Fin.revPerm_apply]
  have := z.property.2 r
  split_ifs with hlt
  · have := (hm_iff r).mp hlt; dsimp [b]; omega
  · have := mt (hm_iff r).mpr hlt; dsimp [b]; omega

/-- The vertex set of the Edelsbrunner--Grayson $n$-subdivision of any $d$-simplex $s$ ($n \ge 1$)
has cardinality $\binom{n + d}{d}$. -/
@[simp] theorem ncard_iUnion_range_edgewiseSubsimplex_points {d n : ℕ} (s : Affine.Simplex ℝ E d)
    (hn : 1 ≤ n) :
    Set.ncard (⋃ χ : Fin d → Fin n, Set.range (s.edgewiseSubsimplex hn χ).points) =
      (n + d).choose d := by
  rw [s.iUnion_range_edgewiseSubsimplex_points hn, Set.image_univ,
    Set.ncard_range_of_injective (s.affineCombination_kuhnToSimplex_injective hn),
    Nat.card_eq_fintype_card, card_cumulativeGridPoint]

end Subsimplices

end Affine.Simplex
