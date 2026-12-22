module

public import PaperLib.Combinatorics.PermutationPattern.RecordStatistics
public import PaperLib.Combinatorics.PermutationPattern.SkewSum

/-!
# Skew-Sum Record Laws and Separable Record Symmetries

Skew-sum transformation formulas for classical ascent, descent, and record statistics on
`PatternPerm`, together with single-record distribution counts and dihedral equidistribution
symmetries across separable, sum-irreducible separable, and sum-reducible separable permutations.

## Main definitions

- `PaperLib.PatternPerm.sepStatCount`: number of separable permutations of size `n` with a given
  statistic value `k`.
- `PaperLib.PatternPerm.irrSepStatCount`: number of sum-irreducible separable permutations of size
  `n` with a given statistic value `k`.
- `PaperLib.PatternPerm.redSepStatCount`: number of sum-reducible separable permutations of size `n`
  with a given statistic value `k`.

## Main results

- **Skew-sum laws**: `PaperLib.PatternPerm.asc_skewSum`, `PaperLib.PatternPerm.des_skewSum`,
  `PaperLib.PatternPerm.lmax_skewSum`, `PaperLib.PatternPerm.rmax_skewSum`,
  `PaperLib.PatternPerm.lmin_skewSum`, `PaperLib.PatternPerm.rmin_skewSum`.
- **Separable statistic counts and symmetries**:
  `PaperLib.PatternPerm.irrSepStatCount_add_redSepStatCount_eq_sepStatCount`,
  `PaperLib.PatternPerm.redSepStatCount_one`, `PaperLib.PatternPerm.irrSepStatCount_rmax_one_one`,
  `PaperLib.PatternPerm.irrSepStatCount_lmax_one_one`,
  `PaperLib.PatternPerm.sepStatCount_lmax_eq_rmax`,
  `PaperLib.PatternPerm.sepStatCount_lmin_eq_rmax`,
  `PaperLib.PatternPerm.sepStatCount_rmin_eq_rmax`,
  `PaperLib.PatternPerm.irrSepStatCount_lmin_eq_rmax`,
  `PaperLib.PatternPerm.irrSepStatCount_rmin_eq_lmax`,
  `PaperLib.PatternPerm.redSepStatCount_lmin_eq_rmax`,
  `PaperLib.PatternPerm.redSepStatCount_rmin_eq_lmax`,
  `PaperLib.PatternPerm.irrSepStatCount_rmax_eq_redSepStatCount_lmax`,
  `PaperLib.PatternPerm.irrSepStatCount_lmax_eq_redSepStatCount_rmax`.

## References

- Prosenjit Bose, Jonathan F. Buss, and Anna Lubiw, *Pattern matching for permutations*,
  Information Processing Letters **65** (1998), no. 5, 277–283
  (DOI: `10.1016/s0020-0190(97)00209-3`).
- Michael H. Albert, M. D. Atkinson, and Vincent Vatter, *Subclasses of the separable
  permutations*, Bulletin of the London Mathematical Society **43** (2011), no. 5, 859–870
  (DOI: `10.1112/blms/bdr022`).
- Sergey Kitaev, *Patterns in Permutations and Words*, Springer, 2011
  (DOI: `10.1007/978-3-642-17333-2`).
- T. Kyle Petersen, *Eulerian Numbers*, Birkhäuser, 2015
  (DOI: `10.1007/978-1-4939-3091-3`).
* Joanna N. Chen, Sergey Kitaev, Philip B. Zhang, *Distributions of statistics on separable
  permutations*, arXiv:2404.18517 (2024) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.PatternPerm

open _root_.PatternPerm

/-! ### 1. Skew-sum record and ascent/descent laws -/

/-- Skew sum is additive on ascent counts: `asc(σ ⊖ τ) = asc(σ) + asc(τ)`. -/
@[simp, grind =] theorem asc_skewSum (σ τ : PatternPerm) : (σ.skewSum τ).asc = σ.asc + τ.asc := by
  rw [skewSum_eq_complement_directSum, asc_complement, des_directSum, des_complement_eq_asc,
    des_complement_eq_asc]

/-- Skew sum increments the sum of descent counts by `1`: `des(σ ⊖ τ) = des(σ) + des(τ) + 1`. -/
@[simp, grind =] theorem des_skewSum (σ τ : PatternPerm) :
    (σ.skewSum τ).des = σ.des + τ.des + 1 := by
  rw [skewSum_eq_complement_directSum, des_complement_eq_asc, asc_directSum, asc_complement,
    asc_complement]

/-- Skew sum projects left-to-right maxima to the first summand: `lmax(σ ⊖ τ) = lmax(σ)`. -/
@[simp, grind =] theorem lmax_skewSum (σ τ : PatternPerm) : (σ.skewSum τ).lmax = σ.lmax := by
  rw [skewSum_eq_complement_directSum, lmax_complement, lmin_directSum, lmin_complement]

/-- Skew sum is additive on right-to-left maxima: `rmax(σ ⊖ τ) = rmax(σ) + rmax(τ)`. -/
@[simp, grind =] theorem rmax_skewSum (σ τ : PatternPerm) :
    (σ.skewSum τ).rmax = σ.rmax + τ.rmax := by
  rw [skewSum_eq_complement_directSum, rmax_complement, rmin_directSum, rmin_complement,
    rmin_complement]

/-- Skew sum is additive on left-to-right minima: `lmin(σ ⊖ τ) = lmin(σ) + lmin(τ)`. -/
@[simp, grind =] theorem lmin_skewSum (σ τ : PatternPerm) :
    (σ.skewSum τ).lmin = σ.lmin + τ.lmin := by
  rw [skewSum_eq_complement_directSum, lmin_complement, lmax_directSum, lmax_complement,
    lmax_complement]

/-- Skew sum projects right-to-left minima to the second summand: `rmin(σ ⊖ τ) = rmin(τ)`. -/
@[simp, grind =] theorem rmin_skewSum (σ τ : PatternPerm) : (σ.skewSum τ).rmin = τ.rmin := by
  rw [skewSum_eq_complement_directSum, rmin_complement, rmax_directSum, rmax_complement]

/-! ### 2. Separable statistic distribution counts and dihedral symmetries -/

/-- Number `c(S_n^sep, stat; k)` of separable permutations `π` of size `n` with `stat π = k`. -/
@[expose] def sepStatCount (stat : PatternPerm → ℕ) (n k : ℕ) : ℕ :=
  ((separablePermsOfSize n).filter (fun π ↦ stat π = k)).card

theorem sepStatCount_def (stat : PatternPerm → ℕ) (n k : ℕ) :
    sepStatCount stat n k = ((separablePermsOfSize n).filter (fun π ↦ stat π = k)).card := rfl

/-- Number `c(I_n^sep, stat; k)` of sum-irreducible separable permutations `π` of size `n` with
`stat π = k`. -/
@[expose] def irrSepStatCount (stat : PatternPerm → ℕ) (n k : ℕ) : ℕ :=
  ((irrSeparablePermsOfSize n).filter (fun π ↦ stat π = k)).card

theorem irrSepStatCount_def (stat : PatternPerm → ℕ) (n k : ℕ) :
    irrSepStatCount stat n k =
      ((irrSeparablePermsOfSize n).filter (fun π ↦ stat π = k)).card := rfl

/-- Number `c(R_n^sep, stat; k)` of sum-reducible separable permutations `π` of size `n` with
`stat π = k`. -/
@[expose] def redSepStatCount (stat : PatternPerm → ℕ) (n k : ℕ) : ℕ :=
  ((redSeparablePermsOfSize n).filter (fun π ↦ stat π = k)).card

theorem redSepStatCount_def (stat : PatternPerm → ℕ) (n k : ℕ) :
    redSepStatCount stat n k =
      ((redSeparablePermsOfSize n).filter (fun π ↦ stat π = k)).card := rfl

/-- Additive decomposition of `sepStatCount` into sum-irreducible and sum-reducible parts. -/
theorem irrSepStatCount_add_redSepStatCount_eq_sepStatCount (stat : PatternPerm → ℕ) (n k : ℕ) :
    irrSepStatCount stat n k + redSepStatCount stat n k = sepStatCount stat n k := by
  rw [irrSepStatCount_def, redSepStatCount_def, sepStatCount_def,
    ← irr_union_red_eq_separablePermsOfSize n, Finset.filter_union,
    Finset.card_union_of_disjoint ((disjoint_irr_red n).mono
      (Finset.filter_subset _ _) (Finset.filter_subset _ _))]

/-- At size `1`, there are no sum-reducible separable permutations, so every fiber has count `0`. -/
@[simp, grind =] theorem redSepStatCount_one (stat : PatternPerm → ℕ) (k : ℕ) :
    redSepStatCount stat 1 k = 0 := by simp [redSepStatCount_def]

/-- The unique sum-irreducible separable permutation of size `1` (`perm1`) has `rmax = 1`. -/
@[simp, grind =] theorem irrSepStatCount_rmax_one_one : irrSepStatCount rmax 1 1 = 1 := by
  rw [irrSepStatCount_def, irrSeparablePermsOfSize_one, Finset.filter_singleton,
    ite_eq_left rmax_perm1, Finset.card_singleton]

/-- The unique sum-irreducible separable permutation of size `1` (`perm1`) has `lmax = 1`. -/
@[simp, grind =] theorem irrSepStatCount_lmax_one_one : irrSepStatCount lmax 1 1 = 1 := by
  rw [irrSepStatCount_def, irrSeparablePermsOfSize_one, Finset.filter_singleton,
    ite_eq_left lmax_perm1, Finset.card_singleton]

private lemma card_filter_stat_eq_of_involutive {S T : Finset PatternPerm}
    {stat₁ stat₂ : PatternPerm → ℕ} {f : PatternPerm → PatternPerm} (k : ℕ)
    (hinv : Function.Involutive f) (hST : ∀ π ∈ S, f π ∈ T) (hTS : ∀ π ∈ T, f π ∈ S)
    (hstat : ∀ π, stat₂ (f π) = stat₁ π) :
    (S.filter (fun π ↦ stat₁ π = k)).card = (T.filter (fun π ↦ stat₂ π = k)).card := by
  refine Finset.card_bij (fun π _ ↦ f π) (fun π hπ ↦ ?_) (fun _ _ _ _ h ↦ hinv.injective h)
    (fun ρ hρ ↦ ?_)
  · obtain ⟨hS, hk⟩ := Finset.mem_filter.mp hπ
    exact Finset.mem_filter.mpr ⟨hST π hS, (hstat π).trans hk⟩
  · obtain ⟨hT, hk⟩ := Finset.mem_filter.mp hρ
    refine ⟨f ρ, Finset.mem_filter.mpr ⟨hTS ρ hT, ?_⟩, hinv ρ⟩
    have hs := hstat (f ρ); rw [hinv ρ] at hs; exact hs.symm.trans hk

private lemma mem_irrSep_revComplement {n : ℕ} {π : PatternPerm}
    (hπ : π ∈ irrSeparablePermsOfSize n) : π.revComplement ∈ irrSeparablePermsOfSize n :=
  let ⟨hsz, hsep, hirr⟩ := mem_irrSeparablePermsOfSize.mp hπ
  mem_irrSeparablePermsOfSize.mpr ⟨(size_revComplement π).trans hsz,
    (isSeparablePerm_revComplement_iff π).mpr hsep, (isSumIrreducible_revComplement_iff π).mpr hirr⟩

private lemma mem_redSep_revComplement {n : ℕ} {π : PatternPerm}
    (hπ : π ∈ redSeparablePermsOfSize n) : π.revComplement ∈ redSeparablePermsOfSize n :=
  let ⟨hsz, hsep, hred⟩ := mem_redSeparablePermsOfSize.mp hπ
  mem_redSeparablePermsOfSize.mpr ⟨(size_revComplement π).trans hsz,
    (isSeparablePerm_revComplement_iff π).mpr hsep, (isSumReducible_revComplement_iff π).mpr hred⟩

/-- Reversal equates `lmax` and `rmax` on `separablePermsOfSize n`. -/
theorem sepStatCount_lmax_eq_rmax (n k : ℕ) : sepStatCount lmax n k = sepStatCount rmax n k := by
  refine card_filter_stat_eq_of_involutive (f := reverse) k reverse_reverse ?_ ?_ rmax_reverse <;>
    (intro π hπ; obtain ⟨hsz, hsep⟩ := mem_separablePermsOfSize.mp hπ;
     exact mem_separablePermsOfSize.mpr ⟨by rw [size_reverse, hsz],
       (isSeparablePerm_reverse_iff π).mpr hsep⟩)

/-- Reverse-complement equates `lmin` and `rmax` on `separablePermsOfSize n`. -/
theorem sepStatCount_lmin_eq_rmax (n k : ℕ) : sepStatCount lmin n k = sepStatCount rmax n k := by
  refine card_filter_stat_eq_of_involutive (f := revComplement) k revComplement_revComplement
      ?_ ?_ rmax_revComplement <;>
    (intro π hπ; obtain ⟨hsz, hsep⟩ := mem_separablePermsOfSize.mp hπ;
     exact mem_separablePermsOfSize.mpr ⟨by rw [size_revComplement, hsz],
       (isSeparablePerm_revComplement_iff π).mpr hsep⟩)

/-- Complement equates `rmin` and `rmax` on `separablePermsOfSize n`. -/
theorem sepStatCount_rmin_eq_rmax (n k : ℕ) : sepStatCount rmin n k = sepStatCount rmax n k := by
  refine card_filter_stat_eq_of_involutive (f := complement) k complement_complement
      ?_ ?_ rmax_complement <;>
    (intro π hπ; obtain ⟨hsz, hsep⟩ := mem_separablePermsOfSize.mp hπ;
     exact mem_separablePermsOfSize.mpr ⟨by rw [size_complement, hsz],
       (isSeparablePerm_complement_iff π).mpr hsep⟩)

/-- Reverse-complement equates `lmin` and `rmax` on `irrSeparablePermsOfSize n`. -/
theorem irrSepStatCount_lmin_eq_rmax (n k : ℕ) :
    irrSepStatCount lmin n k = irrSepStatCount rmax n k :=
  card_filter_stat_eq_of_involutive k revComplement_revComplement
    (fun _ ↦ mem_irrSep_revComplement) (fun _ ↦ mem_irrSep_revComplement) rmax_revComplement

/-- Reverse-complement equates `rmin` and `lmax` on `irrSeparablePermsOfSize n`. -/
theorem irrSepStatCount_rmin_eq_lmax (n k : ℕ) :
    irrSepStatCount rmin n k = irrSepStatCount lmax n k :=
  card_filter_stat_eq_of_involutive k revComplement_revComplement
    (fun _ ↦ mem_irrSep_revComplement) (fun _ ↦ mem_irrSep_revComplement) lmax_revComplement

/-- Reverse-complement equates `lmin` and `rmax` on `redSeparablePermsOfSize n`. -/
theorem redSepStatCount_lmin_eq_rmax (n k : ℕ) :
    redSepStatCount lmin n k = redSepStatCount rmax n k :=
  card_filter_stat_eq_of_involutive k revComplement_revComplement
    (fun _ ↦ mem_redSep_revComplement) (fun _ ↦ mem_redSep_revComplement) rmax_revComplement

/-- Reverse-complement equates `rmin` and `lmax` on `redSeparablePermsOfSize n`. -/
theorem redSepStatCount_rmin_eq_lmax (n k : ℕ) :
    redSepStatCount rmin n k = redSepStatCount lmax n k :=
  card_filter_stat_eq_of_involutive k revComplement_revComplement
    (fun _ ↦ mem_redSep_revComplement) (fun _ ↦ mem_redSep_revComplement) lmax_revComplement

private lemma mem_redSep_reverse_of_irr {n : ℕ} (hn : 2 ≤ n) {π : PatternPerm}
    (hπ : π ∈ irrSeparablePermsOfSize n) : π.reverse ∈ redSeparablePermsOfSize n := by
  obtain ⟨hsz, hsep, hirr⟩ := mem_irrSeparablePermsOfSize.mp hπ
  exact mem_redSeparablePermsOfSize.mpr ⟨by rw [size_reverse, hsz],
    (isSeparablePerm_reverse_iff π).mpr hsep,
    (isSumIrreducible_iff_reverse_isSumReducible_of_isSeparablePerm hsep (hsz ▸ hn)).mp hirr⟩

private lemma mem_irrSep_reverse_of_red {n : ℕ} (hn : 2 ≤ n) {π : PatternPerm}
    (hπ : π ∈ redSeparablePermsOfSize n) : π.reverse ∈ irrSeparablePermsOfSize n := by
  obtain ⟨hsz, hsep, hred⟩ := mem_redSeparablePermsOfSize.mp hπ
  refine mem_irrSeparablePermsOfSize.mpr ⟨by rw [size_reverse, hsz],
    (isSeparablePerm_reverse_iff π).mpr hsep, ?_⟩
  rwa [isSumIrreducible_iff_reverse_isSumReducible_of_isSeparablePerm
    ((isSeparablePerm_reverse_iff π).mpr hsep) (by rw [size_reverse, hsz]; exact hn),
    reverse_reverse]

/-- For `n ≥ 2`, reversal equates `rmax` on `irrSeparablePermsOfSize n` with `lmax` on
`redSeparablePermsOfSize n`. -/
theorem irrSepStatCount_rmax_eq_redSepStatCount_lmax {n : ℕ} (hn : 2 ≤ n) (k : ℕ) :
    irrSepStatCount rmax n k = redSepStatCount lmax n k :=
  card_filter_stat_eq_of_involutive k reverse_reverse
    (fun _ ↦ mem_redSep_reverse_of_irr hn) (fun _ ↦ mem_irrSep_reverse_of_red hn) lmax_reverse

/-- For `n ≥ 2`, reversal equates `lmax` on `irrSeparablePermsOfSize n` with `rmax` on
`redSeparablePermsOfSize n`. -/
theorem irrSepStatCount_lmax_eq_redSepStatCount_rmax {n : ℕ} (hn : 2 ≤ n) (k : ℕ) :
    irrSepStatCount lmax n k = redSepStatCount rmax n k :=
  card_filter_stat_eq_of_involutive k reverse_reverse
    (fun _ ↦ mem_redSep_reverse_of_irr hn) (fun _ ↦ mem_irrSep_reverse_of_red hn) rmax_reverse

end PaperLib.PatternPerm
