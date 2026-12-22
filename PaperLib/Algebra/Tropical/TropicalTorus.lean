module

public import PaperLib.Combinatorics.Polytope.MatchingField.Hyperplane
public import PaperLib.Topology.MetricSpace.WeakMetric
public import Mathlib.Geometry.Convex.ConvexSpace.Defs

/-!
# Tropical Projective Torus, Asymmetric Tropical Distance, and Tropical Projection

Develops `Tropical.TropicalTorus ι := (ι → ℝ) ⧸ Tropical.TropicalTorus.constSubmodule ι`,
`Tropical.TropicalTorus.finSuccEquivTropProjFin`, `Tropical.tropicalAsymDist`,
`Tropical.tropicalSymDist`, the simplex gauge, skewness and pseudo-triangle bounds,
`Tropical.TropicalTorus.IsMaxTropConvex`, `Tropical.TropicalTorus.IsMinTropConvex`,
`Tropical.tropConvexHull`, submodularity, and tropical projection
`Tropical.TropicalTorus.tropProj`.

## Main declarations

- `Tropical.TropicalTorus.constSubmodule`, `Tropical.TropicalTorus`, `Tropical.TropicalTorus.mk`,
  `Tropical.TropicalTorus.mk_eq_mk_iff`, `Tropical.TropicalTorus.exists_mk`,
  `Tropical.TropicalTorus.mk_add_const`, `Tropical.TropicalTorus.finSuccEquivTropProjFin`.
- `Tropical.rawTropicalAsymDist`, `Tropical.rawTropicalAsymDist_add_smul_one`,
  `Tropical.tropicalAsymDist`, `Tropical.tropicalAsymDist_mk`, `Tropical.tropicalAsymDist_nonneg`,
  `Tropical.tropicalAsymDist_self`, `Tropical.tropicalAsymDist_eq_zero_iff`,
  `Tropical.tropicalAsymDist_triangle`, `Metric.isWeakMetric_tropicalAsymDist`,
  `Metric.isAsymmetricWeakMetric_tropicalAsymDist`, `Tropical.tropicalAsymDist_comm_of_card_le_two`,
  `Tropical.rawTropicalSymDist`, `Tropical.tropicalSymDist`,
  `Tropical.tropicalSymDist_le_tropicalAsymDist`,
  `Tropical.tropicalAsymDist_le_card_sub_one_mul_tropicalSymDist`, `Tropical.symMetricSpace`.
- `Tropical.tropicalAsymDist_zero_mk_le_one_iff`,
  `Tropical.exists_stdSimplex_eq_add_smul_tropicalAsymDist`,
  `Tropical.tropicalAsymDist_eq_sInf_simplex`, `Tropical.tropicalAsymDist_skewness`,
  `Tropical.exists_tropicalAsymDist_skewness_eq`, `Tropical.tropicalAsymDist_pseudo_triangle`.
- `Tropical.TropicalTorus.IsMaxTropConvex`, `Tropical.TropicalTorus.IsMinTropConvex`,
  `Tropical.tropConvexHull`, `Tropical.rawTropicalAsymDist_sup_add_inf_le`,
  `Tropical.TropicalTorus.tropProj`, `Tropical.tropProj_mem_tropConvexHull`,
  `Tropical.tropicalAsymDist_tropProj_le`, `Tropical.tropicalAsymDist_tropProj_lt`,
  `Tropical.exists_tropicalAsymDist_finThree_witness`,
  `Tropical.exists_tropConvexHull_finThree_separation_witness`,
  `Tropical.exists_isMaxTropConvex_not_isMinTropConvex_finThree`.

## References

* Fabian Lenzen, Lena Weis, *Tropical $k$-means clustering for phylogenetic trees*,
  arXiv:2602.24095 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped BigOperators

namespace Tropical

/-! ### Tropical Projective Torus and Quotient API -/

namespace TropicalTorus

/-- The subspace $\mathbb{R}\mathbf{1} \le \mathbb{R}^\iota$ spanned by the all-ones vector. -/
def constSubmodule (ι : Type*) : Submodule ℝ (ι → ℝ) := Submodule.span ℝ {(1 : ι → ℝ)}

theorem constSubmodule_def (ι : Type*) : constSubmodule ι = Submodule.span ℝ {(1 : ι → ℝ)} := rfl

@[simp, grind =] theorem mem_constSubmodule_iff {ι : Type*} {x : ι → ℝ} :
    x ∈ constSubmodule ι ↔ ∃ c : ℝ, ∀ i : ι, x i = c := by
  rw [constSubmodule_def, Submodule.mem_span_singleton]
  exact ⟨fun ⟨c, hc⟩ ↦ ⟨c, fun i ↦ by rw [← hc]; simp⟩,
    fun ⟨c, hc⟩ ↦ ⟨c, funext fun i ↦ by simp [hc i]⟩⟩

end TropicalTorus

/-- The tropical projective torus $\mathbb{R}^\iota / \mathbb{R}\mathbf{1}$. -/
abbrev TropicalTorus (ι : Type*) := (ι → ℝ) ⧸ TropicalTorus.constSubmodule ι

namespace TropicalTorus

/-- Canonical quotient linear map $\mathbb{R}^\iota \to \mathbb{R}^\iota / \mathbb{R}\mathbf{1}$. -/
def mk {ι : Type*} : (ι → ℝ) →ₗ[ℝ] TropicalTorus ι := (constSubmodule ι).mkQ

theorem mk_def {ι : Type*} (x : ι → ℝ) : mk x = (constSubmodule ι).mkQ x := rfl

/-- Two vectors represent the same point of `TropicalTorus ι` iff they differ by a constant. -/
theorem mk_eq_mk_iff {ι : Type*} {x y : ι → ℝ} :
    mk x = mk y ↔ ∃ c : ℝ, ∀ i : ι, x i - y i = c := by
  rw [mk_def, mk_def, Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
  exact mem_constSubmodule_iff

/-- Every point of `TropicalTorus ι` admits a representative in $\mathbb{R}^\iota$. -/
theorem exists_mk {ι : Type*} (q : TropicalTorus ι) : ∃ x : ι → ℝ, mk x = q :=
  Submodule.Quotient.mk_surjective (constSubmodule ι) q

@[simp] theorem mk_one {ι : Type*} : mk (1 : ι → ℝ) = 0 := by
  rw [mk_def, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  exact mem_constSubmodule_iff.mpr ⟨1, fun _ ↦ rfl⟩

@[simp] theorem mk_const {ι : Type*} (c : ℝ) : mk (fun _ : ι ↦ c) = 0 := by
  rw [mk_def, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  exact mem_constSubmodule_iff.mpr ⟨c, fun _ ↦ rfl⟩

/-- Shifting every coordinate by `c` preserves the image under `TropicalTorus.mk`. -/
@[simp] theorem mk_add_const {ι : Type*} (x : ι → ℝ) (c : ℝ) : mk (fun i ↦ x i + c) = mk x :=
  mk_eq_mk_iff.mpr ⟨c, fun i ↦ by ring⟩

@[simp] theorem mk_sub_const {ι : Type*} (x : ι → ℝ) (c : ℝ) : mk (fun i ↦ x i - c) = mk x :=
  mk_eq_mk_iff.mpr ⟨-c, fun i ↦ by ring⟩

theorem mk_add_smul_one {ι : Type*} (x : ι → ℝ) (c : ℝ) : mk (x + c • (1 : ι → ℝ)) = mk x := by
  simp

/-- When `ι` has at most one element, `TropicalTorus ι` is a subsingleton. -/
theorem subsingleton_of_subsingleton_index {ι : Type*} [Subsingleton ι] :
    Subsingleton (TropicalTorus ι) := ⟨fun p q ↦ by
  obtain ⟨x, rfl⟩ := exists_mk p; obtain ⟨y, rfl⟩ := exists_mk q; by_cases hne : Nonempty ι
  · obtain ⟨i₀⟩ := hne; exact mk_eq_mk_iff.mpr ⟨x i₀ - y i₀, fun i ↦ by rw [Subsingleton.elim i i₀]⟩
  · exact mk_eq_mk_iff.mpr ⟨0, fun i ↦ False.elim (hne ⟨i⟩)⟩⟩

/-- Canonical bijection `TropicalTorus (Fin (d + 1)) ≃ PaperLib.MatchingField.TropProjFin d`. -/
def finSuccEquivTropProjFin (d : ℕ) :
    TropicalTorus (Fin (d + 1)) ≃ PaperLib.MatchingField.TropProjFin d where
  toFun := Quotient.lift PaperLib.MatchingField.TropProjFin.mk fun _ _ h ↦
    PaperLib.MatchingField.TropProjFin.mk_eq_mk_iff.mpr (mk_eq_mk_iff.mp (Quotient.sound h))
  invFun := Quotient.lift mk fun _ _ h ↦
    mk_eq_mk_iff.mpr (PaperLib.MatchingField.tropProjSetoid_iff.mp h)
  left_inv q := by
    obtain ⟨x, rfl⟩ := exists_mk q
    change Quotient.lift mk _ (PaperLib.MatchingField.TropProjFin.mk x) = mk x
    rw [PaperLib.MatchingField.TropProjFin.mk_def]; rfl
  right_inv q := by
    obtain ⟨x, rfl⟩ := PaperLib.MatchingField.TropProjFin.exists_mk q
    change Quotient.lift PaperLib.MatchingField.TropProjFin.mk _
      (Quotient.lift mk _ (PaperLib.MatchingField.TropProjFin.mk x)) = _
    rw [PaperLib.MatchingField.TropProjFin.mk_def]; rfl

@[simp, grind =] theorem finSuccEquivTropProjFin_mk (d : ℕ) (x : Fin (d + 1) → ℝ) :
    finSuccEquivTropProjFin d (mk x) = PaperLib.MatchingField.TropProjFin.mk x := rfl

@[simp, grind =] theorem finSuccEquivTropProjFin_symm_mk (d : ℕ) (x : Fin (d + 1) → ℝ) :
    (finSuccEquivTropProjFin d).symm (PaperLib.MatchingField.TropProjFin.mk x) = mk x :=
  (finSuccEquivTropProjFin d).symm_apply_eq.mpr rfl

@[simp] theorem finSuccEquivTropProjFin_neg (d : ℕ) (q : TropicalTorus (Fin (d + 1))) :
    finSuccEquivTropProjFin d (-q) =
      PaperLib.MatchingField.TropProjFin.neg (finSuccEquivTropProjFin d q) := by
  obtain ⟨x, rfl⟩ := exists_mk q; rw [← map_neg, finSuccEquivTropProjFin_mk,
    finSuccEquivTropProjFin_mk, PaperLib.MatchingField.TropProjFin.neg_mk]

end TropicalTorus

/-! ### Finset Extrema Helpers -/

section FinsetExtremumHelpers

private lemma finset_sup'_add_const {α : Type*} (s : Finset α) (hs : s.Nonempty) (f : α → ℝ)
    (c : ℝ) : s.sup' hs (fun a ↦ f a + c) = s.sup' hs f + c := by
  refine le_antisymm (Finset.sup'_le hs _ fun a ha ↦ by linarith [Finset.le_sup' f ha]) ?_
  obtain ⟨a, ha, hfa⟩ := Finset.exists_mem_eq_sup' hs f
  rw [hfa]; exact Finset.le_sup' (fun b ↦ f b + c) ha

private lemma finset_inf'_add_const {α : Type*} (s : Finset α) (hs : s.Nonempty) (f : α → ℝ)
    (c : ℝ) : s.inf' hs (fun a ↦ f a + c) = s.inf' hs f + c := by
  refine le_antisymm ?_ (Finset.le_inf' hs _ fun a ha ↦ by linarith [Finset.inf'_le f ha])
  obtain ⟨a, ha, hfa⟩ := Finset.exists_mem_eq_inf' hs f; rw [hfa]; exact Finset.inf'_le _ ha

private lemma finset_sup'_neg {α : Type*} (s : Finset α) (hs : s.Nonempty) (f : α → ℝ) :
    s.sup' hs (fun a ↦ -f a) = -s.inf' hs f := by
  refine le_antisymm (Finset.sup'_le hs _ fun a ha ↦ neg_le_neg (Finset.inf'_le f ha)) ?_
  obtain ⟨a, ha, hfa⟩ := Finset.exists_mem_eq_inf' hs f
  rw [hfa]; exact Finset.le_sup' (fun b ↦ -f b) ha

private lemma finset_inf'_neg {α : Type*} (s : Finset α) (hs : s.Nonempty) (f : α → ℝ) :
    s.inf' hs (fun a ↦ -f a) = -s.sup' hs f := by
  have h := finset_sup'_neg s hs (fun a ↦ -f a); simp only [neg_neg] at h; linarith

private lemma eq_add_smul_one_of_mk_eq {ι : Type*} {x y : ι → ℝ}
    (h : TropicalTorus.mk x = TropicalTorus.mk y) : ∃ c : ℝ, x = y + c • (1 : ι → ℝ) := by
  obtain ⟨c, hc⟩ := TropicalTorus.mk_eq_mk_iff.mp h; exact ⟨c, funext fun i ↦ by
    simp only [Pi.add_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one]; linarith [hc i]⟩

private lemma univ_sup'_diff_triangle {ι : Type*} [Fintype ι] [Nonempty ι] (x y z : ι → ℝ) :
    Finset.univ.sup' Finset.univ_nonempty (fun i ↦ x i - z i) ≤
      Finset.univ.sup' Finset.univ_nonempty (fun i ↦ x i - y i) +
        Finset.univ.sup' Finset.univ_nonempty (fun i ↦ y i - z i) :=
  Finset.sup'_le _ _ fun i hi ↦
    by linarith [Finset.le_sup' (fun j ↦ x j - y j) hi, Finset.le_sup' (fun j ↦ y j - z j) hi]

end FinsetExtremumHelpers

/-! ### Asymmetric and Symmetric Tropical Distances -/

section Distances

variable {ι : Type*}

/-- Representative-level asymmetric tropical distance on $\mathbb{R}^\iota$. -/
noncomputable def rawTropicalAsymDist [Finite ι] (x y : ι → ℝ) : ℝ := by
  classical
  exact if h : Nonempty ι then have : Fintype ι := Fintype.ofFinite ι
    ∑ i : ι, (y i - x i) + (Fintype.card ι : ℝ) *
      Finset.univ.sup' (Finset.univ_nonempty_iff.mpr h) (fun i ↦ x i - y i) else 0

theorem rawTropicalAsymDist_of_nonempty [Fintype ι] [Nonempty ι] (x y : ι → ℝ) :
    rawTropicalAsymDist x y = ∑ i : ι, (y i - x i) +
      (Fintype.card ι : ℝ) * Finset.univ.sup' Finset.univ_nonempty (fun i ↦ x i - y i) := by
  classical
  unfold rawTropicalAsymDist; split_ifs; convert rfl

@[simp] theorem rawTropicalAsymDist_of_isEmpty [Finite ι] [IsEmpty ι] (x y : ι → ℝ) :
    rawTropicalAsymDist x y = 0 := by
  classical
  unfold rawTropicalAsymDist; split_ifs with h
  · exact absurd h (not_nonempty_iff.mpr ‹IsEmpty ι›)
  · rfl

/-- Sum-of-excesses formula $d_\Delta(x, y) = \sum_i (\max_j (x_j - y_j) - (x_i - y_i))$. -/
theorem rawTropicalAsymDist_eq_sum_sup'_sub [Fintype ι] [Nonempty ι] (x y : ι → ℝ) :
    rawTropicalAsymDist x y =
      ∑ i : ι, (Finset.univ.sup' Finset.univ_nonempty (fun j ↦ x j - y j) - (x i - y i)) := by
  rw [rawTropicalAsymDist_of_nonempty]
  conv_rhs => rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [show ∑ i : ι, (y i - x i) = -∑ i : ι, (x i - y i) from by
    rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun i _ ↦ by ring]; ring

/-- Shift invariance of `rawTropicalAsymDist` under adding constant vectors. -/
theorem rawTropicalAsymDist_add_smul_one [Finite ι] (x y : ι → ℝ) (c d : ℝ) :
    rawTropicalAsymDist (x + c • (1 : ι → ℝ)) (y + d • (1 : ι → ℝ)) = rawTropicalAsymDist x y := by
  have := Fintype.ofFinite ι; by_cases hne : Nonempty ι
  · rw [rawTropicalAsymDist_of_nonempty, rawTropicalAsymDist_of_nonempty,
      show ∑ i : ι, ((y + d • (1 : ι → ℝ)) i - (x + c • (1 : ι → ℝ)) i) =
        ∑ i : ι, (y i - x i) + (Fintype.card ι : ℝ) * (d - c) from by
        simp only [Pi.add_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one]
        simp_rw [show ∀ i : ι, y i + d - (x i + c) = (y i - x i) + (d - c) from fun i ↦ by ring,
          Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul],
      show (fun i : ι ↦ (x + c • (1 : ι → ℝ)) i - (y + d • (1 : ι → ℝ)) i) =
        fun i ↦ (x i - y i) + (c - d) from funext fun i ↦ by
          simp only [Pi.add_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one]; ring,
      finset_sup'_add_const]; ring
  · have : IsEmpty ι := not_nonempty_iff.mp hne; simp

theorem rawTropicalAsymDist_eq_of_mk_eq [Finite ι] {x₁ x₂ y₁ y₂ : ι → ℝ}
    (hx : TropicalTorus.mk x₁ = TropicalTorus.mk x₂)
    (hy : TropicalTorus.mk y₁ = TropicalTorus.mk y₂) :
    rawTropicalAsymDist x₁ y₁ = rawTropicalAsymDist x₂ y₂ := by
  obtain ⟨c, rfl⟩ := eq_add_smul_one_of_mk_eq hx; obtain ⟨d, rfl⟩ := eq_add_smul_one_of_mk_eq hy
  exact rawTropicalAsymDist_add_smul_one x₂ y₂ c d

/-- Asymmetric tropical distance on `TropicalTorus ι`, lifted from `rawTropicalAsymDist`. -/
noncomputable def tropicalAsymDist [Finite ι] : TropicalTorus ι → TropicalTorus ι → ℝ :=
  Quotient.lift₂ rawTropicalAsymDist fun _ _ _ _ hx hy ↦
    rawTropicalAsymDist_eq_of_mk_eq (Quotient.sound hx) (Quotient.sound hy)

@[simp, grind =] theorem tropicalAsymDist_mk [Finite ι] (x y : ι → ℝ) :
    tropicalAsymDist (TropicalTorus.mk x) (TropicalTorus.mk y) = rawTropicalAsymDist x y := rfl

/-- Nonnegativity of `tropicalAsymDist`. -/
theorem tropicalAsymDist_nonneg [Finite ι] (p q : TropicalTorus ι) : 0 ≤ tropicalAsymDist p q := by
  have := Fintype.ofFinite ι; obtain ⟨x, rfl⟩ := TropicalTorus.exists_mk p
  obtain ⟨y, rfl⟩ := TropicalTorus.exists_mk q; by_cases hne : Nonempty ι
  · rw [tropicalAsymDist_mk, rawTropicalAsymDist_eq_sum_sup'_sub]
    exact Finset.sum_nonneg fun i _ ↦
      sub_nonneg.mpr (Finset.le_sup' (fun j ↦ x j - y j) (Finset.mem_univ i))
  · have : IsEmpty ι := not_nonempty_iff.mp hne; simp

@[simp] theorem tropicalAsymDist_self [Finite ι] (p : TropicalTorus ι) :
    tropicalAsymDist p p = 0 := by
  have := Fintype.ofFinite ι; obtain ⟨x, rfl⟩ := TropicalTorus.exists_mk p
  by_cases hne : Nonempty ι
  · simp [rawTropicalAsymDist_of_nonempty]
  · have : IsEmpty ι := not_nonempty_iff.mp hne; simp

/-- Point separation for `tropicalAsymDist`: $d_\Delta(p, q) = 0 \iff p = q$. -/
theorem tropicalAsymDist_eq_zero_iff [Finite ι] {p q : TropicalTorus ι} :
    tropicalAsymDist p q = 0 ↔ p = q := by
  have := Fintype.ofFinite ι; refine ⟨fun h ↦ ?_, fun h ↦ h ▸ tropicalAsymDist_self p⟩
  obtain ⟨x, rfl⟩ := TropicalTorus.exists_mk p; obtain ⟨y, rfl⟩ := TropicalTorus.exists_mk q
  by_cases hne : Nonempty ι
  · rw [tropicalAsymDist_mk, rawTropicalAsymDist_eq_sum_sup'_sub] at h
    have hz := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ sub_nonneg.mpr
      (Finset.le_sup' (fun j ↦ x j - y j) (Finset.mem_univ i))).mp h
    exact TropicalTorus.mk_eq_mk_iff.mpr ⟨Finset.univ.sup' Finset.univ_nonempty
      (fun j ↦ x j - y j), fun i ↦ by linarith [hz i (Finset.mem_univ i)]⟩
  · have : IsEmpty ι := not_nonempty_iff.mp hne
    have : Subsingleton (TropicalTorus ι) := TropicalTorus.subsingleton_of_subsingleton_index
    exact Subsingleton.elim _ _

/-- Oriented triangle inequality for `tropicalAsymDist`. -/
theorem tropicalAsymDist_triangle [Finite ι] (p q r : TropicalTorus ι) :
    tropicalAsymDist p r ≤ tropicalAsymDist p q + tropicalAsymDist q r := by
  have := Fintype.ofFinite ι; obtain ⟨x, rfl⟩ := TropicalTorus.exists_mk p
  obtain ⟨y, rfl⟩ := TropicalTorus.exists_mk q; obtain ⟨z, rfl⟩ := TropicalTorus.exists_mk r
  by_cases hne : Nonempty ι
  · simp only [tropicalAsymDist_mk, rawTropicalAsymDist_of_nonempty]
    have hsum : ∑ i : ι, (z i - x i) = ∑ i : ι, (y i - x i) + ∑ i : ι, (z i - y i) := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ ↦ by ring
    have hsup := univ_sup'_diff_triangle x y z
    have hcard : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _; nlinarith
  · have : IsEmpty ι := not_nonempty_iff.mp hne; simp

@[simp] theorem tropicalAsymDist_add_left [Finite ι] (z p q : TropicalTorus ι) :
    tropicalAsymDist (z + p) (z + q) = tropicalAsymDist p q := by
  have := Fintype.ofFinite ι; obtain ⟨a, rfl⟩ := TropicalTorus.exists_mk z
  obtain ⟨x, rfl⟩ := TropicalTorus.exists_mk p; obtain ⟨y, rfl⟩ := TropicalTorus.exists_mk q
  rw [← map_add, ← map_add, tropicalAsymDist_mk, tropicalAsymDist_mk]; by_cases hne : Nonempty ι
  · simp only [rawTropicalAsymDist_of_nonempty, Pi.add_apply]
    simp_rw [show ∀ i : ι, a i + y i - (a i + x i) = y i - x i from fun i ↦ by ring,
      show ∀ i : ι, a i + x i - (a i + y i) = x i - y i from fun i ↦ by ring]
  · have : IsEmpty ι := not_nonempty_iff.mp hne; simp

/-- When `Fintype.card ι ≤ 2`, `tropicalAsymDist` is symmetric. -/
theorem tropicalAsymDist_comm_of_card_le_two [Fintype ι] (hcard : Fintype.card ι ≤ 2)
    (p q : TropicalTorus ι) : tropicalAsymDist p q = tropicalAsymDist q p := by
  classical
  obtain ⟨x, rfl⟩ := TropicalTorus.exists_mk p; obtain ⟨y, rfl⟩ := TropicalTorus.exists_mk q
  rcases Nat.lt_or_eq_of_le hcard with hlt | heq
  · have : Subsingleton ι := Fintype.card_le_one_iff_subsingleton.mp (Nat.lt_succ_iff.mp hlt)
    have : Subsingleton (TropicalTorus ι) := TropicalTorus.subsingleton_of_subsingleton_index
    rw [Subsingleton.elim (TropicalTorus.mk x) (TropicalTorus.mk y)]
  · have hne : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
    obtain ⟨a, b, hab, huniv⟩ := Finset.card_eq_two.mp (Finset.card_univ.trans heq)
    have hpair (f : ι → ℝ) : ∑ i : ι, f i = f a + f b := by rw [← Finset.sum_pair hab, ← huniv]
    have hmax (f : ι → ℝ) : Finset.univ.sup' Finset.univ_nonempty f = max (f a) (f b) :=
      le_antisymm (Finset.sup'_le _ _ fun i _ ↦ by
        rcases Finset.mem_insert.mp (huniv ▸ Finset.mem_univ i) with rfl | hb
        · exact le_max_left _ _
        · rw [Finset.mem_singleton.mp hb]; exact le_max_right _ _)
        (max_le (Finset.le_sup' f (Finset.mem_univ a)) (Finset.le_sup' f (Finset.mem_univ b)))
    rw [tropicalAsymDist_mk, tropicalAsymDist_mk, rawTropicalAsymDist_of_nonempty,
      rawTropicalAsymDist_of_nonempty, heq, hpair, hpair, hmax, hmax]; norm_num
    rcases le_total (x a - y a) (x b - y b) with h | h
    · rw [max_eq_right h, max_eq_left (by linarith : y a - x a ≥ y b - x b)]; ring
    · rw [max_eq_left h, max_eq_right (by linarith : y a - x a ≤ y b - x b)]; ring

private lemma raw_neg_single_dist [Fintype ι] [DecidableEq ι] (hcard : 2 ≤ Fintype.card ι)
    (i : ι) :
    tropicalAsymDist 0 (TropicalTorus.mk (-Pi.single i (1 : ℝ))) = (Fintype.card ι : ℝ) - 1 ∧
      tropicalAsymDist (TropicalTorus.mk (-Pi.single i (1 : ℝ))) 0 = 1 := by
  have hne : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  have h0 : (0 : TropicalTorus ι) = TropicalTorus.mk 0 := (map_zero TropicalTorus.mk).symm
  obtain ⟨k, hki⟩ := Fintype.exists_ne_of_one_lt_card hcard i
  rw [h0, tropicalAsymDist_mk, tropicalAsymDist_mk, rawTropicalAsymDist_of_nonempty,
    rawTropicalAsymDist_of_nonempty]
  have hsup1 : Finset.univ.sup' Finset.univ_nonempty
      (fun j : ι ↦ (0 : ι → ℝ) j - (-Pi.single i (1 : ℝ) : ι → ℝ) j) = 1 :=
    le_antisymm (Finset.sup'_le _ _ fun j _ ↦ by by_cases hj : j = i <;> simp [hj])
      ((by simp : (1 : ℝ) = (0 : ι → ℝ) i - (-Pi.single i (1 : ℝ) : ι → ℝ) i).trans_le
        (Finset.le_sup' (fun j : ι ↦ (0 : ι → ℝ) j - (-Pi.single i (1 : ℝ) : ι → ℝ) j)
          (Finset.mem_univ i)))
  have hsup2 : Finset.univ.sup' Finset.univ_nonempty
      (fun j : ι ↦ (-Pi.single i (1 : ℝ) : ι → ℝ) j - (0 : ι → ℝ) j) = 0 :=
    le_antisymm (Finset.sup'_le _ _ fun j _ ↦ by by_cases hj : j = i <;> simp [hj])
      ((by simp [hki] : (0 : ℝ) = (-Pi.single i (1 : ℝ) : ι → ℝ) k - (0 : ι → ℝ) k).trans_le
        (Finset.le_sup' (fun j : ι ↦ (-Pi.single i (1 : ℝ) : ι → ℝ) j - (0 : ι → ℝ) j)
          (Finset.mem_univ k)))
  rw [show ∑ j : ι, ((-Pi.single i (1 : ℝ) : ι → ℝ) j - (0 : ι → ℝ) j) = -1 by simp,
    show ∑ j : ι, ((0 : ι → ℝ) j - (-Pi.single i (1 : ℝ) : ι → ℝ) j) = 1 by simp, hsup1, hsup2]
  exact ⟨by ring, by ring⟩

/-- Representative-level symmetric tropical distance $\max_i (x_i - y_i) - \min_i (x_i - y_i)$. -/
noncomputable def rawTropicalSymDist [Finite ι] (x y : ι → ℝ) : ℝ := by
  classical
  exact if h : Nonempty ι then have : Fintype ι := Fintype.ofFinite ι
    Finset.univ.sup' (Finset.univ_nonempty_iff.mpr h) (fun i ↦ x i - y i) -
      Finset.univ.inf' (Finset.univ_nonempty_iff.mpr h) (fun i ↦ x i - y i) else 0

theorem rawTropicalSymDist_of_nonempty [Fintype ι] [Nonempty ι] (x y : ι → ℝ) :
    rawTropicalSymDist x y = Finset.univ.sup' Finset.univ_nonempty (fun i ↦ x i - y i) -
      Finset.univ.inf' Finset.univ_nonempty (fun i ↦ x i - y i) := by
  classical
  unfold rawTropicalSymDist; split_ifs; convert rfl

@[simp] theorem rawTropicalSymDist_of_isEmpty [Finite ι] [IsEmpty ι] (x y : ι → ℝ) :
    rawTropicalSymDist x y = 0 := by
  classical
  unfold rawTropicalSymDist; split_ifs with h
  · exact absurd h (not_nonempty_iff.mpr ‹IsEmpty ι›)
  · rfl

theorem rawTropicalSymDist_eq_of_mk_eq [Finite ι] {x₁ x₂ y₁ y₂ : ι → ℝ}
    (hx : TropicalTorus.mk x₁ = TropicalTorus.mk x₂)
    (hy : TropicalTorus.mk y₁ = TropicalTorus.mk y₂) :
    rawTropicalSymDist x₁ y₁ = rawTropicalSymDist x₂ y₂ := by
  have := Fintype.ofFinite ι; obtain ⟨c, hc⟩ := TropicalTorus.mk_eq_mk_iff.mp hx
  obtain ⟨d, hd⟩ := TropicalTorus.mk_eq_mk_iff.mp hy; by_cases hne : Nonempty ι
  · rw [rawTropicalSymDist_of_nonempty, rawTropicalSymDist_of_nonempty,
      show (fun i : ι ↦ x₁ i - y₁ i) = fun i ↦ (x₂ i - y₂ i) + (c - d) from
        funext fun i ↦ by linarith [hc i, hd i], finset_sup'_add_const, finset_inf'_add_const]; ring
  · have : IsEmpty ι := not_nonempty_iff.mp hne; simp

/-- Symmetric tropical distance on `TropicalTorus ι`, lifted from `rawTropicalSymDist`. -/
noncomputable def tropicalSymDist [Finite ι] : TropicalTorus ι → TropicalTorus ι → ℝ :=
  Quotient.lift₂ rawTropicalSymDist fun _ _ _ _ hx hy ↦
    rawTropicalSymDist_eq_of_mk_eq (Quotient.sound hx) (Quotient.sound hy)

@[simp, grind =] theorem tropicalSymDist_mk [Finite ι] (x y : ι → ℝ) :
    tropicalSymDist (TropicalTorus.mk x) (TropicalTorus.mk y) = rawTropicalSymDist x y := rfl

/-- Nonnegativity of `tropicalSymDist`. -/
theorem tropicalSymDist_nonneg [Finite ι] (p q : TropicalTorus ι) : 0 ≤ tropicalSymDist p q := by
  have := Fintype.ofFinite ι; obtain ⟨x, rfl⟩ := TropicalTorus.exists_mk p
  obtain ⟨y, rfl⟩ := TropicalTorus.exists_mk q; by_cases hne : Nonempty ι
  · have : Nonempty ι := hne; obtain ⟨i₀⟩ := hne
    rw [tropicalSymDist_mk, rawTropicalSymDist_of_nonempty]
    exact sub_nonneg.mpr ((Finset.inf'_le (fun i ↦ x i - y i) (Finset.mem_univ i₀)).trans
      (Finset.le_sup' (fun i ↦ x i - y i) (Finset.mem_univ i₀)))
  · have : IsEmpty ι := not_nonempty_iff.mp hne; simp

@[simp] theorem tropicalSymDist_self [Finite ι] (p : TropicalTorus ι) :
    tropicalSymDist p p = 0 := by
  have := Fintype.ofFinite ι; obtain ⟨x, rfl⟩ := TropicalTorus.exists_mk p
  by_cases hne : Nonempty ι
  · simp [rawTropicalSymDist_of_nonempty]
  · have : IsEmpty ι := not_nonempty_iff.mp hne; simp

/-- Symmetry of `tropicalSymDist`. -/
theorem tropicalSymDist_comm [Finite ι] (p q : TropicalTorus ι) :
    tropicalSymDist p q = tropicalSymDist q p := by
  have := Fintype.ofFinite ι; obtain ⟨x, rfl⟩ := TropicalTorus.exists_mk p
  obtain ⟨y, rfl⟩ := TropicalTorus.exists_mk q; by_cases hne : Nonempty ι
  · simp only [tropicalSymDist_mk, rawTropicalSymDist_of_nonempty]
    rw [show (fun i : ι ↦ y i - x i) = fun i ↦ -(x i - y i) from funext fun i ↦ by ring,
      finset_sup'_neg, finset_inf'_neg]; ring
  · have : IsEmpty ι := not_nonempty_iff.mp hne; simp

/-- Point separation for `tropicalSymDist`. -/
theorem tropicalSymDist_eq_zero_iff [Finite ι] {p q : TropicalTorus ι} :
    tropicalSymDist p q = 0 ↔ p = q := by
  have := Fintype.ofFinite ι; refine ⟨fun h ↦ ?_, fun h ↦ h ▸ tropicalSymDist_self p⟩
  obtain ⟨x, rfl⟩ := TropicalTorus.exists_mk p; obtain ⟨y, rfl⟩ := TropicalTorus.exists_mk q
  by_cases hne : Nonempty ι
  · rw [tropicalSymDist_mk, rawTropicalSymDist_of_nonempty, sub_eq_zero] at h
    exact TropicalTorus.mk_eq_mk_iff.mpr
      ⟨Finset.univ.inf' Finset.univ_nonempty (fun i ↦ x i - y i), fun i ↦ le_antisymm
        (h ▸ Finset.le_sup' (fun j ↦ x j - y j) (Finset.mem_univ i))
        (Finset.inf'_le (fun j ↦ x j - y j) (Finset.mem_univ i))⟩
  · have : IsEmpty ι := not_nonempty_iff.mp hne
    have : Subsingleton (TropicalTorus ι) := TropicalTorus.subsingleton_of_subsingleton_index
    exact Subsingleton.elim _ _

/-- Triangle inequality for `tropicalSymDist`. -/
theorem tropicalSymDist_triangle [Finite ι] (p q r : TropicalTorus ι) :
    tropicalSymDist p r ≤ tropicalSymDist p q + tropicalSymDist q r := by
  have := Fintype.ofFinite ι; obtain ⟨x, rfl⟩ := TropicalTorus.exists_mk p
  obtain ⟨y, rfl⟩ := TropicalTorus.exists_mk q; obtain ⟨z, rfl⟩ := TropicalTorus.exists_mk r
  by_cases hne : Nonempty ι
  · simp only [tropicalSymDist_mk, rawTropicalSymDist_of_nonempty]
    have hsup := univ_sup'_diff_triangle x y z
    have hinf : Finset.univ.inf' Finset.univ_nonempty (fun i ↦ x i - y i) +
          Finset.univ.inf' Finset.univ_nonempty (fun i ↦ y i - z i) ≤
        Finset.univ.inf' Finset.univ_nonempty (fun i ↦ x i - z i) := Finset.le_inf' _ _ fun i hi ↦
      by linarith [Finset.inf'_le (fun j ↦ x j - y j) hi, Finset.inf'_le (fun j ↦ y j - z j) hi]
    linarith
  · have : IsEmpty ι := not_nonempty_iff.mp hne; simp

/-- Lower bound: $d_{\mathrm{sym}}(p, q) \le d_\Delta(p, q)$. -/
theorem tropicalSymDist_le_tropicalAsymDist [Finite ι] (p q : TropicalTorus ι) :
    tropicalSymDist p q ≤ tropicalAsymDist p q := by
  have := Fintype.ofFinite ι; obtain ⟨x, rfl⟩ := TropicalTorus.exists_mk p
  obtain ⟨y, rfl⟩ := TropicalTorus.exists_mk q; by_cases hne : Nonempty ι
  · rw [tropicalSymDist_mk, rawTropicalSymDist_of_nonempty, tropicalAsymDist_mk,
      rawTropicalAsymDist_eq_sum_sup'_sub]
    obtain ⟨j₀, hj₀, hinf⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun i ↦ x i - y i)
    rw [hinf]; exact Finset.single_le_sum (f := fun i : ι ↦
      Finset.univ.sup' Finset.univ_nonempty (fun j ↦ x j - y j) - (x i - y i))
      (fun i _ ↦ sub_nonneg.mpr (Finset.le_sup' (fun j ↦ x j - y j) (Finset.mem_univ i))) hj₀
  · have : IsEmpty ι := not_nonempty_iff.mp hne; simp

/-- Upper bound: $d_\Delta(p, q) \le (|\iota| - 1)\, d_{\mathrm{sym}}(p, q)$. -/
theorem tropicalAsymDist_le_card_sub_one_mul_tropicalSymDist [Fintype ι]
    (p q : TropicalTorus ι) :
    tropicalAsymDist p q ≤ ((Fintype.card ι : ℝ) - 1) * tropicalSymDist p q := by
  classical
  obtain ⟨x, rfl⟩ := TropicalTorus.exists_mk p; obtain ⟨y, rfl⟩ := TropicalTorus.exists_mk q
  by_cases hne : Nonempty ι
  · rw [tropicalAsymDist_mk, rawTropicalAsymDist_eq_sum_sup'_sub, tropicalSymDist_mk,
      rawTropicalSymDist_of_nonempty]
    obtain ⟨i₀, hi₀, hsup⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i ↦ x i - y i)
    rw [← Finset.add_sum_erase Finset.univ _ hi₀, ← hsup, sub_self, zero_add]
    have hsum := Finset.sum_le_sum (s := Finset.univ.erase i₀) fun i _ ↦
      sub_le_sub_left (Finset.inf'_le (fun j ↦ x j - y j) (Finset.mem_univ i))
        (Finset.univ.sup' Finset.univ_nonempty (fun j ↦ x j - y j))
    have hconst : ∑ _i ∈ Finset.univ.erase i₀,
        (Finset.univ.sup' Finset.univ_nonempty (fun j ↦ x j - y j) -
          Finset.univ.inf' Finset.univ_nonempty (fun j ↦ x j - y j)) =
        ((Fintype.card ι : ℝ) - 1) *
          (Finset.univ.sup' Finset.univ_nonempty (fun j ↦ x j - y j) -
            Finset.univ.inf' Finset.univ_nonempty (fun j ↦ x j - y j)) := by
      rw [Finset.sum_const, Finset.card_erase_of_mem hi₀, Finset.card_univ, nsmul_eq_mul,
        Nat.cast_sub Fintype.card_pos, Nat.cast_one]
    exact hsum.trans_eq hconst
  · have : IsEmpty ι := not_nonempty_iff.mp hne; simp

/-- Canonical `MetricSpace` structure on `TropicalTorus ι` induced by `tropicalSymDist`. -/
@[instance_reducible]
noncomputable def symMetricSpace [Finite ι] : MetricSpace (TropicalTorus ι) where
  dist := tropicalSymDist; dist_self := tropicalSymDist_self; dist_comm := tropicalSymDist_comm
  dist_triangle := tropicalSymDist_triangle
  eq_of_dist_eq_zero h := tropicalSymDist_eq_zero_iff.mp h

@[simp] theorem dist_symMetricSpace [Finite ι] (p q : TropicalTorus ι) :
    @dist (TropicalTorus ι) symMetricSpace.toDist p q = tropicalSymDist p q := rfl

end Distances

end Tropical

namespace Metric

variable {ι : Type*}

/-- The asymmetric tropical distance `Tropical.tropicalAsymDist` is a weak metric on
`Tropical.TropicalTorus ι`. -/
theorem isWeakMetric_tropicalAsymDist [Finite ι] :
    IsWeakMetric (Tropical.tropicalAsymDist (ι := ι)) :=
  isWeakMetric_iff.mpr ⟨QuasiUniformity.isQuasiPseudometric_iff.mpr
    ⟨QuasiUniformity.isPremetric_iff.mpr
      ⟨Tropical.tropicalAsymDist_nonneg, Tropical.tropicalAsymDist_self⟩,
      Tropical.tropicalAsymDist_triangle⟩, fun _ _ h ↦ Tropical.tropicalAsymDist_eq_zero_iff.mp h⟩

/-- When `3 ≤ Fintype.card ι`, `Tropical.tropicalAsymDist` is a strictly asymmetric weak metric on
`Tropical.TropicalTorus ι`. -/
theorem isAsymmetricWeakMetric_tropicalAsymDist [Fintype ι] (hcard : 3 ≤ Fintype.card ι) :
    IsAsymmetricWeakMetric (Tropical.tropicalAsymDist (ι := ι)) := by
  classical
  obtain ⟨i₀⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card ι)
  have hvals := Tropical.raw_neg_single_dist (by omega : 2 ≤ Fintype.card ι) i₀
  refine isAsymmetricWeakMetric_iff.mpr
    ⟨isWeakMetric_tropicalAsymDist, 0, Tropical.TropicalTorus.mk (-Pi.single i₀ (1 : ℝ)), ?_⟩
  rw [hvals.1, hvals.2]
  have h3 : (3 : ℝ) ≤ Fintype.card ι := by exact_mod_cast hcard
  linarith

end Metric

namespace Tropical

/-! ### Unit Ball, Simplex Gauge, Skewness, and Pseudo-Triangle Inequality -/

section SimplexGaugeAndSkewness

variable {ι : Type*}

private lemma mem_range_stdSimplex_iff [Fintype ι] {v : ι → ℝ} :
    v ∈ Set.range (fun w : Convexity.StdSimplex ℝ ι ↦ (w.weights : ι → ℝ)) ↔
      (∀ i : ι, 0 ≤ v i) ∧ ∑ i : ι, v i = 1 := by
  rw [Convexity.StdSimplex.range_toFun_comp_weights]; simp

/-- Forward unit-ball characterization around `0` in terms of standard-simplex shifts. -/
theorem tropicalAsymDist_zero_mk_le_one_iff [Finite ι] [Nonempty ι] (y : ι → ℝ) :
    tropicalAsymDist 0 (TropicalTorus.mk y) ≤ 1 ↔ ∃ c : ℝ, (fun i ↦ y i - c) ∈
      Set.range (fun w : Convexity.StdSimplex ℝ ι ↦ (w.weights : ι → ℝ)) := by
  have := Fintype.ofFinite ι
  have h0 : (0 : TropicalTorus ι) = TropicalTorus.mk 0 := (map_zero TropicalTorus.mk).symm
  rw [h0, tropicalAsymDist_mk, rawTropicalAsymDist_of_nonempty]
  have hsup : Finset.univ.sup' Finset.univ_nonempty (fun i : ι ↦ (0 : ι → ℝ) i - y i) =
      -Finset.univ.inf' Finset.univ_nonempty y := by
    rw [show (fun i : ι ↦ (0 : ι → ℝ) i - y i) = fun i ↦ -y i from funext fun i ↦ by simp,
      finset_sup'_neg]
  set m : ℝ := Finset.univ.inf' Finset.univ_nonempty y
  have hdist : ∑ i : ι, (y i - (0 : ι → ℝ) i) + (Fintype.card ι : ℝ) * (-m) =
      ∑ i : ι, (y i - m) := by
    have hR : ∑ i : ι, (y i - m) = ∑ i : ι, y i - (Fintype.card ι : ℝ) * m := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    simp only [Pi.zero_apply, sub_zero] at *; rw [hR]; ring
  rw [hsup, hdist]; constructor
  · intro hle; have hc : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
    let s : ℝ := ∑ i : ι, (y i - m)
    refine ⟨m - (1 - s) / (Fintype.card ι : ℝ), mem_range_stdSimplex_iff.mpr ⟨fun i ↦ ?_, ?_⟩⟩
    · linarith [sub_nonneg.mpr (Finset.inf'_le y (Finset.mem_univ i)),
        div_nonneg (sub_nonneg.mpr hle) hc.le]
    · simp_rw [show ∀ i : ι, y i - (m - (1 - s) / (Fintype.card ι : ℝ)) =
          (y i - m) + (1 - s) / (Fintype.card ι : ℝ) from fun i ↦ by ring, Finset.sum_add_distrib,
        Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_cancel₀ _ hc.ne']
      change s + (1 - s) = 1; ring
  · rintro ⟨c, hc⟩; obtain ⟨hc0, hc1⟩ := mem_range_stdSimplex_iff.mp hc
    have hcm : c ≤ m := Finset.le_inf' Finset.univ_nonempty y fun i _ ↦ sub_nonneg.mp (hc0 i)
    exact (Finset.sum_le_sum fun i _ ↦ by linarith).trans_eq hc1

/-- Attainment of the standard-simplex gauge representation $y = x + d_\Delta(x, y) \cdot [v]$. -/
theorem exists_stdSimplex_eq_add_smul_tropicalAsymDist [Finite ι] [Nonempty ι]
    (x y : TropicalTorus ι) : ∃ v ∈ Set.range (fun w : Convexity.StdSimplex ℝ ι ↦
      (w.weights : ι → ℝ)), y = x + tropicalAsymDist x y • TropicalTorus.mk v := by
  classical
  have := Fintype.ofFinite ι; obtain ⟨x₀, rfl⟩ := TropicalTorus.exists_mk x
  obtain ⟨y₀, rfl⟩ := TropicalTorus.exists_mk y
  set d : ℝ := tropicalAsymDist (TropicalTorus.mk x₀) (TropicalTorus.mk y₀)
  rcases eq_or_lt_of_le (tropicalAsymDist_nonneg (TropicalTorus.mk x₀) (TropicalTorus.mk y₀)) with
      hd0 | hdpos
  · obtain ⟨i₀⟩ := ‹Nonempty ι›; have hdz : d = 0 := hd0.symm
    refine ⟨Pi.single i₀ (1 : ℝ), mem_range_stdSimplex_iff.mpr ⟨fun j ↦ ?_, by simp⟩, ?_⟩
    · by_cases hji : j = i₀ <;> simp [hji]
    · rw [hdz, zero_smul, add_zero, tropicalAsymDist_eq_zero_iff.mp hdz]
  · set m : ℝ := Finset.univ.inf' Finset.univ_nonempty (fun i ↦ y₀ i - x₀ i)
    have hdist_eq : d = ∑ i : ι, ((y₀ i - x₀ i) - m) := by
      change tropicalAsymDist (TropicalTorus.mk x₀) (TropicalTorus.mk y₀) = _
      rw [tropicalAsymDist_mk, rawTropicalAsymDist_of_nonempty,
        show Finset.univ.sup' Finset.univ_nonempty (fun i ↦ x₀ i - y₀ i) = -m from by
          rw [show (fun i : ι ↦ x₀ i - y₀ i) = fun i ↦ -(y₀ i - x₀ i) from funext fun i ↦ by ring,
            finset_sup'_neg],
        show ∑ i : ι, ((y₀ i - x₀ i) - m) = ∑ i : ι, (y₀ i - x₀ i) - (Fintype.card ι : ℝ) * m
          from by rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]]
      ring
    let v : ι → ℝ := fun i ↦ ((y₀ i - x₀ i) - m) / d
    refine ⟨v, mem_range_stdSimplex_iff.mpr ⟨fun i ↦ div_nonneg (sub_nonneg.mpr
        (Finset.inf'_le (fun j ↦ y₀ j - x₀ j) (Finset.mem_univ i))) hdpos.le, ?_⟩, ?_⟩
    · simp_rw [v, div_eq_mul_inv, ← Finset.sum_mul, ← hdist_eq]; exact mul_inv_cancel₀ hdpos.ne'
    · rw [← map_smul, ← map_add]; refine TropicalTorus.mk_eq_mk_iff.mpr ⟨m, fun i ↦ ?_⟩
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, v]
      rw [mul_div_cancel₀ _ hdpos.ne']; ring

/-- Standard-simplex gauge formula for `tropicalAsymDist`. -/
theorem tropicalAsymDist_eq_sInf_simplex [Finite ι] [Nonempty ι] (x y : TropicalTorus ι) :
    tropicalAsymDist x y = sInf {r : ℝ | 0 ≤ r ∧ ∃ v ∈ Set.range
        (fun w : Convexity.StdSimplex ℝ ι ↦ (w.weights : ι → ℝ)),
        y = x + r • TropicalTorus.mk v} := by
  have := Fintype.ofFinite ι
  let S : Set ℝ := {r : ℝ | 0 ≤ r ∧ ∃ v ∈ Set.range
    (fun w : Convexity.StdSimplex ℝ ι ↦ (w.weights : ι → ℝ)), y = x + r • TropicalTorus.mk v}
  obtain ⟨v₀, hv₀_mem, hv₀_eq⟩ := exists_stdSimplex_eq_add_smul_tropicalAsymDist x y
  have hd_mem : tropicalAsymDist x y ∈ S := ⟨tropicalAsymDist_nonneg x y, v₀, hv₀_mem, hv₀_eq⟩
  refine le_antisymm (le_csInf ⟨_, hd_mem⟩ fun r ⟨hr0, v, hv_mem, hyeq⟩ ↦ ?_)
    (csInf_le ⟨0, fun _ hr ↦ hr.1⟩ hd_mem)
  obtain ⟨hv_nonneg, hv_sum⟩ := mem_range_stdSimplex_iff.mp hv_mem
  obtain ⟨x₀, rfl⟩ := TropicalTorus.exists_mk x; rw [hyeq]
  conv_lhs => arg 1; rw [← add_zero (TropicalTorus.mk x₀)]
  rw [tropicalAsymDist_add_left]
  have h0 : (0 : TropicalTorus ι) = TropicalTorus.mk 0 := (map_zero TropicalTorus.mk).symm
  rw [h0, ← map_smul, tropicalAsymDist_mk, rawTropicalAsymDist_of_nonempty]
  have hsum : ∑ i : ι, ((r • v) i - (0 : ι → ℝ) i) = r := by
    simp_rw [Pi.zero_apply, sub_zero, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, hv_sum, mul_one]
  have hsup : Finset.univ.sup' Finset.univ_nonempty (fun i : ι ↦ (0 : ι → ℝ) i - (r • v) i) ≤ 0 :=
    Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ by
      simp only [Pi.zero_apply, zero_sub, Pi.smul_apply, smul_eq_mul, neg_nonpos]
      exact mul_nonneg hr0 (hv_nonneg i)
  have hcard : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _; nlinarith

/-- Skewness bound: when $2 \le |\iota|$, $d_\Delta(x, y) \le (|\iota| - 1)\, d_\Delta(y, x)$. -/
theorem tropicalAsymDist_skewness [Fintype ι] (hcard : 2 ≤ Fintype.card ι)
    (x y : TropicalTorus ι) :
    tropicalAsymDist x y ≤ ((Fintype.card ι : ℝ) - 1) * tropicalAsymDist y x := by
  have h2 : tropicalSymDist x y ≤ tropicalAsymDist y x := by
    rw [tropicalSymDist_comm]; exact tropicalSymDist_le_tropicalAsymDist y x
  have hnonneg : (0 : ℝ) ≤ (Fintype.card ι : ℝ) - 1 := by
    have h2' : (2 : ℝ) ≤ Fintype.card ι := by exact_mod_cast hcard
    linarith
  exact (tropicalAsymDist_le_card_sub_one_mul_tropicalSymDist x y).trans
    (mul_le_mul_of_nonneg_left h2 hnonneg)

/-- Tightness witness for the skewness bound when $2 \le |\iota|$. -/
theorem exists_tropicalAsymDist_skewness_eq [Fintype ι] (hcard : 2 ≤ Fintype.card ι) :
    ∃ x y : TropicalTorus ι, x ≠ y ∧ tropicalAsymDist y x = 1 ∧
      tropicalAsymDist x y = ((Fintype.card ι : ℝ) - 1) * tropicalAsymDist y x := by
  classical
  obtain ⟨i₀⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card ι)
  let y : TropicalTorus ι := TropicalTorus.mk (-Pi.single i₀ (1 : ℝ))
  have hvals := raw_neg_single_dist hcard i₀; have hy1 : tropicalAsymDist y 0 = 1 := hvals.2
  refine ⟨0, y, fun h ↦ ?_, hy1, by rw [hvals.1, hy1, mul_one]⟩
  rw [← h, tropicalAsymDist_self] at hy1; norm_num at hy1

/-- Pseudo-triangle inequality for `tropicalAsymDist` (with $1 / 0 = 0$ when $|\iota| = 1$). -/
theorem tropicalAsymDist_pseudo_triangle [Fintype ι] (x y z : TropicalTorus ι) :
    (1 / ((Fintype.card ι : ℝ) - 1)) * tropicalAsymDist x y ≤
      (1 / ((Fintype.card ι : ℝ) - 1)) * tropicalAsymDist x z + tropicalAsymDist y z := by
  by_cases hcard : 2 ≤ Fintype.card ι
  · have hpos : (0 : ℝ) < (Fintype.card ι : ℝ) - 1 := by
      have h2' : (2 : ℝ) ≤ Fintype.card ι := by exact_mod_cast hcard
      linarith
    have hinv : 0 ≤ 1 / ((Fintype.card ι : ℝ) - 1) := div_nonneg zero_le_one hpos.le
    calc (1 / ((Fintype.card ι : ℝ) - 1)) * tropicalAsymDist x y
        ≤ (1 / ((Fintype.card ι : ℝ) - 1)) * (tropicalAsymDist x z + tropicalAsymDist z y) :=
          mul_le_mul_of_nonneg_left (tropicalAsymDist_triangle x z y) hinv
      _ ≤ (1 / ((Fintype.card ι : ℝ) - 1)) * tropicalAsymDist x z +
            (1 / ((Fintype.card ι : ℝ) - 1)) *
              (((Fintype.card ι : ℝ) - 1) * tropicalAsymDist y z) := by
          rw [mul_add]; exact add_le_add_right
            (mul_le_mul_of_nonneg_left (tropicalAsymDist_skewness hcard z y) hinv) _
      _ = (1 / ((Fintype.card ι : ℝ) - 1)) * tropicalAsymDist x z + tropicalAsymDist y z := by
          rw [← mul_assoc, one_div_mul_cancel hpos.ne', one_mul]
  · have : Subsingleton ι := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    have : Subsingleton (TropicalTorus ι) := TropicalTorus.subsingleton_of_subsingleton_index
    rw [Subsingleton.elim y x, Subsingleton.elim z x, tropicalAsymDist_self, mul_zero, zero_add]

end SimplexGaugeAndSkewness

/-! ### Tropical Convexity, Tropical Convex Hull, Submodularity, and Projection -/

section TropicalConvexity

variable {ι : Type*}

namespace TropicalTorus

/-- Max-tropical convexity on `TropicalTorus ι`. -/
def IsMaxTropConvex (S : Set (TropicalTorus ι)) : Prop :=
  ∀ ⦃x y : ι → ℝ⦄, TropicalTorus.mk x ∈ S → TropicalTorus.mk y ∈ S →
    ∀ a b : ℝ, TropicalTorus.mk (fun i ↦ max (x i + a) (y i + b)) ∈ S

theorem isMaxTropConvex_def (S : Set (TropicalTorus ι)) : IsMaxTropConvex S =
    (∀ ⦃x y : ι → ℝ⦄, TropicalTorus.mk x ∈ S → TropicalTorus.mk y ∈ S →
      ∀ a b : ℝ, TropicalTorus.mk (fun i ↦ max (x i + a) (y i + b)) ∈ S) := rfl

@[simp, grind =] theorem isMaxTropConvex_iff {S : Set (TropicalTorus ι)} : IsMaxTropConvex S ↔
    ∀ ⦃x y : ι → ℝ⦄, TropicalTorus.mk x ∈ S → TropicalTorus.mk y ∈ S →
      ∀ a b : ℝ, TropicalTorus.mk (fun i ↦ max (x i + a) (y i + b)) ∈ S := Iff.rfl

/-- Min-tropical convexity on `TropicalTorus ι`. -/
def IsMinTropConvex (S : Set (TropicalTorus ι)) : Prop :=
  ∀ ⦃x y : ι → ℝ⦄, TropicalTorus.mk x ∈ S → TropicalTorus.mk y ∈ S →
    ∀ a b : ℝ, TropicalTorus.mk (fun i ↦ min (x i + a) (y i + b)) ∈ S

theorem isMinTropConvex_def (S : Set (TropicalTorus ι)) : IsMinTropConvex S =
    (∀ ⦃x y : ι → ℝ⦄, TropicalTorus.mk x ∈ S → TropicalTorus.mk y ∈ S →
      ∀ a b : ℝ, TropicalTorus.mk (fun i ↦ min (x i + a) (y i + b)) ∈ S) := rfl

@[simp, grind =] theorem isMinTropConvex_iff {S : Set (TropicalTorus ι)} : IsMinTropConvex S ↔
    ∀ ⦃x y : ι → ℝ⦄, TropicalTorus.mk x ∈ S → TropicalTorus.mk y ∈ S →
      ∀ a b : ℝ, TropicalTorus.mk (fun i ↦ min (x i + a) (y i + b)) ∈ S := Iff.rfl

/-- Negation duality between max-tropical convexity and min-tropical convexity. -/
theorem isMinTropConvex_neg_iff {S : Set (TropicalTorus ι)} :
    IsMinTropConvex ((- ·) '' S) ↔ IsMaxTropConvex S := by
  constructor
  · intro hmin x y hx hy a b
    obtain ⟨z, hz, hz_eq⟩ := hmin ⟨TropicalTorus.mk x, hx, (map_neg TropicalTorus.mk x).symm⟩
      ⟨TropicalTorus.mk y, hy, (map_neg TropicalTorus.mk y).symm⟩ (-a) (-b)
    dsimp only at hz_eq; rwa [show (fun i : ι ↦ max (x i + a) (y i + b)) =
        -(fun i : ι ↦ min ((-x) i + (-a)) ((-y) i + (-b))) from funext fun i ↦ by
      simp only [Pi.neg_apply]; rw [← neg_add, ← neg_add, min_neg_neg, neg_neg],
      map_neg, ← hz_eq, neg_neg]
  · intro hmax x y hx hy a b
    obtain ⟨px, hpx, hpx_eq⟩ := hx; obtain ⟨py, hpy, hpy_eq⟩ := hy; dsimp only at hpx_eq hpy_eq
    refine ⟨TropicalTorus.mk (fun i ↦ max ((-x) i + (-a)) ((-y) i + (-b))), hmax
      (by rwa [map_neg, ← hpx_eq, neg_neg]) (by rwa [map_neg, ← hpy_eq, neg_neg]) (-a) (-b), ?_⟩
    dsimp only; rw [← map_neg]; congr 1; ext i; simp only [Pi.neg_apply]
    rw [← neg_add, ← neg_add, max_neg_neg, neg_neg]

end TropicalTorus

open TropicalTorus

/-- The max-tropical convex hull of $S \subseteq \mathbb{R}^\iota / \mathbb{R}\mathbf{1}$. -/
def tropConvexHull (S : Set (TropicalTorus ι)) : Set (TropicalTorus ι) :=
  {q | ∃ (T : Finset (TropicalTorus ι)) (hT : T.Nonempty) (rep : T → ι → ℝ) (c : T → ℝ),
    (∀ t : T, t.val ∈ S ∧ TropicalTorus.mk (rep t) = t.val) ∧ q = TropicalTorus.mk (fun i ↦
      Finset.univ.sup' (Finset.univ_nonempty_iff.mpr hT.to_subtype) (fun t : T ↦ rep t i + c t))}

theorem tropConvexHull_def (S : Set (TropicalTorus ι)) : tropConvexHull S =
    {q | ∃ (T : Finset (TropicalTorus ι)) (hT : T.Nonempty) (rep : T → ι → ℝ) (c : T → ℝ),
      (∀ t : T, t.val ∈ S ∧ TropicalTorus.mk (rep t) = t.val) ∧ q = TropicalTorus.mk (fun i ↦
        Finset.univ.sup' (Finset.univ_nonempty_iff.mpr hT.to_subtype)
          (fun t : T ↦ rep t i + c t))} := rfl

@[simp, grind =] theorem mem_tropConvexHull_iff {S : Set (TropicalTorus ι)} {q : TropicalTorus ι} :
    q ∈ tropConvexHull S ↔ ∃ (T : Finset (TropicalTorus ι)) (hT : T.Nonempty) (rep : T → ι → ℝ)
      (c : T → ℝ), (∀ t : T, t.val ∈ S ∧ TropicalTorus.mk (rep t) = t.val) ∧ q = TropicalTorus.mk
        (fun i ↦ Finset.univ.sup' (Finset.univ_nonempty_iff.mpr hT.to_subtype)
          (fun t : T ↦ rep t i + c t)) := Iff.rfl

/-- Every set is contained in its max-tropical convex hull. -/
theorem subset_tropConvexHull (S : Set (TropicalTorus ι)) : S ⊆ tropConvexHull S := by
  intro s hs; obtain ⟨x, rfl⟩ := TropicalTorus.exists_mk s
  refine ⟨{TropicalTorus.mk x}, Finset.singleton_nonempty _, fun _ ↦ x, fun _ ↦ 0, fun t ↦ ?_, ?_⟩
  · rw [Finset.mem_singleton.mp t.property]; exact ⟨hs, rfl⟩
  · rw [show (fun i : ι ↦ Finset.univ.sup' (Finset.univ_nonempty_iff.mpr
        (Finset.singleton_nonempty (TropicalTorus.mk x)).to_subtype)
        (fun _ : ({TropicalTorus.mk x} : Finset (TropicalTorus ι)) ↦ x i + 0)) = x from by
      ext i; exact (Finset.sup'_const _ _).trans (add_zero (x i))]

/-- Monotonicity of `tropConvexHull`. -/
theorem tropConvexHull_mono {S₁ S₂ : Set (TropicalTorus ι)} (h : S₁ ⊆ S₂) :
    tropConvexHull S₁ ⊆ tropConvexHull S₂ := by
  rintro q ⟨T, hT, rep, c, hrep, rfl⟩
  exact ⟨T, hT, rep, c, fun t ↦ ⟨h (hrep t).1, (hrep t).2⟩, rfl⟩

private lemma exists_exact_rep_tropConvexHull {S : Set (TropicalTorus ι)} {x : ι → ℝ}
    (hx : TropicalTorus.mk x ∈ tropConvexHull S) (k : ℝ) :
    ∃ (T : Finset (TropicalTorus ι)) (hT : T.Nonempty) (c : T → ℝ), (∀ t : T, t.val ∈ S) ∧
      ∀ i : ι, x i + k = Finset.univ.sup' (Finset.univ_nonempty_iff.mpr hT.to_subtype)
        (fun t : T ↦ Classical.choose (TropicalTorus.exists_mk t.val) i + c t) := by
  obtain ⟨T, hT, rep, c, hrep, hxeq⟩ := mem_tropConvexHull_iff.mp hx
  have hδ : ∀ t : T, ∃ δ : ℝ, ∀ i : ι,
      rep t i - Classical.choose (TropicalTorus.exists_mk t.val) i = δ := fun t ↦
    TropicalTorus.mk_eq_mk_iff.mp
      ((hrep t).2.trans (Classical.choose_spec (TropicalTorus.exists_mk t.val)).symm)
  let c' : T → ℝ := fun t ↦ c t + Classical.choose (hδ t)
  have hmk : TropicalTorus.mk x = TropicalTorus.mk (fun i ↦ Finset.univ.sup'
      (Finset.univ_nonempty_iff.mpr hT.to_subtype)
      (fun t : T ↦ Classical.choose (TropicalTorus.exists_mk t.val) i + c' t)) := by
    rw [hxeq]; congr 1; ext i; refine congr_arg (Finset.univ.sup' _) (funext fun t ↦ ?_)
    dsimp only [c']; linarith [Classical.choose_spec (hδ t) i]
  obtain ⟨d, hd⟩ := TropicalTorus.mk_eq_mk_iff.mp hmk
  refine ⟨T, hT, fun t ↦ c' t + (d + k), fun t ↦ (hrep t).1, fun i ↦ ?_⟩
  rw [show (fun t : T ↦ Classical.choose (TropicalTorus.exists_mk t.val) i + (c' t + (d + k))) =
      fun t : T ↦ (Classical.choose (TropicalTorus.exists_mk t.val) i + c' t) + (d + k) from
        funext fun t ↦ by ring, finset_sup'_add_const]
  linarith [hd i]

/-- `tropConvexHull S` is max-tropically convex. -/
theorem isMaxTropConvex_tropConvexHull (S : Set (TropicalTorus ι)) :
    IsMaxTropConvex (tropConvexHull S) := by
  classical
  intro x y hx hy a b
  obtain ⟨T₁, hT₁, c₁, hS₁, hx_eq⟩ := exists_exact_rep_tropConvexHull hx a
  obtain ⟨T₂, hT₂, c₂, hS₂, hy_eq⟩ := exists_exact_rep_tropConvexHull hy b
  let T : Finset (TropicalTorus ι) := T₁ ∪ T₂
  let rep₀ : TropicalTorus ι → ι → ℝ := fun q ↦ Classical.choose (TropicalTorus.exists_mk q)
  let c : T → ℝ := fun t ↦ if ht₁ : t.val ∈ T₁ then
      if ht₂ : t.val ∈ T₂ then max (c₁ ⟨t.val, ht₁⟩) (c₂ ⟨t.val, ht₂⟩) else c₁ ⟨t.val, ht₁⟩
    else c₂ ⟨t.val, (Finset.mem_union.mp t.property).resolve_left ht₁⟩
  refine ⟨T, hT₁.mono Finset.subset_union_left, fun t ↦ rep₀ t.val, c, fun t ↦
    ⟨(Finset.mem_union.mp t.property).elim (fun h ↦ hS₁ ⟨t.val, h⟩) (fun h ↦ hS₂ ⟨t.val, h⟩),
      Classical.choose_spec (TropicalTorus.exists_mk t.val)⟩, ?_⟩
  congr 1; ext i; rw [hx_eq i, hy_eq i]
  refine le_antisymm (max_le (Finset.sup'_le _ _ fun t _ ↦ ?_) (Finset.sup'_le _ _ fun t _ ↦ ?_))
    (Finset.sup'_le _ _ fun t _ ↦ ?_)
  · have hle := Finset.le_sup' (f := fun u : T ↦ rep₀ u.val i + c u)
      (Finset.mem_univ ⟨t.val, Finset.mem_union_left T₂ t.property⟩)
    dsimp only [c] at hle; split_ifs at hle with ht₁ ht₂
    · exact le_trans (add_le_add le_rfl (le_max_left _ _)) hle
    · exact hle
    · exact absurd t.property ht₁
  · have hle := Finset.le_sup' (f := fun u : T ↦ rep₀ u.val i + c u)
      (Finset.mem_univ ⟨t.val, Finset.mem_union_right T₁ t.property⟩)
    dsimp only [c] at hle; split_ifs at hle with ht₁ ht₂
    · exact le_trans (add_le_add le_rfl (le_max_right _ _)) hle
    · exact absurd t.property ht₂
    · exact hle
  · dsimp only [c]; split_ifs with ht₁ ht₂
    · rw [add_max]; exact max_le
        (le_max_of_le_left (Finset.le_sup' (f := fun u : T₁ ↦ rep₀ u.val i + c₁ u)
          (Finset.mem_univ ⟨t.val, ht₁⟩)))
        (le_max_of_le_right (Finset.le_sup' (f := fun u : T₂ ↦ rep₀ u.val i + c₂ u)
          (Finset.mem_univ ⟨t.val, ht₂⟩)))
    · exact le_max_of_le_left (Finset.le_sup' (f := fun u : T₁ ↦ rep₀ u.val i + c₁ u)
        (Finset.mem_univ ⟨t.val, ht₁⟩))
    · exact le_max_of_le_right (Finset.le_sup' (f := fun u : T₂ ↦ rep₀ u.val i + c₂ u)
        (Finset.mem_univ ⟨t.val, (Finset.mem_union.mp t.property).resolve_left ht₁⟩))

private lemma sup'_mem_of_isMaxTropConvex {K : Set (TropicalTorus ι)} (hK : IsMaxTropConvex K) :
    ∀ (U : Finset (ι → ℝ)) (hU : U.Nonempty), (∀ f ∈ U, TropicalTorus.mk f ∈ K) →
      TropicalTorus.mk (fun i ↦ U.sup' hU fun f ↦ f i) ∈ K := by
  classical
  intro U hU; induction hU using Finset.Nonempty.cons_induction with
  | singleton f =>
    intro hKf; simp only [Finset.sup'_singleton]; exact hKf f (Finset.mem_singleton_self f)
  | cons f U' hf hU' ih =>
    intro hKf
    have hcomb := hK (hKf f (Finset.mem_cons_self f U'))
      (ih fun g hg ↦ hKf g (Finset.mem_cons_of_mem hg)) 0 0
    rw [show (fun i : ι ↦ (U'.cons f hf).sup' (Finset.cons_nonempty hf) fun g ↦ g i) =
      fun i ↦ max (f i + 0) ((U'.sup' hU' fun g ↦ g i) + 0) from funext fun i ↦ by
        rw [add_zero, add_zero]
        refine le_antisymm (Finset.sup'_le _ _ fun g hg ↦ ?_) (max_le
          (Finset.le_sup' (fun h ↦ h i) (Finset.mem_cons_self f U'))
          (Finset.sup'_le _ _ fun g hg ↦
            Finset.le_sup' (fun h ↦ h i) (Finset.mem_cons_of_mem hg)))
        rcases Finset.mem_cons.mp hg with rfl | hg'
        · exact le_max_left _ _
        · exact le_max_of_le_right (Finset.le_sup' (fun h ↦ h i) hg')]
    exact hcomb

/-- Any max-tropically convex set containing $S$ contains `tropConvexHull S`. -/
theorem tropConvexHull_subset_of_isMaxTropConvex {S K : Set (TropicalTorus ι)}
    (hSK : S ⊆ K) (hK : IsMaxTropConvex K) : tropConvexHull S ⊆ K := by
  classical
  rintro q ⟨T, hT, rep, c, hrep, rfl⟩
  let U : Finset (ι → ℝ) := Finset.univ.image (fun t : T ↦ fun i ↦ rep t i + c t)
  have hU : U.Nonempty := (Finset.univ_nonempty_iff.mpr hT.to_subtype).image _
  have hmem := sup'_mem_of_isMaxTropConvex hK U hU fun f hf ↦ by
    obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hf
    rw [TropicalTorus.mk_add_const]; exact hSK ((hrep t).2.symm ▸ (hrep t).1)
  have heq : (fun i ↦ U.sup' hU fun f ↦ f i) =
      fun i ↦ Finset.univ.sup' (Finset.univ_nonempty_iff.mpr hT.to_subtype)
        fun t : T ↦ rep t i + c t := by
    ext i; rw [Finset.sup'_image]; rfl
  rwa [← heq]

/-- A set is max-tropically convex iff it equals its own max-tropical convex hull. -/
theorem tropConvexHull_eq_self_of_isMaxTropConvex {S : Set (TropicalTorus ι)}
    (hS : IsMaxTropConvex S) : tropConvexHull S = S :=
  Set.Subset.antisymm (tropConvexHull_subset_of_isMaxTropConvex Set.Subset.rfl hS)
    (subset_tropConvexHull S)

section Submodularity

variable [Finite ι]

/-- Submodularity of `rawTropicalAsymDist`. -/
theorem rawTropicalAsymDist_sup_add_inf_le (s x y : ι → ℝ) :
    rawTropicalAsymDist s (x ⊔ y) + rawTropicalAsymDist s (x ⊓ y) ≤
      rawTropicalAsymDist s x + rawTropicalAsymDist s y := by
  have := Fintype.ofFinite ι; by_cases hne : Nonempty ι
  · simp only [rawTropicalAsymDist_of_nonempty]
    have hsum : ∑ i : ι, ((x ⊔ y) i - s i) + ∑ i : ι, ((x ⊓ y) i - s i) =
        ∑ i : ι, (x i - s i) + ∑ i : ι, (y i - s i) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by
        simp only [Pi.sup_apply, Pi.inf_apply]; linarith [max_add_min (x i) (y i)]
    let Ax := Finset.univ.sup' Finset.univ_nonempty (fun i : ι ↦ s i - x i)
    let Ay := Finset.univ.sup' Finset.univ_nonempty (fun i : ι ↦ s i - y i)
    have hsup1 : Finset.univ.sup' Finset.univ_nonempty (fun i : ι ↦ s i - (x ⊔ y) i) ≤
        min Ax Ay := Finset.sup'_le _ _ fun i _ ↦ by
      simp only [Pi.sup_apply]; exact le_min
        ((sub_le_sub_left (le_max_left _ _) _).trans
          (Finset.le_sup' (fun j ↦ s j - x j) (Finset.mem_univ i)))
        ((sub_le_sub_left (le_max_right _ _) _).trans
          (Finset.le_sup' (fun j ↦ s j - y j) (Finset.mem_univ i)))
    have hsup2 : Finset.univ.sup' Finset.univ_nonempty (fun i : ι ↦ s i - (x ⊓ y) i) ≤
        max Ax Ay := Finset.sup'_le _ _ fun i _ ↦ by
      simp only [Pi.inf_apply]; rcases le_total (x i) (y i) with h | h
      · rw [min_eq_left h]
        exact le_max_of_le_left (Finset.le_sup' (fun j ↦ s j - x j) (Finset.mem_univ i))
      · rw [min_eq_right h]
        exact le_max_of_le_right (Finset.le_sup' (fun j ↦ s j - y j) (Finset.mem_univ i))
    have hsup_sum : Finset.univ.sup' Finset.univ_nonempty (fun i : ι ↦ s i - (x ⊔ y) i) +
        Finset.univ.sup' Finset.univ_nonempty (fun i : ι ↦ s i - (x ⊓ y) i) ≤ Ax + Ay := by
      linarith [hsup1, hsup2, min_add_max Ax Ay]
    have hcard : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _; nlinarith
  · have : IsEmpty ι := not_nonempty_iff.mp hne; simp

namespace TropicalTorus

/-- Tropical projection of `x` onto the max-tropical convex hull of a nonempty finite set `S`. -/
noncomputable def tropProj (S : Finset (TropicalTorus ι)) (hS : S.Nonempty)
    (x : TropicalTorus ι) : TropicalTorus ι := by
  classical
  exact if hι : Nonempty ι then have : Fintype ι := Fintype.ofFinite ι
    TropicalTorus.mk fun i ↦ Finset.univ.sup' (Finset.univ_nonempty_iff.mpr hS.to_subtype)
      fun t : S ↦ Classical.choose (TropicalTorus.exists_mk t.val) i +
        Finset.univ.inf' (Finset.univ_nonempty_iff.mpr hι) fun j ↦
          Classical.choose (TropicalTorus.exists_mk x) j -
            Classical.choose (TropicalTorus.exists_mk t.val) j
  else 0

end TropicalTorus

end Submodularity

section ProjectionAPI

private lemma finset_inf'_fintype_congr {ι : Type*} (inst₁ inst₂ : Fintype ι)
    (h₁ : (@Finset.univ ι inst₁).Nonempty) (h₂ : (@Finset.univ ι inst₂).Nonempty) (f : ι → ℝ) :
    (@Finset.univ ι inst₁).inf' h₁ f = (@Finset.univ ι inst₂).inf' h₂ f := by
  obtain rfl : inst₁ = inst₂ := Subsingleton.elim inst₁ inst₂; rfl

/-- Representative-independent formula for `tropProj` on a nonempty index type. -/
theorem tropProj_eq_mk_of_reps {ι : Type*} [Fintype ι] [Nonempty ι]
    (S : Finset (TropicalTorus ι)) (hS : S.Nonempty) (x : TropicalTorus ι) (xRep : ι → ℝ)
    (hx : TropicalTorus.mk xRep = x) (rep : S → ι → ℝ)
    (hrep : ∀ t : S, TropicalTorus.mk (rep t) = t.val) :
    tropProj S hS x = TropicalTorus.mk (fun i ↦ Finset.univ.sup'
      (Finset.univ_nonempty_iff.mpr hS.to_subtype) fun t : S ↦
        rep t i + Finset.univ.inf' Finset.univ_nonempty (fun j ↦ xRep j - rep t j)) := by
  classical
  unfold tropProj; split_ifs
  let x₀ := Classical.choose (TropicalTorus.exists_mk x)
  obtain ⟨cx, hcx⟩ := TropicalTorus.mk_eq_mk_iff.mp
    ((Classical.choose_spec (TropicalTorus.exists_mk x)).trans hx.symm)
  have hct : ∀ t : S, ∃ c : ℝ, ∀ j : ι,
      Classical.choose (TropicalTorus.exists_mk t.val) j - rep t j = c := fun t ↦
    TropicalTorus.mk_eq_mk_iff.mp
      ((Classical.choose_spec (TropicalTorus.exists_mk t.val)).trans (hrep t).symm)
  refine TropicalTorus.mk_eq_mk_iff.mpr ⟨cx, fun i ↦ ?_⟩
  have hterm : ∀ t : S, Classical.choose (TropicalTorus.exists_mk t.val) i +
        (@Finset.univ ι (Fintype.ofFinite ι)).inf'
          ((@Finset.univ_nonempty_iff ι (Fintype.ofFinite ι)).mpr ‹Nonempty ι›)
          (fun j ↦ x₀ j - Classical.choose (TropicalTorus.exists_mk t.val) j) =
      (rep t i + Finset.univ.inf' Finset.univ_nonempty (fun j ↦ xRep j - rep t j)) + cx := by
    intro t; obtain ⟨ct, hct_spec⟩ := hct t
    rw [finset_inf'_fintype_congr (Fintype.ofFinite ι) ‹Fintype ι› _ Finset.univ_nonempty,
      show (fun j : ι ↦ x₀ j - Classical.choose (TropicalTorus.exists_mk t.val) j) =
        fun j ↦ (xRep j - rep t j) + (cx - ct) from
          funext fun j ↦ by linarith [hcx j, hct_spec j], finset_inf'_add_const]
    linarith [hct_spec i]
  have hsup := finset_sup'_add_const Finset.univ (Finset.univ_nonempty_iff.mpr hS.to_subtype)
    (fun t : S ↦ rep t i + Finset.univ.inf' Finset.univ_nonempty (fun j ↦ xRep j - rep t j)) cx
  rw [show Finset.univ.sup' (Finset.univ_nonempty_iff.mpr hS.to_subtype) (fun t : S ↦
      Classical.choose (TropicalTorus.exists_mk t.val) i +
        (@Finset.univ ι (Fintype.ofFinite ι)).inf'
          ((@Finset.univ_nonempty_iff ι (Fintype.ofFinite ι)).mpr ‹Nonempty ι›) fun j ↦
          x₀ j - Classical.choose (TropicalTorus.exists_mk t.val) j) =
      Finset.univ.sup' (Finset.univ_nonempty_iff.mpr hS.to_subtype) (fun t : S ↦
        (rep t i + Finset.univ.inf' Finset.univ_nonempty (fun j ↦ xRep j - rep t j)) + cx) from
    congrArg (Finset.univ.sup' _) (funext hterm), hsup, add_sub_cancel_left]

private lemma raw_tropProj_le_rep {ι : Type*} [Fintype ι] [Nonempty ι]
    {S : Finset (TropicalTorus ι)} (hS : S.Nonempty) (xRep : ι → ℝ) (rep : S → ι → ℝ) (i : ι) :
    Finset.univ.sup' (Finset.univ_nonempty_iff.mpr hS.to_subtype) (fun t : S ↦
      rep t i + Finset.univ.inf' Finset.univ_nonempty (fun j ↦ xRep j - rep t j)) ≤ xRep i :=
  Finset.sup'_le _ _ fun t _ ↦ by
    linarith [Finset.inf'_le (fun j ↦ xRep j - rep t j) (Finset.mem_univ i)]

private lemma sup'_sub_tropProj_le {ι : Type*} [Fintype ι] [Nonempty ι]
    {S : Finset (TropicalTorus ι)} (hS : S.Nonempty) (xRep : ι → ℝ) (rep : S → ι → ℝ) (t₀ : S) :
    Finset.univ.sup' Finset.univ_nonempty (fun i : ι ↦ rep t₀ i -
        Finset.univ.sup' (Finset.univ_nonempty_iff.mpr hS.to_subtype) (fun t : S ↦
          rep t i + Finset.univ.inf' Finset.univ_nonempty (fun j ↦ xRep j - rep t j))) ≤
      Finset.univ.sup' Finset.univ_nonempty (fun i : ι ↦ rep t₀ i - xRep i) := by
  rw [show Finset.univ.sup' Finset.univ_nonempty (fun i : ι ↦ rep t₀ i - xRep i) =
      -Finset.univ.inf' Finset.univ_nonempty (fun j ↦ xRep j - rep t₀ j) from by
    rw [show (fun i : ι ↦ rep t₀ i - xRep i) = fun i ↦ -(xRep i - rep t₀ i) from
      funext fun i ↦ by ring, finset_sup'_neg]]
  refine Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ ?_
  linarith [Finset.le_sup' (f := fun t : S ↦ rep t i + Finset.univ.inf' Finset.univ_nonempty
    (fun j ↦ xRep j - rep t j)) (Finset.mem_univ t₀)]

private lemma tropProj_rep_parts {ι : Type*} [Fintype ι] [Nonempty ι]
    {S : Finset (TropicalTorus ι)} (hS : S.Nonempty) {s : TropicalTorus ι} (hs : s ∈ S)
    (x : TropicalTorus ι) :
    ∃ (xRep sRep pRep : ι → ℝ), TropicalTorus.mk xRep = x ∧ TropicalTorus.mk sRep = s ∧
      tropProj S hS x = TropicalTorus.mk pRep ∧ (∀ i : ι, pRep i ≤ xRep i) ∧
      Finset.univ.sup' Finset.univ_nonempty (fun i ↦ sRep i - pRep i) ≤
        Finset.univ.sup' Finset.univ_nonempty (fun i ↦ sRep i - xRep i) := by
  obtain ⟨xRep, hx⟩ := TropicalTorus.exists_mk x
  let rep : S → ι → ℝ := fun t ↦ Classical.choose (TropicalTorus.exists_mk t.val)
  have hrep : ∀ t : S, TropicalTorus.mk (rep t) = t.val := fun t ↦
    Classical.choose_spec (TropicalTorus.exists_mk t.val)
  exact ⟨xRep, rep ⟨s, hs⟩, fun i ↦ Finset.univ.sup' (Finset.univ_nonempty_iff.mpr hS.to_subtype)
      (fun t : S ↦ rep t i + Finset.univ.inf' Finset.univ_nonempty (fun j ↦ xRep j - rep t j)),
    hx, hrep ⟨s, hs⟩, tropProj_eq_mk_of_reps S hS x xRep hx rep hrep,
    fun i ↦ raw_tropProj_le_rep hS xRep rep i, sup'_sub_tropProj_le hS xRep rep ⟨s, hs⟩⟩

end ProjectionAPI

section ProjectionTheorems

variable [Finite ι]

/-- The tropical projection `tropProj S hS x` always belongs to `tropConvexHull (S : Set _)`. -/
theorem tropProj_mem_tropConvexHull (S : Finset (TropicalTorus ι)) (hS : S.Nonempty)
    (x : TropicalTorus ι) : tropProj S hS x ∈ tropConvexHull (S : Set (TropicalTorus ι)) := by
  classical
  have := Fintype.ofFinite ι; by_cases hne : Nonempty ι
  · obtain ⟨xRep, hx⟩ := TropicalTorus.exists_mk x
    let rep : S → ι → ℝ := fun t ↦ Classical.choose (TropicalTorus.exists_mk t.val)
    have hrep : ∀ t : S, TropicalTorus.mk (rep t) = t.val := fun t ↦
      Classical.choose_spec (TropicalTorus.exists_mk t.val)
    rw [tropProj_eq_mk_of_reps S hS x xRep hx rep hrep]
    exact ⟨S, hS, rep, fun t ↦ Finset.univ.inf' Finset.univ_nonempty (fun j ↦ xRep j - rep t j),
      fun t ↦ ⟨t.property, hrep t⟩, rfl⟩
  · have : IsEmpty ι := not_nonempty_iff.mp hne
    have : Subsingleton (TropicalTorus ι) := TropicalTorus.subsingleton_of_subsingleton_index
    obtain ⟨s₀, hs₀⟩ := id hS; rw [Subsingleton.elim (tropProj S hS x) s₀]
    exact subset_tropConvexHull (S : Set (TropicalTorus ι)) hs₀

/-- Non-expansiveness of `tropProj`: $d_\Delta(s, \pi_S(x)) \le d_\Delta(s, x)$ for $s \in S$. -/
theorem tropicalAsymDist_tropProj_le {S : Finset (TropicalTorus ι)} (hS : S.Nonempty)
    {s : TropicalTorus ι} (hs : s ∈ S) (x : TropicalTorus ι) :
    tropicalAsymDist s (tropProj S hS x) ≤ tropicalAsymDist s x := by
  have := Fintype.ofFinite ι; by_cases hne : Nonempty ι
  · obtain ⟨xRep, sRep, pRep, hx, hs_eq, hproj, hle, hsup⟩ := tropProj_rep_parts hS hs x
    rw [hproj, ← hx, ← hs_eq, tropicalAsymDist_mk, tropicalAsymDist_mk,
      rawTropicalAsymDist_of_nonempty, rawTropicalAsymDist_of_nonempty]
    have hsum : ∑ i : ι, (pRep i - sRep i) ≤ ∑ i : ι, (xRep i - sRep i) :=
      Finset.sum_le_sum fun i _ ↦ sub_le_sub_right (hle i) _
    have hcard : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _; nlinarith
  · have : IsEmpty ι := not_nonempty_iff.mp hne
    have : Subsingleton (TropicalTorus ι) := TropicalTorus.subsingleton_of_subsingleton_index
    rw [Subsingleton.elim (tropProj S hS x) x]

/-- Strict decrease of `tropProj` outside $\mathrm{tconv}(S)$. -/
theorem tropicalAsymDist_tropProj_lt [Nonempty ι] {S : Finset (TropicalTorus ι)} (hS : S.Nonempty)
    {s x : TropicalTorus ι} (hs : s ∈ S) (hx_not : x ∉ tropConvexHull (S : Set (TropicalTorus ι))) :
    tropicalAsymDist s (tropProj S hS x) < tropicalAsymDist s x := by
  have := Fintype.ofFinite ι
  obtain ⟨xRep, sRep, pRep, hx, hs_eq, hproj, hle, hsup⟩ := tropProj_rep_parts hS hs x
  have hne : pRep ≠ xRep := fun heq ↦ by
    apply hx_not; rw [← hx, ← heq, ← hproj]; exact tropProj_mem_tropConvexHull S hS x
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : ι, pRep i₀ < xRep i₀ := by
    by_contra hall; push Not at hall; exact hne (funext fun i ↦ le_antisymm (hle i) (hall i))
  rw [hproj, ← hx, ← hs_eq, tropicalAsymDist_mk, tropicalAsymDist_mk,
    rawTropicalAsymDist_of_nonempty, rawTropicalAsymDist_of_nonempty]
  have hsum_lt : ∑ i : ι, (pRep i - sRep i) < ∑ i : ι, (xRep i - sRep i) :=
    Finset.sum_lt_sum (fun i _ ↦ sub_le_sub_right (hle i) _)
      ⟨i₀, Finset.mem_univ i₀, sub_lt_sub_right hi₀ _⟩
  have hcard : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _; nlinarith

/-- Fixed-point characterization of `tropProj`: $\pi_S(x) = x \iff x \in \mathrm{tconv}(S)$. -/
theorem tropProj_eq_self_iff_mem_tropConvexHull (S : Finset (TropicalTorus ι)) (hS : S.Nonempty)
    (x : TropicalTorus ι) :
    tropProj S hS x = x ↔ x ∈ tropConvexHull (S : Set (TropicalTorus ι)) := by
  classical
  have := Fintype.ofFinite ι; refine ⟨fun h ↦ h ▸ tropProj_mem_tropConvexHull S hS x, fun hx ↦ ?_⟩
  by_cases hne : Nonempty ι
  · obtain ⟨T, hT, rep, c, hrep, rfl⟩ := mem_tropConvexHull_iff.mp hx
    let xRep : ι → ℝ := fun i ↦
      Finset.univ.sup' (Finset.univ_nonempty_iff.mpr hT.to_subtype) (fun t : T ↦ rep t i + c t)
    let repS : S → ι → ℝ := fun s ↦
      if hs : s.val ∈ T then rep ⟨s.val, hs⟩ else Classical.choose (TropicalTorus.exists_mk s.val)
    have hrepS : ∀ s : S, TropicalTorus.mk (repS s) = s.val := fun s ↦ by
      dsimp only [repS]; split_ifs with hs
      · exact (hrep ⟨s.val, hs⟩).2
      · exact Classical.choose_spec (TropicalTorus.exists_mk s.val)
    rw [tropProj_eq_mk_of_reps S hS (TropicalTorus.mk xRep) xRep rfl repS hrepS]
    congr 1; ext i; refine le_antisymm (raw_tropProj_le_rep hS xRep repS i)
      (Finset.sup'_le _ _ fun t _ ↦ ?_)
    have htS : t.val ∈ S := (hrep t).1
    have hrepS_eq : repS ⟨t.val, htS⟩ = rep t := by
      dsimp only [repS]; split_ifs with h <;> first | rfl | exact absurd t.property h
    have hcle : c t ≤ Finset.univ.inf' Finset.univ_nonempty
        (fun j ↦ xRep j - repS ⟨t.val, htS⟩ j) := Finset.le_inf' Finset.univ_nonempty _ fun j _ ↦ by
      rw [hrepS_eq]; linarith [Finset.le_sup' (f := fun u : T ↦ rep u j + c u) (Finset.mem_univ t)]
    have hle_sup := Finset.le_sup' (f := fun u : S ↦
      repS u i + Finset.univ.inf' Finset.univ_nonempty (fun j ↦ xRep j - repS u j))
      (Finset.mem_univ ⟨t.val, htS⟩)
    rw [hrepS_eq] at hcle hle_sup; linarith
  · have : IsEmpty ι := not_nonempty_iff.mp hne
    have : Subsingleton (TropicalTorus ι) := TropicalTorus.subsingleton_of_subsingleton_index
    exact Subsingleton.elim _ _

end ProjectionTheorems

end TropicalConvexity

/-! ### Nontrivial Positive and Negative Witnesses on `Fin 3` -/

section FinThreeWitnesses

open TropicalTorus

private lemma fin3_mk_eq_coords {x y : Fin 3 → ℝ} (h : TropicalTorus.mk x = TropicalTorus.mk y) :
    x 0 - y 0 = x 1 - y 1 ∧ x 1 - y 1 = x 2 - y 2 := by
  obtain ⟨d, hd⟩ := TropicalTorus.mk_eq_mk_iff.mp h; exact ⟨by rw [hd 0, hd 1], by rw [hd 1, hd 2]⟩

/-- Concrete asymmetry and skewness witness on `Fin 3`. -/
theorem exists_tropicalAsymDist_finThree_witness : ∃ x y : TropicalTorus (Fin 3),
    tropicalAsymDist x y = 2 ∧ tropicalAsymDist y x = 1 ∧
      tropicalAsymDist x y ≠ tropicalAsymDist y x ∧ tropicalSymDist x y = 1 ∧
      Metric.IsAsymmetricWeakMetric (tropicalAsymDist (ι := Fin 3)) := by
  let y : TropicalTorus (Fin 3) := TropicalTorus.mk (-Pi.single (0 : Fin 3) (1 : ℝ))
  have hv := raw_neg_single_dist (by decide : 2 ≤ Fintype.card (Fin 3)) 0
  have hxy : tropicalAsymDist 0 y = 2 := by rw [hv.1]; norm_num
  have hsym : tropicalSymDist 0 y = 1 := le_antisymm
    ((tropicalSymDist_comm 0 y).trans_le ((tropicalSymDist_le_tropicalAsymDist y 0).trans_eq hv.2))
    (by have h2 := tropicalAsymDist_le_card_sub_one_mul_tropicalSymDist 0 y
        rw [hxy] at h2; norm_num at h2; linarith)
  exact ⟨0, y, hxy, hv.2, by linarith, hsym,
    Metric.isAsymmetricWeakMetric_tropicalAsymDist (by decide)⟩

/-- Concrete positive membership and negative separation witness for `tropConvexHull` and
`tropProj` on `Fin 3`. -/
theorem exists_tropConvexHull_finThree_separation_witness :
    ∃ (S : Finset (TropicalTorus (Fin 3))) (hS : S.Nonempty) (p x : TropicalTorus (Fin 3)),
      p ∈ tropConvexHull (S : Set (TropicalTorus (Fin 3))) ∧ p ∉ (S : Set (TropicalTorus (Fin 3))) ∧
      x ∉ tropConvexHull (S : Set (TropicalTorus (Fin 3))) ∧
      ∀ s ∈ S, tropicalAsymDist s (tropProj S hS x) < tropicalAsymDist s x := by
  classical
  let s₀ : TropicalTorus (Fin 3) := 0; let s₁ : TropicalTorus (Fin 3) := TropicalTorus.mk ![1, 0, 0]
  let S : Finset (TropicalTorus (Fin 3)) := {s₀, s₁}
  have hS : S.Nonempty := ⟨s₀, Finset.mem_insert_self s₀ {s₁}⟩
  let p : TropicalTorus (Fin 3) := TropicalTorus.mk ![1, 1 / 2, 1 / 2]
  let x : TropicalTorus (Fin 3) := TropicalTorus.mk ![0, 1, 0]
  have hp_mem : p ∈ tropConvexHull (S : Set (TropicalTorus (Fin 3))) := by
    have hs₀ : TropicalTorus.mk (0 : Fin 3 → ℝ) ∈ tropConvexHull (S : Set _) := by
      rw [map_zero]; exact subset_tropConvexHull _ (Finset.mem_coe.mpr (Finset.mem_insert_self _ _))
    have hs₁ : TropicalTorus.mk (![1, 0, 0] : Fin 3 → ℝ) ∈ tropConvexHull (S : Set _) :=
      subset_tropConvexHull _
        (Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
    have hcomb := (isMaxTropConvex_iff.mp
      (isMaxTropConvex_tropConvexHull (S : Set (TropicalTorus (Fin 3))))) hs₀ hs₁ (1 / 2) 0
    rwa [show (fun i : Fin 3 ↦ max ((0 : Fin 3 → ℝ) i + 1 / 2) ((![1, 0, 0] : Fin 3 → ℝ) i + 0)) =
      ![1, 1 / 2, 1 / 2] from by ext i; fin_cases i <;> norm_num] at hcomb
  have hp_not : p ∉ (S : Set (TropicalTorus (Fin 3))) := by
    simp only [S, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton]; rintro (h | h)
    · rw [show s₀ = TropicalTorus.mk (0 : Fin 3 → ℝ) from (map_zero TropicalTorus.mk).symm] at h
      have := (fin3_mk_eq_coords h).1; norm_num at this
    · have := (fin3_mk_eq_coords h).1; norm_num at this
  have hx_not : x ∉ tropConvexHull (S : Set (TropicalTorus (Fin 3))) := by
    rintro ⟨T, hT, rep, c, hrep, hxeq⟩
    have h12 : ∀ t : T, rep t 1 = rep t 2 := fun t ↦ by
      rcases (by simpa [S] using (hrep t).1 : t.val = s₀ ∨ t.val = s₁) with h0 | h1
      · have := (fin3_mk_eq_coords ((hrep t).2.trans (h0.trans (map_zero TropicalTorus.mk).symm))).2
        simp only [Pi.zero_apply, sub_zero] at this; exact this
      · have := (fin3_mk_eq_coords ((hrep t).2.trans h1)).2; norm_num at this; linarith
    have hsup12 : Finset.univ.sup' (Finset.univ_nonempty_iff.mpr hT.to_subtype)
        (fun t : T ↦ rep t 1 + c t) = Finset.univ.sup' (Finset.univ_nonempty_iff.mpr hT.to_subtype)
          (fun t : T ↦ rep t 2 + c t) := by congr 1; ext t; rw [h12 t]
    have h2 := (fin3_mk_eq_coords hxeq).2
    change (![0, 1, 0] : Fin 3 → ℝ) 1 - _ = (![0, 1, 0] : Fin 3 → ℝ) 2 - _ at h2
    rw [show (![0, 1, 0] : Fin 3 → ℝ) 1 = 1 from rfl,
      show (![0, 1, 0] : Fin 3 → ℝ) 2 = 0 from rfl] at h2; linarith
  exact ⟨S, hS, p, x, hp_mem, hp_not, hx_not, fun s hs ↦ tropicalAsymDist_tropProj_lt hS hs hx_not⟩

/-- Concrete separation witness on `Fin 3` between max-tropical and min-tropical convexity. -/
theorem exists_isMaxTropConvex_not_isMinTropConvex_finThree :
    let s₁ : TropicalTorus (Fin 3) := TropicalTorus.mk ![1, 0, 0]
    let s₂ : TropicalTorus (Fin 3) := TropicalTorus.mk ![0, 1, 0]
    let C : Set (TropicalTorus (Fin 3)) := tropConvexHull {s₁, s₂}
    IsMaxTropConvex C ∧ ¬ IsMinTropConvex C := by
  intro s₁ s₂ C; refine ⟨isMaxTropConvex_tropConvexHull _, fun hmin ↦ ?_⟩
  have hcomb := hmin (subset_tropConvexHull _ (Set.mem_insert s₁ {s₂}))
    (subset_tropConvexHull _ (Set.mem_insert_of_mem s₁ (Set.mem_singleton s₂))) 0 0
  rw [show (fun i : Fin 3 ↦ min ((![1, 0, 0] : Fin 3 → ℝ) i + 0)
      ((![0, 1, 0] : Fin 3 → ℝ) i + 0)) = (0 : Fin 3 → ℝ) from by
        ext i; fin_cases i <;> norm_num] at hcomb
  obtain ⟨T, hT, rep, c, hrep, h0eq⟩ := mem_tropConvexHull_iff.mp hcomb
  have hcoord : ∀ t : T, rep t 2 + 1 = max (rep t 0) (rep t 1) := fun t ↦ by
    rcases (hrep t).1 with ht1 | ht2
    · have hc := fin3_mk_eq_coords ((hrep t).2.trans ht1); norm_num at hc
      rw [show rep t 0 = rep t 2 + 1 by linarith, show rep t 1 = rep t 2 by linarith,
        max_eq_left (by linarith)]
    · have hc := fin3_mk_eq_coords ((hrep t).2.trans (Set.mem_singleton_iff.mp ht2)); norm_num at hc
      rw [show rep t 0 = rep t 2 by linarith, show rep t 1 = rep t 2 + 1 by linarith,
        max_eq_right (by linarith)]
  have hM := fin3_mk_eq_coords h0eq; have hneT := Finset.univ_nonempty_iff.mpr hT.to_subtype
  obtain ⟨t₀, ht₀, hM2_eq⟩ := Finset.exists_mem_eq_sup' hneT (fun t : T ↦ rep t 2 + c t)
  have h01 : (0 : Fin 3 → ℝ) 0 - Finset.univ.sup' hneT (fun t : T ↦ rep t 0 + c t) =
      (0 : Fin 3 → ℝ) 1 - Finset.univ.sup' hneT (fun t : T ↦ rep t 1 + c t) := hM.1
  have h12 : (0 : Fin 3 → ℝ) 1 - Finset.univ.sup' hneT (fun t : T ↦ rep t 1 + c t) =
      (0 : Fin 3 → ℝ) 2 - Finset.univ.sup' hneT (fun t : T ↦ rep t 2 + c t) := hM.2
  simp only [Pi.zero_apply, zero_sub, neg_inj] at h01 h12
  have h0le : rep t₀ 0 + c t₀ ≤ rep t₀ 2 + c t₀ :=
    (Finset.le_sup' (fun t : T ↦ rep t 0 + c t) ht₀).trans_eq (h01.trans (h12.trans hM2_eq))
  have h1le : rep t₀ 1 + c t₀ ≤ rep t₀ 2 + c t₀ :=
    (Finset.le_sup' (fun t : T ↦ rep t 1 + c t) ht₀).trans_eq (h12.trans hM2_eq)
  rcases le_max_iff.mp (le_of_eq (hcoord t₀)) with h | h <;> linarith

end FinThreeWitnesses

end Tropical

end
