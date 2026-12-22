module

public import PaperLib.Algebra.Tropical.TropicalTorus
public import PaperLib.Statistics.Clustering.GeneralizedVoronoi
public import Mathlib.Analysis.Convex.Basic

/-!
# Tropical Fermat–Weber Sets, Polytrope Vertices, and the Tropical Median

Develops the Fermat–Weber optimization problem on `Tropical.TropicalTorus ι` with respect to the
asymmetric tropical distance `Tropical.tropicalAsymDist`, proving that for every nonempty finite
dataset `S`, the Fermat–Weber set `Tropical.fermatWeberSet S` is nonempty, compact (in any
gauge-fixed chart `Tropical.TropicalTorus.liftZero k`), classically convex, both max- and
min-tropically convex (`Tropical.TropicalTorus.IsMaxTropConvex`,
`Tropical.TropicalTorus.IsMinTropConvex`), and contained in `Tropical.tropConvexHull S`.

For any nonempty compact max- and min-tropically convex polytrope `K`, we construct its canonical
minimal generating set `Tropical.tropicalVertices K`, prove the exact tropical generation identity
`Tropical.tropConvexHull (Tropical.tropicalVertices K : Set _) = K` and universal minimality, and
show that the componentwise mean `Tropical.tropicalMedian S` lies in `Tropical.fermatWeberSet S`
and `Tropical.tropConvexHull S` (a generalized centroid for `ProbabilityTheory.IsGenCentroid`).

## Main declarations

- `Tropical.TropicalTorus.liftZero`, `Tropical.TropicalTorus.mk_liftZero`,
  `Tropical.TropicalTorus.liftZero_mk`, `Tropical.TropicalTorus.liftZero_injective`.
- `Tropical.fermatWeberScore`, `Tropical.fermatWeberValue`, `Tropical.fermatWeberSet`,
  `Tropical.mem_fermatWeberSet_iff`, `Tropical.mem_fermatWeberSet_iff_forall_le`.
- `Tropical.fermatWeberSet_nonempty`, `Tropical.isCompact_liftZero_fermatWeberSet`,
  `Tropical.convex_liftZero_fermatWeberSet`, `Tropical.isMaxTropConvex_fermatWeberSet`,
  `Tropical.isMinTropConvex_fermatWeberSet`, `Tropical.fermatWeberSet_subset_tropConvexHull`.
- `Tropical.tropicalVertices`, `Tropical.tropicalVertices_nonempty`,
  `Tropical.tropicalVertices_subset`, `Tropical.tropConvexHull_tropicalVertices`,
  `Tropical.tropicalVertices_subset_of_tropConvexHull_eq`.
- `Tropical.tropicalMedian`, `Tropical.tropicalMedian_mem_fermatWeberSet`,
  `Tropical.tropicalMedian_mem_tropConvexHull`, `Tropical.isGenCentroid_tropicalMedian`.
- `Tropical.exists_fermatWeber_singleton_witness`,
  `Tropical.exists_fermatWeber_hexagon_witness`.

## References

* Fabian Lenzen, Lena Weis, *Tropical $k$-means clustering for phylogenetic trees*,
  arXiv:2602.24095 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped BigOperators

namespace Tropical

/-! ### Gauge-Fixed Coordinate Charts on `TropicalTorus` -/

namespace TropicalTorus

section LiftZero

variable {ι : Type*}

/-- Canonical gauge-fixed section of `TropicalTorus.mk` normalizing coordinate `k` to `0`. -/
noncomputable def liftZero (k : ι) : TropicalTorus ι →ₗ[ℝ] (ι → ℝ) where
  toFun := Quotient.lift (fun x i ↦ x i - x k) fun x y h ↦ by
    obtain ⟨c, hc⟩ := mk_eq_mk_iff.mp (Quotient.sound h)
    ext i; linarith [hc i, hc k]
  map_add' p q := by
    obtain ⟨x, rfl⟩ := exists_mk p; obtain ⟨y, rfl⟩ := exists_mk q
    change Quotient.lift _ _ (mk (x + y)) = _
    ext i; change (x i + y i) - (x k + y k) = (x i - x k) + (y i - y k); ring
  map_smul' r p := by
    obtain ⟨x, rfl⟩ := exists_mk p
    change Quotient.lift _ _ (mk (r • x)) = _
    ext i; change r * x i - r * x k = r * (x i - x k); ring

theorem liftZero_mk (k : ι) (x : ι → ℝ) : liftZero k (mk x) = fun i ↦ x i - x k := rfl

@[simp, grind =] theorem liftZero_mk_apply (k : ι) (x : ι → ℝ) (i : ι) :
    liftZero k (mk x) i = x i - x k := rfl

@[simp] theorem liftZero_apply_self (k : ι) (p : TropicalTorus ι) : liftZero k p k = 0 := by
  obtain ⟨x, rfl⟩ := exists_mk p; simp

@[simp] theorem mk_liftZero (k : ι) (p : TropicalTorus ι) : mk (liftZero k p) = p := by
  obtain ⟨x, rfl⟩ := exists_mk p
  exact mk_eq_mk_iff.mpr ⟨-x k, fun i ↦ by simp⟩

theorem liftZero_injective (k : ι) :
    Function.Injective (liftZero k : TropicalTorus ι → ι → ℝ) :=
  fun _ _ h ↦ by have h' := congrArg mk h; rwa [mk_liftZero, mk_liftZero] at h'

theorem liftZero_image_eq_iff (k : ι) {S : Set (TropicalTorus ι)} {v : ι → ℝ} :
    v ∈ liftZero k '' S ↔ v k = 0 ∧ mk v ∈ S := by
  constructor
  · rintro ⟨p, hp, rfl⟩; exact ⟨liftZero_apply_self k p, by rwa [mk_liftZero]⟩
  · rintro ⟨hvk, hvS⟩; refine ⟨mk v, hvS, ?_⟩; ext i; simp [hvk]

theorem isCompact_liftZero_image_iff {K : Set (TropicalTorus ι)} (k₁ k₂ : ι) :
    IsCompact (liftZero k₁ '' K) ↔ IsCompact (liftZero k₂ '' K) := by
  have heq : ∀ j₁ j₂ : ι, liftZero j₂ '' K =
      (fun v : ι → ℝ ↦ fun i ↦ v i - v j₂) '' (liftZero j₁ '' K) := by
    intro j₁ j₂; ext u; constructor
    · rintro ⟨p, hp, rfl⟩; refine ⟨liftZero j₁ p, ⟨p, hp, rfl⟩, ?_⟩
      obtain ⟨x, rfl⟩ := exists_mk p; ext i; simp [sub_eq_add_neg, add_assoc]
    · rintro ⟨v, ⟨p, hp, rfl⟩, rfl⟩; refine ⟨p, hp, ?_⟩
      obtain ⟨x, rfl⟩ := exists_mk p; ext i; simp [sub_eq_add_neg, add_assoc]
  have hcont : ∀ j : ι, Continuous (fun v : ι → ℝ ↦ fun i ↦ v i - v j) := fun j ↦
    continuous_pi fun i ↦ (continuous_apply i).sub (continuous_apply j)
  exact ⟨fun hc ↦ (heq k₁ k₂) ▸ hc.image (hcont k₂),
    fun hc ↦ (heq k₂ k₁) ▸ hc.image (hcont k₁)⟩

end LiftZero

end TropicalTorus

open TropicalTorus

/-! ### Fermat–Weber Objective, Minimum Value, and Set -/

section FermatWeberBasic

variable {ι : Type*} [Finite ι]

/-- Total asymmetric tropical distance from dataset `S` to candidate point `x`. -/
noncomputable def fermatWeberScore (S : Finset (TropicalTorus ι)) (x : TropicalTorus ι) : ℝ :=
  ∑ s ∈ S, tropicalAsymDist s x

theorem fermatWeberScore_def (S : Finset (TropicalTorus ι)) (x : TropicalTorus ι) :
    fermatWeberScore S x = ∑ s ∈ S, tropicalAsymDist s x := rfl

@[simp, grind =] theorem fermatWeberScore_apply (S : Finset (TropicalTorus ι))
    (x : TropicalTorus ι) : fermatWeberScore S x = ∑ s ∈ S, tropicalAsymDist s x := rfl

@[simp] theorem fermatWeberScore_empty (x : TropicalTorus ι) :
    fermatWeberScore (∅ : Finset (TropicalTorus ι)) x = 0 := by simp

theorem fermatWeberScore_nonneg (S : Finset (TropicalTorus ι)) (x : TropicalTorus ι) :
    0 ≤ fermatWeberScore S x :=
  Finset.sum_nonneg fun s _ ↦ tropicalAsymDist_nonneg s x

/-- Minimum Fermat–Weber objective value $\inf_x \sum_{s \in S} d_\Delta(s, x)$. -/
noncomputable def fermatWeberValue (S : Finset (TropicalTorus ι)) : ℝ :=
  sInf (Set.range (fermatWeberScore S))

theorem fermatWeberValue_def (S : Finset (TropicalTorus ι)) :
    fermatWeberValue S = sInf (Set.range (fermatWeberScore S)) := rfl

theorem fermatWeberValue_le_score (S : Finset (TropicalTorus ι)) (x : TropicalTorus ι) :
    fermatWeberValue S ≤ fermatWeberScore S x :=
  csInf_le ⟨0, fun _ ⟨_, hy⟩ ↦ hy ▸ fermatWeberScore_nonneg S _⟩ ⟨x, rfl⟩

theorem fermatWeberValue_nonneg (S : Finset (TropicalTorus ι)) : 0 ≤ fermatWeberValue S :=
  le_csInf ⟨fermatWeberScore S 0, 0, rfl⟩ fun _ ⟨_, hy⟩ ↦ hy ▸ fermatWeberScore_nonneg S _

@[simp] theorem fermatWeberValue_empty :
    fermatWeberValue (∅ : Finset (TropicalTorus ι)) = 0 := by
  rw [fermatWeberValue_def,
    show Set.range (fermatWeberScore (∅ : Finset (TropicalTorus ι))) = {0} by
      ext y; simp [eq_comm], csInf_singleton]

/-- The Fermat–Weber set $\mathrm{FW}(S) := \arg\min_{x} \sum_{s \in S} d_\Delta(s, x)$. -/
def fermatWeberSet (S : Finset (TropicalTorus ι)) : Set (TropicalTorus ι) :=
  {x | fermatWeberScore S x = fermatWeberValue S}

theorem fermatWeberSet_def (S : Finset (TropicalTorus ι)) :
    fermatWeberSet S = {x | fermatWeberScore S x = fermatWeberValue S} := rfl

@[simp, grind =] theorem mem_fermatWeberSet_iff {S : Finset (TropicalTorus ι)}
    {x : TropicalTorus ι} :
    x ∈ fermatWeberSet S ↔ fermatWeberScore S x = fermatWeberValue S := Iff.rfl

theorem mem_fermatWeberSet_iff_forall_le {S : Finset (TropicalTorus ι)} {x : TropicalTorus ι} :
    x ∈ fermatWeberSet S ↔
      ∀ y : TropicalTorus ι, fermatWeberScore S x ≤ fermatWeberScore S y := by
  refine ⟨fun hx y ↦ hx.symm ▸ fermatWeberValue_le_score S y, fun hall ↦ ?_⟩
  exact le_antisymm (le_csInf ⟨fermatWeberScore S x, x, rfl⟩ fun _ ⟨y, hy⟩ ↦ hy ▸ hall y)
    (fermatWeberValue_le_score S x)

@[simp] theorem fermatWeberSet_empty :
    fermatWeberSet (∅ : Finset (TropicalTorus ι)) = Set.univ := by
  ext x; simp

@[simp] theorem fermatWeberSet_singleton (s : TropicalTorus ι) :
    fermatWeberSet ({s} : Finset (TropicalTorus ι)) = {s} := by
  ext x; rw [mem_fermatWeberSet_iff_forall_le, Set.mem_singleton_iff]
  simp only [fermatWeberScore_apply, Finset.sum_singleton]
  refine ⟨fun h ↦ ?_,
    fun h y ↦ by rw [h, tropicalAsymDist_self]; exact tropicalAsymDist_nonneg s y⟩
  have h0 := h s; rw [tropicalAsymDist_self] at h0
  exact (tropicalAsymDist_eq_zero_iff.mp (le_antisymm h0 (tropicalAsymDist_nonneg s x))).symm

end FermatWeberBasic

/-! ### Compactness, Convexity, Tropical Convexity, and Hull Containment of `FW(S)` -/

section FermatWeberGeometry

variable {ι : Type*}

private lemma continuous_rawTropicalAsymDist [Finite ι] (u : ι → ℝ) :
    Continuous (fun v : ι → ℝ ↦ rawTropicalAsymDist u v) := by
  have := Fintype.ofFinite ι
  by_cases hne : Nonempty ι
  · simp_rw [rawTropicalAsymDist_of_nonempty]
    refine Continuous.add (continuous_finsetSum Finset.univ fun i _ ↦
      (continuous_apply i).sub continuous_const) ?_
    exact continuous_const.mul (Continuous.finset_sup'_apply Finset.univ_nonempty fun i _ ↦
      (continuous_const (y := u i)).sub (continuous_apply i))
  · have : IsEmpty ι := not_nonempty_iff.mp hne
    simp_rw [rawTropicalAsymDist_of_isEmpty]; exact continuous_const

private lemma continuous_fermatWeberScore_mk [Finite ι] (S : Finset (TropicalTorus ι)) :
    Continuous (fun v : ι → ℝ ↦ fermatWeberScore S (TropicalTorus.mk v)) := by
  simp_rw [fermatWeberScore_apply]
  refine continuous_finsetSum S fun s _ ↦ ?_
  obtain ⟨r, rfl⟩ := TropicalTorus.exists_mk s
  simpa only [tropicalAsymDist_mk] using continuous_rawTropicalAsymDist r

private lemma mem_box_of_fermatWeberScore_le [Finite ι] {S : Finset (TropicalTorus ι)}
    {s₀ : TropicalTorus ι} (hs₀ : s₀ ∈ S) {k : ι} {v : ι → ℝ} (hvk : v k = 0)
    {B : ℝ} (hle : fermatWeberScore S (TropicalTorus.mk v) ≤ B) (i : ι) :
    v i ∈ Set.Icc (TropicalTorus.liftZero k s₀ i - B) (TropicalTorus.liftZero k s₀ i + B) := by
  have := Fintype.ofFinite ι
  have hdist : tropicalSymDist s₀ (TropicalTorus.mk v) ≤ B := calc
    tropicalSymDist s₀ (TropicalTorus.mk v)
        ≤ tropicalAsymDist s₀ (TropicalTorus.mk v) := tropicalSymDist_le_tropicalAsymDist _ _
    _ ≤ fermatWeberScore S (TropicalTorus.mk v) :=
        Finset.single_le_sum (fun s _ ↦ tropicalAsymDist_nonneg s _) hs₀
    _ ≤ B := hle
  obtain ⟨r, rfl⟩ := TropicalTorus.exists_mk s₀
  have hne : Nonempty ι := ⟨i⟩
  rw [tropicalSymDist_mk, rawTropicalSymDist_of_nonempty] at hdist
  have hi_le : TropicalTorus.liftZero k (TropicalTorus.mk r) i - v i ≤
      Finset.univ.sup' Finset.univ_nonempty (fun j ↦ r j - v j) -
        Finset.univ.inf' Finset.univ_nonempty (fun j ↦ r j - v j) := by
    have hk_inf := Finset.inf'_le (fun j ↦ r j - v j) (Finset.mem_univ k)
    have hi_sup := Finset.le_sup' (fun j ↦ r j - v j) (Finset.mem_univ i)
    simp only [TropicalTorus.liftZero_mk_apply, hvk, sub_zero] at hk_inf ⊢; linarith
  have hle_i : v i - TropicalTorus.liftZero k (TropicalTorus.mk r) i ≤
      Finset.univ.sup' Finset.univ_nonempty (fun j ↦ r j - v j) -
        Finset.univ.inf' Finset.univ_nonempty (fun j ↦ r j - v j) := by
    have hk_sup := Finset.le_sup' (fun j ↦ r j - v j) (Finset.mem_univ k)
    have hi_inf := Finset.inf'_le (fun j ↦ r j - v j) (Finset.mem_univ i)
    simp only [TropicalTorus.liftZero_mk_apply, hvk, sub_zero] at hk_sup ⊢; linarith
  exact ⟨by linarith, by linarith⟩

private lemma fermatWeberBox_compact [Finite ι] (S : Finset (TropicalTorus ι))
    {s₀ : TropicalTorus ι} (hs₀ : s₀ ∈ S) (k : ι) :
    let B := fermatWeberScore S s₀
    let K : Set (ι → ℝ) := {v | v k = 0 ∧ fermatWeberScore S (TropicalTorus.mk v) ≤ B}
    IsCompact K ∧ K.Nonempty := by
  classical
  have := Fintype.ofFinite ι
  intro B K
  let box : Set (ι → ℝ) := Set.univ.pi fun i ↦
    Set.Icc (TropicalTorus.liftZero k s₀ i - B) (TropicalTorus.liftZero k s₀ i + B)
  have hbox_comp : IsCompact box := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hK_sub : K ⊆ box := fun v ⟨hvk, hvle⟩ i _ ↦ mem_box_of_fermatWeberScore_le hs₀ hvk hvle i
  have hK_closed : IsClosed K :=
    (isClosed_eq (continuous_apply k) continuous_const).inter
      (isClosed_le (continuous_fermatWeberScore_mk S) continuous_const)
  have hK_ne : K.Nonempty := ⟨TropicalTorus.liftZero k s₀,
    TropicalTorus.liftZero_apply_self k s₀, by rw [TropicalTorus.mk_liftZero]⟩
  exact ⟨hbox_comp.of_isClosed_subset hK_closed hK_sub, hK_ne⟩

/-- Nonemptiness of the Fermat–Weber set `fermatWeberSet S` for every finite `S`. -/
theorem fermatWeberSet_nonempty [Finite ι] (S : Finset (TropicalTorus ι)) :
    (fermatWeberSet S).Nonempty := by
  have := Fintype.ofFinite ι
  by_cases hS : S.Nonempty
  · by_cases hne : Nonempty ι
    · obtain ⟨k⟩ := hne; obtain ⟨s₀, hs₀⟩ := hS
      obtain ⟨hK_comp, hK_ne⟩ := fermatWeberBox_compact S hs₀ k
      obtain ⟨v₀, hv₀_mem, hv₀_min⟩ :=
        hK_comp.exists_isMinOn hK_ne (continuous_fermatWeberScore_mk S).continuousOn
      refine ⟨TropicalTorus.mk v₀, (mem_fermatWeberSet_iff_forall_le).mpr fun y ↦ ?_⟩
      by_cases hy : fermatWeberScore S y ≤ fermatWeberScore S s₀
      · have hmin := hv₀_min ⟨TropicalTorus.liftZero_apply_self k y,
          by rwa [TropicalTorus.mk_liftZero]⟩
        change fermatWeberScore S (TropicalTorus.mk v₀) ≤
          fermatWeberScore S (TropicalTorus.mk (TropicalTorus.liftZero k y)) at hmin
        rwa [TropicalTorus.mk_liftZero] at hmin
      · exact hv₀_mem.2.trans (le_of_not_ge hy)
    · have : IsEmpty ι := not_nonempty_iff.mp hne
      have : Subsingleton (TropicalTorus ι) := TropicalTorus.subsingleton_of_subsingleton_index
      exact ⟨0, (mem_fermatWeberSet_iff_forall_le).mpr fun y ↦ by rw [Subsingleton.elim 0 y]⟩
  · rw [Finset.not_nonempty_iff_eq_empty.mp hS, fermatWeberSet_empty]; exact ⟨0, Set.mem_univ _⟩

/-- In any gauge-fixed chart `liftZero k`, `fermatWeberSet S` is compact for nonempty `S`. -/
theorem isCompact_liftZero_fermatWeberSet [Finite ι] {S : Finset (TropicalTorus ι)}
    (hS : S.Nonempty) (k : ι) :
    IsCompact (TropicalTorus.liftZero k '' fermatWeberSet S) := by
  have := Fintype.ofFinite ι
  obtain ⟨s₀, hs₀⟩ := hS
  obtain ⟨hK_comp, _⟩ := fermatWeberBox_compact S hs₀ k
  have himg_closed : IsClosed (TropicalTorus.liftZero k '' fermatWeberSet S) := by
    have heq : TropicalTorus.liftZero k '' fermatWeberSet S =
        {v : ι → ℝ | v k = 0 ∧
          fermatWeberScore S (TropicalTorus.mk v) = fermatWeberValue S} := by
      ext v; rw [TropicalTorus.liftZero_image_eq_iff, mem_fermatWeberSet_iff]; rfl
    rw [heq]
    exact (isClosed_eq (continuous_apply k) continuous_const).inter
      (isClosed_eq (continuous_fermatWeberScore_mk S) continuous_const)
  have himg_sub : TropicalTorus.liftZero k '' fermatWeberSet S ⊆
      {v | v k = 0 ∧ fermatWeberScore S (TropicalTorus.mk v) ≤ fermatWeberScore S s₀} := by
    rintro v ⟨p, hp, rfl⟩
    refine ⟨TropicalTorus.liftZero_apply_self k p, ?_⟩
    rw [TropicalTorus.mk_liftZero, mem_fermatWeberSet_iff.mp hp]
    exact fermatWeberValue_le_score S s₀
  exact hK_comp.of_isClosed_subset himg_closed himg_sub

/-- Classical convexity of `fermatWeberSet S` in every gauge-fixed coordinate chart `liftZero k`. -/
theorem convex_liftZero_fermatWeberSet [Finite ι] (S : Finset (TropicalTorus ι)) (k : ι) :
    Convex ℝ (TropicalTorus.liftZero k '' fermatWeberSet S) := by
  have := Fintype.ofFinite ι
  rintro u hu v hv a b ha hb hab
  rw [TropicalTorus.liftZero_image_eq_iff] at hu hv ⊢
  refine ⟨by simp [hu.1, hv.1], (mem_fermatWeberSet_iff_forall_le).mpr fun y ↦ ?_⟩
  have hscore_le : fermatWeberScore S (TropicalTorus.mk (a • u + b • v)) ≤
      a * fermatWeberScore S (TropicalTorus.mk u) +
        b * fermatWeberScore S (TropicalTorus.mk v) := by
    simp only [fermatWeberScore_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun s _ ↦ ?_
    obtain ⟨r, rfl⟩ := TropicalTorus.exists_mk s
    rw [tropicalAsymDist_mk, tropicalAsymDist_mk, tropicalAsymDist_mk]
    by_cases hne : Nonempty ι
    · simp only [rawTropicalAsymDist_of_nonempty]
      have hsum : ∑ i : ι, ((a • u + b • v) i - r i) =
          a * ∑ i : ι, (u i - r i) + b * ∑ i : ι, (v i - r i) := by
        simp only [Finset.mul_sum, ← Finset.sum_add_distrib, Pi.add_apply, Pi.smul_apply,
          smul_eq_mul]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        calc a * u i + b * v i - r i
            = a * u i + b * v i - (a + b) * r i := by rw [hab, one_mul]
          _ = a * (u i - r i) + b * (v i - r i) := by ring
      have hsup : Finset.univ.sup' Finset.univ_nonempty (fun i : ι ↦ r i - (a • u + b • v) i) ≤
          a * Finset.univ.sup' Finset.univ_nonempty (fun i : ι ↦ r i - u i) +
            b * Finset.univ.sup' Finset.univ_nonempty (fun i : ι ↦ r i - v i) := by
        refine Finset.sup'_le _ _ fun i hi ↦ ?_
        have heq : r i - (a • u + b • v) i = a * (r i - u i) + b * (r i - v i) := by
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          calc r i - (a * u i + b * v i) = (a + b) * r i - (a * u i + b * v i) := by
                rw [hab, one_mul]
            _ = a * (r i - u i) + b * (r i - v i) := by ring
        rw [heq]
        exact add_le_add
          (mul_le_mul_of_nonneg_left (Finset.le_sup' (fun j ↦ r j - u j) hi) ha)
          (mul_le_mul_of_nonneg_left (Finset.le_sup' (fun j ↦ r j - v j) hi) hb)
      have hcard : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
      nlinarith
    · have : IsEmpty ι := not_nonempty_iff.mp hne
      simp [rawTropicalAsymDist_of_isEmpty]
  have hmin_u := (mem_fermatWeberSet_iff_forall_le).mp hu.2 y
  have hmin_v := (mem_fermatWeberSet_iff_forall_le).mp hv.2 y
  calc fermatWeberScore S (TropicalTorus.mk (a • u + b • v))
      ≤ a * fermatWeberScore S (TropicalTorus.mk u) +
          b * fermatWeberScore S (TropicalTorus.mk v) := hscore_le
    _ ≤ a * fermatWeberScore S y + b * fermatWeberScore S y :=
        add_le_add (mul_le_mul_of_nonneg_left hmin_u ha) (mul_le_mul_of_nonneg_left hmin_v hb)
    _ = fermatWeberScore S y := by rw [← add_mul, hab, one_mul]

private lemma sup_and_inf_mem_fermatWeberSet [Finite ι] (S : Finset (TropicalTorus ι))
    {x y : ι → ℝ} (hx : TropicalTorus.mk x ∈ fermatWeberSet S)
    (hy : TropicalTorus.mk y ∈ fermatWeberSet S) :
    TropicalTorus.mk (x ⊔ y) ∈ fermatWeberSet S ∧
      TropicalTorus.mk (x ⊓ y) ∈ fermatWeberSet S := by
  have hsum : fermatWeberScore S (TropicalTorus.mk (x ⊔ y)) +
      fermatWeberScore S (TropicalTorus.mk (x ⊓ y)) ≤
      fermatWeberScore S (TropicalTorus.mk x) + fermatWeberScore S (TropicalTorus.mk y) := by
    simp only [fermatWeberScore_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun s _ ↦ ?_
    obtain ⟨r, rfl⟩ := TropicalTorus.exists_mk s
    simpa only [tropicalAsymDist_mk] using rawTropicalAsymDist_sup_add_inf_le r x y
  rw [mem_fermatWeberSet_iff.mp hx, mem_fermatWeberSet_iff.mp hy] at hsum
  have hsup_ge := fermatWeberValue_le_score S (TropicalTorus.mk (x ⊔ y))
  have hinf_ge := fermatWeberValue_le_score S (TropicalTorus.mk (x ⊓ y))
  exact ⟨mem_fermatWeberSet_iff.mpr (le_antisymm (by linarith) hsup_ge),
    mem_fermatWeberSet_iff.mpr (le_antisymm (by linarith) hinf_ge)⟩

/-- `fermatWeberSet S` is max-tropically convex. -/
theorem isMaxTropConvex_fermatWeberSet [Finite ι] (S : Finset (TropicalTorus ι)) :
    IsMaxTropConvex (fermatWeberSet S) := by
  intro x y hx hy a b
  have hx' : TropicalTorus.mk (fun i ↦ x i + a) ∈ fermatWeberSet S := by
    rwa [TropicalTorus.mk_add_const]
  have hy' : TropicalTorus.mk (fun i ↦ y i + b) ∈ fermatWeberSet S := by
    rwa [TropicalTorus.mk_add_const]
  exact (sup_and_inf_mem_fermatWeberSet S hx' hy').1

/-- `fermatWeberSet S` is min-tropically convex. -/
theorem isMinTropConvex_fermatWeberSet [Finite ι] (S : Finset (TropicalTorus ι)) :
    IsMinTropConvex (fermatWeberSet S) := by
  intro x y hx hy a b
  have hx' : TropicalTorus.mk (fun i ↦ x i + a) ∈ fermatWeberSet S := by
    rwa [TropicalTorus.mk_add_const]
  have hy' : TropicalTorus.mk (fun i ↦ y i + b) ∈ fermatWeberSet S := by
    rwa [TropicalTorus.mk_add_const]
  exact (sup_and_inf_mem_fermatWeberSet S hx' hy').2

/-- For every nonempty finite `S`, `fermatWeberSet S ⊆ tropConvexHull (S : Set _)`. -/
theorem fermatWeberSet_subset_tropConvexHull [Finite ι] {S : Finset (TropicalTorus ι)}
    (hS : S.Nonempty) :
    fermatWeberSet S ⊆ tropConvexHull (S : Set (TropicalTorus ι)) := by
  intro x hx; by_cases hne : Nonempty ι
  · by_contra hx_not
    have hlt : fermatWeberScore S (tropProj S hS x) < fermatWeberScore S x :=
      Finset.sum_lt_sum_of_nonempty hS fun s hs ↦ tropicalAsymDist_tropProj_lt hS hs hx_not
    linarith [fermatWeberValue_le_score S (tropProj S hS x), mem_fermatWeberSet_iff.mp hx]
  · have : IsEmpty ι := not_nonempty_iff.mp hne
    have : Subsingleton (TropicalTorus ι) := TropicalTorus.subsingleton_of_subsingleton_index
    obtain ⟨s₀, hs₀⟩ := hS; rw [Subsingleton.elim x s₀]
    exact subset_tropConvexHull _ hs₀

end FermatWeberGeometry

/-! ### Polytrope Tropical Vertices and Minimal Generating Sets -/

section PolytropeVertices

variable {ι : Type*}

private lemma sup'_mem_of_isMaxTropConvex' {K : Set (TropicalTorus ι)} (hK : IsMaxTropConvex K) :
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
        rw [add_zero, add_zero, Finset.sup'_cons hU']]
    exact hcomb

private lemma inf'_mem_of_isMinTropConvex' {K : Set (TropicalTorus ι)} (hK : IsMinTropConvex K) :
    ∀ (U : Finset (ι → ℝ)) (hU : U.Nonempty), (∀ f ∈ U, TropicalTorus.mk f ∈ K) →
      TropicalTorus.mk (fun i ↦ U.inf' hU fun f ↦ f i) ∈ K := by
  classical
  intro U hU; induction hU using Finset.Nonempty.cons_induction with
  | singleton f =>
    intro hKf; simp only [Finset.inf'_singleton]; exact hKf f (Finset.mem_singleton_self f)
  | cons f U' hf hU' ih =>
    intro hKf
    have hcomb := hK (hKf f (Finset.mem_cons_self f U'))
      (ih fun g hg ↦ hKf g (Finset.mem_cons_of_mem hg)) 0 0
    rw [show (fun i : ι ↦ (U'.cons f hf).inf' (Finset.cons_nonempty hf) fun g ↦ g i) =
      fun i ↦ min (f i + 0) ((U'.inf' hU' fun g ↦ g i) + 0) from funext fun i ↦ by
        rw [add_zero, add_zero, Finset.inf'_cons hU']]
    exact hcomb

private noncomputable def colInfVec (k : ι) (K : Set (TropicalTorus ι)) (i : ι) : ℝ :=
  sInf ((fun x : TropicalTorus ι ↦ TropicalTorus.liftZero k x i) '' K)

private lemma colInfVec_mem_liftZero [Finite ι] {K : Set (TropicalTorus ι)} (hK : K.Nonempty)
    (hmin : IsMinTropConvex K) {k : ι} (hcomp : IsCompact (TropicalTorus.liftZero k '' K)) :
    colInfVec k K ∈ TropicalTorus.liftZero k '' K := by
  classical
  have := Fintype.ofFinite ι
  let C : Set (ι → ℝ) := TropicalTorus.liftZero k '' K
  have hC_ne : C.Nonempty := hK.image _
  have hC_closed : IsClosed C := hcomp.isClosed
  change colInfVec k K ∈ C
  rw [← hC_closed.closure_eq, Metric.mem_closure_iff]
  intro ε hε
  have hbdd : ∀ j : ι, BddBelow ((fun v : ι → ℝ ↦ v j) '' C) := fun j ↦
    (hcomp.image (continuous_apply j)).bddBelow
  have himg_eq : ∀ j : ι, (fun x : TropicalTorus ι ↦ TropicalTorus.liftZero k x j) '' K =
      (fun v : ι → ℝ ↦ v j) '' C := fun j ↦ by ext y; simp [C]
  have hv_ex : ∀ j : ι, ∃ v ∈ C, v j < colInfVec k K j + ε := fun j ↦ by
    have hlt : colInfVec k K j < colInfVec k K j + ε := lt_add_of_pos_right _ hε
    rw [colInfVec, himg_eq j] at hlt
    obtain ⟨y, ⟨v, hvC, rfl⟩, hvy⟩ := exists_lt_of_csInf_lt (hC_ne.image _) hlt
    exact ⟨v, hvC, by dsimp only at hvy; rw [colInfVec, himg_eq j]; exact hvy⟩
  choose v hvC hvlt using hv_ex
  let U : Finset (ι → ℝ) := Finset.univ.image v
  have hne_ι : Nonempty ι := ⟨k⟩
  have hU : U.Nonempty := Finset.univ_nonempty.image v
  let w : ι → ℝ := fun i ↦ U.inf' hU (fun f ↦ f i)
  have hw_mem : w ∈ C := by
    rw [TropicalTorus.liftZero_image_eq_iff]
    refine ⟨?_, ?_⟩
    · have hk0 : ∀ f ∈ U, f k = 0 := fun f hf ↦ by
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hf
        exact ((TropicalTorus.liftZero_image_eq_iff k).mp (hvC j)).1
      exact le_antisymm
        ((Finset.inf'_le (fun f : ι → ℝ ↦ f k)
          (Finset.mem_image_of_mem v (Finset.mem_univ k))).trans_eq
          (hk0 _ (Finset.mem_image_of_mem v (Finset.mem_univ k))))
        (Finset.le_inf' hU _ fun f hf ↦ (hk0 f hf).ge)
    · exact inf'_mem_of_isMinTropConvex' hmin U hU fun f hf ↦ by
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hf
        exact ((TropicalTorus.liftZero_image_eq_iff k).mp (hvC j)).2
  refine ⟨w, hw_mem, (dist_pi_lt_iff hε).mpr fun i ↦ ?_⟩
  have hw_ge : colInfVec k K i ≤ w i := by
    rw [colInfVec, himg_eq i]
    exact csInf_le (hbdd i) ⟨w, hw_mem, rfl⟩
  have hw_le : w i ≤ v i i :=
    Finset.inf'_le (fun f : ι → ℝ ↦ f i) (Finset.mem_image_of_mem v (Finset.mem_univ i))
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith [hvlt i], by linarith [hvlt i]⟩

private lemma exists_exact_rep_tropConvexHull' {S : Set (TropicalTorus ι)} {x : ι → ℝ}
    (hx : TropicalTorus.mk x ∈ tropConvexHull S) :
    ∃ (T : Finset (TropicalTorus ι)) (hT : T.Nonempty) (c : T → ℝ), (∀ t : T, t.val ∈ S) ∧
      ∀ i : ι, x i = Finset.univ.sup' (Finset.univ_nonempty_iff.mpr hT.to_subtype)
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
  refine ⟨T, hT, fun t ↦ c' t + d, fun t ↦ (hrep t).1, fun i ↦ ?_⟩
  have hadd : Finset.univ.sup' (Finset.univ_nonempty_iff.mpr hT.to_subtype)
      (fun t : T ↦ Classical.choose (TropicalTorus.exists_mk t.val) i + (c' t + d)) =
      Finset.univ.sup' (Finset.univ_nonempty_iff.mpr hT.to_subtype)
        (fun t : T ↦ Classical.choose (TropicalTorus.exists_mk t.val) i + c' t) + d := by
    refine le_antisymm (Finset.sup'_le _ _ fun t ht ↦ ?_) ?_
    · have hle := Finset.le_sup'
        (fun u : T ↦ Classical.choose (TropicalTorus.exists_mk u.val) i + c' u) ht
      linarith
    · obtain ⟨t₀, ht₀, hteq⟩ := Finset.exists_mem_eq_sup'
        (Finset.univ_nonempty_iff.mpr hT.to_subtype)
        (fun t : T ↦ Classical.choose (TropicalTorus.exists_mk t.val) i + c' t)
      rw [hteq]
      have hle := Finset.le_sup' (fun t : T ↦
        (Classical.choose (TropicalTorus.exists_mk t.val) i + c' t) + d) ht₀
      simpa only [add_assoc] using hle
  rw [hadd]; linarith [hd i]

private lemma mem_tropConvexHull_erase_of_mem_tropConvexHull_subset
    [DecidableEq (TropicalTorus ι)]
    (T : Finset (TropicalTorus ι)) (A : Set (TropicalTorus ι)) (v : TropicalTorus ι)
    (hvA : v ∈ tropConvexHull A) (hvNotA : v ∉ A) (hAT : A ⊆ tropConvexHull (T : Set _)) :
    v ∈ tropConvexHull ((T.erase v : Finset (TropicalTorus ι)) : Set (TropicalTorus ι)) := by
  classical
  by_cases hne : Nonempty ι
  · let rep₀ : TropicalTorus ι → ι → ℝ := fun q ↦ Classical.choose (TropicalTorus.exists_mk q)
    have hrep₀ : ∀ q, TropicalTorus.mk (rep₀ q) = q := fun q ↦
      Classical.choose_spec (TropicalTorus.exists_mk q)
    let r_v : ι → ℝ := rep₀ v
    have hrv : TropicalTorus.mk r_v = v := hrep₀ v
    have hvA' : TropicalTorus.mk r_v ∈ tropConvexHull A := hrv.symm ▸ hvA
    obtain ⟨U, hU, cU, hUA, hrv_eq⟩ := exists_exact_rep_tropConvexHull' hvA'
    have huT : ∀ u : U, ∃ (Tu : Finset (TropicalTorus ι)) (hTu : Tu.Nonempty) (a : Tu → ℝ),
        (∀ t : Tu, t.val ∈ T) ∧ ∀ i : ι, rep₀ u.val i = Finset.univ.sup'
          (Finset.univ_nonempty_iff.mpr hTu.to_subtype) (fun t : Tu ↦ rep₀ t.val i + a t) := by
      intro u
      have hu_mem : TropicalTorus.mk (rep₀ u.val) ∈ tropConvexHull (T : Set _) := by
        rw [hrep₀]; exact hAT (hUA u)
      exact exists_exact_rep_tropConvexHull' hu_mem
    choose Tu hTu a hTuT hau using huT
    have hr_le : ∀ (u : U) (t : Tu u) (i : ι), rep₀ t.val i + (a u t + cU u) ≤ r_v i := by
      intro u t i
      have h1 : rep₀ t.val i + a u t ≤ rep₀ u.val i := by
        rw [hau u i]; exact Finset.le_sup' (fun s : Tu u ↦ rep₀ s.val i + a u s) (Finset.mem_univ t)
      have h2 : rep₀ u.val i + cU u ≤ r_v i := by
        rw [hrv_eq i]; exact Finset.le_sup' (fun w : U ↦ rep₀ w.val i + cU w) (Finset.mem_univ u)
      linarith
    have hneg_v : ∀ (u : U) (t : Tu u), t.val = v → a u t + cU u < 0 := by
      intro u t htv
      have hrep_eq : rep₀ t.val = r_v := by rw [htv]
      have hle0 : a u t + cU u ≤ 0 := by
        obtain ⟨i₀⟩ := hne
        have h := hr_le u t i₀; rw [hrep_eq] at h; linarith
      refine lt_of_le_of_ne hle0 fun hzero ↦ ?_
      have heq_const : ∀ i : ι, rep₀ u.val i - r_v i = -cU u := fun i ↦ by
        have h1 : rep₀ t.val i + a u t ≤ rep₀ u.val i := by
          rw [hau u i]
          exact Finset.le_sup' (fun s : Tu u ↦ rep₀ s.val i + a u s) (Finset.mem_univ t)
        have h2 : rep₀ u.val i + cU u ≤ r_v i := by
          rw [hrv_eq i]; exact Finset.le_sup' (fun w : U ↦ rep₀ w.val i + cU w) (Finset.mem_univ u)
        rw [hrep_eq] at h1; linarith
      have hu_eq_v : u.val = v := by
        rw [← hrep₀ u.val, ← hrv]; exact TropicalTorus.mk_eq_mk_iff.mpr ⟨-cU u, heq_const⟩
      exact hvNotA (hu_eq_v ▸ hUA u)
    let P : Type _ := Σ u : U, Tu u
    let PFin : Finset P := Finset.univ.filter fun p : P ↦ p.2.val ≠ v
    have hPFin_att : ∀ i : ι, ∃ p ∈ PFin, rep₀ p.2.val i + (a p.1 p.2 + cU p.1) = r_v i := by
      intro i
      obtain ⟨u₀, _, hu₀⟩ := Finset.exists_mem_eq_sup'
        (Finset.univ_nonempty_iff.mpr hU.to_subtype) (fun u : U ↦ rep₀ u.val i + cU u)
      have hTu₀ : (Finset.univ : Finset (Tu u₀)).Nonempty :=
        Finset.univ_nonempty_iff.mpr (hTu u₀).to_subtype
      obtain ⟨t₀, _, ht₀⟩ := Finset.exists_mem_eq_sup' hTu₀ (fun t : Tu u₀ ↦ rep₀ t.val i + a u₀ t)
      have hsum_eq : rep₀ t₀.val i + (a u₀ t₀ + cU u₀) = r_v i := by
        have hrv' := hrv_eq i; have hau' := hau u₀ i; linarith
      have hne_v : t₀.val ≠ v := fun htv ↦ by
        have hlt := hneg_v u₀ t₀ htv
        have hrep_eq : rep₀ t₀.val = r_v := by rw [htv]
        rw [hrep_eq] at hsum_eq; linarith
      exact ⟨⟨u₀, t₀⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne_v⟩, hsum_eq⟩
    obtain ⟨i₀⟩ := hne
    obtain ⟨p₀, hp₀, _⟩ := hPFin_att i₀
    let f : P → (ι → ℝ) := fun p i ↦ rep₀ p.2.val i + (a p.1 p.2 + cU p.1)
    let VSet : Finset (ι → ℝ) := PFin.image f
    have hVSet : VSet.Nonempty := ⟨f p₀, Finset.mem_image_of_mem f hp₀⟩
    have hsup_eq : (fun i : ι ↦ VSet.sup' hVSet fun g ↦ g i) = r_v := by
      ext i; refine le_antisymm (Finset.sup'_le hVSet _ fun g hg ↦ ?_) ?_
      · obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hg
        exact hr_le p.1 p.2 i
      · obtain ⟨p, hp, hpeq⟩ := hPFin_att i
        exact hpeq ▸ Finset.le_sup' (fun g ↦ g i) (Finset.mem_image_of_mem f hp)
    have hmem_mk : TropicalTorus.mk (fun i : ι ↦ VSet.sup' hVSet fun g ↦ g i) ∈
        tropConvexHull ((T.erase v : Finset (TropicalTorus ι)) : Set (TropicalTorus ι)) := by
      refine sup'_mem_of_isMaxTropConvex'
        (isMaxTropConvex_tropConvexHull _) VSet hVSet fun g hg ↦ ?_
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hg
      have hpne : p.2.val ≠ v := (Finset.mem_filter.mp hp).2
      have hmem_erase : p.2.val ∈ T.erase v := Finset.mem_erase.mpr ⟨hpne, hTuT p.1 p.2⟩
      change TropicalTorus.mk (fun i ↦ rep₀ p.2.val i + (a p.1 p.2 + cU p.1)) ∈ _
      rw [TropicalTorus.mk_add_const, hrep₀]
      exact subset_tropConvexHull _ hmem_erase
    rwa [hsup_eq, hrv] at hmem_mk
  · have : IsEmpty ι := not_nonempty_iff.mp hne
    have : Subsingleton (TropicalTorus ι) := TropicalTorus.subsingleton_of_subsingleton_index
    obtain ⟨U, hU, _, _, hUA, _⟩ := mem_tropConvexHull_iff.mp hvA
    obtain ⟨u₀, hu₀⟩ := hU
    exact absurd (Subsingleton.elim u₀ v ▸ (hUA ⟨u₀, hu₀⟩).1) hvNotA

private lemma filter_notMem_erase_eq_min_card [DecidableEq (TropicalTorus ι)]
    (G : Finset (TropicalTorus ι))
    [∀ v, Decidable (v ∉ tropConvexHull ((G.erase v : Finset (TropicalTorus ι)) :
      Set (TropicalTorus ι)))] :
    let E := G.filter fun v ↦ v ∉ tropConvexHull ((G.erase v : Finset (TropicalTorus ι)) :
      Set (TropicalTorus ι))
    tropConvexHull (E : Set (TropicalTorus ι)) = tropConvexHull (G : Set (TropicalTorus ι)) ∧
      ∀ S : Set (TropicalTorus ι), S ⊆ tropConvexHull (G : Set (TropicalTorus ι)) →
        tropConvexHull (G : Set (TropicalTorus ι)) ⊆ tropConvexHull S →
        (E : Set (TropicalTorus ι)) ⊆ S := by
  classical
  intro E
  have hE_sub : ∀ S : Set (TropicalTorus ι), S ⊆ tropConvexHull (G : Set (TropicalTorus ι)) →
      tropConvexHull (G : Set (TropicalTorus ι)) ⊆ tropConvexHull S →
      (E : Set (TropicalTorus ι)) ⊆ S := by
    intro S hSG hGS v hvE
    by_contra hvS
    have hvE' : v ∈ E := Finset.mem_coe.mp hvE
    dsimp only [E] at hvE'
    have hvG : v ∈ G := (Finset.mem_filter.mp hvE').1
    have hvNotErase : v ∉ tropConvexHull ((G.erase v : Finset (TropicalTorus ι)) :
        Set (TropicalTorus ι)) := (Finset.mem_filter.mp hvE').2
    have hvS_hull : v ∈ tropConvexHull S := hGS (subset_tropConvexHull _ (Finset.mem_coe.mpr hvG))
    exact hvNotErase (mem_tropConvexHull_erase_of_mem_tropConvexHull_subset G S v hvS_hull hvS hSG)
  let P : Finset (TropicalTorus ι) → Prop := fun T ↦
    T ⊆ G ∧ tropConvexHull (T : Set (TropicalTorus ι)) =
      tropConvexHull (G : Set (TropicalTorus ι))
  have hEx : ∃ n : ℕ, ∃ T : Finset (TropicalTorus ι), P T ∧ T.card = n :=
    ⟨G.card, G, ⟨Finset.Subset.rfl, rfl⟩, rfl⟩
  let nMin := Nat.find hEx
  obtain ⟨T, ⟨hTG, hT_hull⟩, _⟩ := Nat.find_spec hEx
  have hT_min : ∀ v ∈ T, v ∉ tropConvexHull ((T.erase v : Finset (TropicalTorus ι)) :
      Set (TropicalTorus ι)) := by
    intro v hvT hv_erase
    have hsub : tropConvexHull (T : Set (TropicalTorus ι)) ⊆
        tropConvexHull ((T.erase v : Finset (TropicalTorus ι)) : Set (TropicalTorus ι)) := by
      refine tropConvexHull_subset_of_isMaxTropConvex (fun t ht ↦ ?_)
        (isMaxTropConvex_tropConvexHull _)
      by_cases htv : t = v
      · rwa [htv]
      · exact subset_tropConvexHull _ (Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨htv, ht⟩))
    have heq_hull : tropConvexHull ((T.erase v : Finset (TropicalTorus ι)) :
        Set (TropicalTorus ι)) = tropConvexHull (G : Set (TropicalTorus ι)) :=
      hT_hull ▸ Set.Subset.antisymm
        (tropConvexHull_mono (Finset.coe_subset.mpr (Finset.erase_subset v T))) hsub
    have hle := Nat.find_min' hEx
      ⟨T.erase v, ⟨(Finset.erase_subset v T).trans hTG, heq_hull⟩, rfl⟩
    have hcard_lt : (T.erase v).card < T.card := Finset.card_erase_lt_of_mem hvT
    omega
  have hTE : T = E := by
    apply Finset.Subset.antisymm
    · intro v hvT
      dsimp only [E]
      refine Finset.mem_filter.mpr ⟨hTG hvT, fun hv_Gerase ↦ ?_⟩
      have hG_erase_sub : ((G.erase v : Finset (TropicalTorus ι)) : Set (TropicalTorus ι)) ⊆
          tropConvexHull (T : Set (TropicalTorus ι)) := by
        rw [hT_hull]
        exact (Finset.coe_subset.mpr (Finset.erase_subset v G)).trans (subset_tropConvexHull _)
      exact hT_min v hvT (mem_tropConvexHull_erase_of_mem_tropConvexHull_subset T _ v hv_Gerase
        (Finset.notMem_erase v G) hG_erase_sub)
    · intro v hvE
      exact hE_sub (T : Set (TropicalTorus ι))
        (by rw [← hT_hull]; exact subset_tropConvexHull _) (by rw [hT_hull])
        (Finset.mem_coe.mpr hvE)
  exact ⟨hTE ▸ hT_hull, hE_sub⟩

/-- Canonical minimal tropical generating set of a compact polytrope `K ⊆ TropicalTorus ι`
(returns `∅` outside the nonempty compact max- and min-tropically convex regime). -/
noncomputable def tropicalVertices [Fintype ι] (K : Set (TropicalTorus ι)) :
    Finset (TropicalTorus ι) := by
  classical
  exact if _ : K.Nonempty ∧ IsMaxTropConvex K ∧ IsMinTropConvex K ∧
      ∃ k : ι, IsCompact (TropicalTorus.liftZero k '' K) then
    let G : Finset (TropicalTorus ι) := Finset.univ.image fun k : ι ↦ TropicalTorus.mk
      fun i ↦ sInf ((fun x : TropicalTorus ι ↦ TropicalTorus.liftZero k x i) '' K)
    G.filter fun v ↦ v ∉ tropConvexHull ((G.erase v : Finset (TropicalTorus ι)) : Set _)
  else if _ : IsEmpty ι ∧ K.Nonempty then {0} else ∅

theorem tropicalVertices_def [Fintype ι] (K : Set (TropicalTorus ι)) :
    tropicalVertices K = by
      classical
      exact if _ : K.Nonempty ∧ IsMaxTropConvex K ∧ IsMinTropConvex K ∧
          ∃ k : ι, IsCompact (TropicalTorus.liftZero k '' K) then
        let G : Finset (TropicalTorus ι) := Finset.univ.image fun k : ι ↦ TropicalTorus.mk
          fun i ↦ sInf ((fun x : TropicalTorus ι ↦ TropicalTorus.liftZero k x i) '' K)
        G.filter fun v ↦ v ∉ tropConvexHull ((G.erase v : Finset (TropicalTorus ι)) : Set _)
      else if _ : IsEmpty ι ∧ K.Nonempty then {0} else ∅ := rfl

private lemma colInf_gen_eq [Fintype ι] [Nonempty ι] [DecidableEq (TropicalTorus ι)]
    {K : Set (TropicalTorus ι)} (hK : K.Nonempty)
    (hmax : IsMaxTropConvex K) (hmin : IsMinTropConvex K)
    (hcomp : ∃ k : ι, IsCompact (TropicalTorus.liftZero k '' K)) :
    let G : Finset (TropicalTorus ι) :=
      Finset.univ.image fun k : ι ↦ TropicalTorus.mk (colInfVec k K)
    tropConvexHull (G : Set (TropicalTorus ι)) = K := by
  intro G
  obtain ⟨k₀, hk₀⟩ := hcomp
  have hcomp_all : ∀ k : ι, IsCompact (TropicalTorus.liftZero k '' K) := fun k ↦
    (TropicalTorus.isCompact_liftZero_image_iff k₀ k).mp hk₀
  have hG_mem : (G : Set (TropicalTorus ι)) ⊆ K := by
    rintro g hg; dsimp only [G] at hg
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hg)
    exact ((TropicalTorus.liftZero_image_eq_iff k).mp
      (colInfVec_mem_liftZero hK hmin (hcomp_all k))).2
  refine Set.Subset.antisymm (tropConvexHull_subset_of_isMaxTropConvex hG_mem hmax) fun p hp ↦ ?_
  obtain ⟨r, rfl⟩ := TropicalTorus.exists_mk p
  have hr_eq : (fun i : ι ↦ Finset.univ.sup' Finset.univ_nonempty
      (fun k : ι ↦ colInfVec k K i + r k)) = r := by
    ext i
    have hbdd : ∀ k : ι, BddBelow ((fun x : TropicalTorus ι ↦ TropicalTorus.liftZero k x i) '' K) :=
      fun k ↦ by
        have heq : (fun x ↦ TropicalTorus.liftZero k x i) '' K =
            (fun v : ι → ℝ ↦ v i) '' (TropicalTorus.liftZero k '' K) := by ext y; simp
        rw [heq]; exact ((hcomp_all k).image (continuous_apply i)).bddBelow
    refine le_antisymm (Finset.sup'_le _ _ fun k _ ↦ ?_) ?_
    · have hle : colInfVec k K i ≤ TropicalTorus.liftZero k (TropicalTorus.mk r) i :=
        csInf_le (hbdd k) ⟨TropicalTorus.mk r, hp, rfl⟩
      simp only [TropicalTorus.liftZero_mk_apply] at hle; linarith
    · have hk_zero : colInfVec i K i = 0 := by
        have himg : (fun x : TropicalTorus ι ↦ TropicalTorus.liftZero i x i) '' K = {0} := by
          ext y; simp only [Set.mem_image, Set.mem_singleton_iff, TropicalTorus.liftZero_apply_self]
          exact ⟨fun ⟨_, _, hy⟩ ↦ hy.symm, fun hy ↦ by
            obtain ⟨x₀, hx₀⟩ := hK; exact ⟨x₀, hx₀, hy.symm⟩⟩
        rw [colInfVec, himg, csInf_singleton]
      have hle := Finset.le_sup' (fun k : ι ↦ colInfVec k K i + r k) (Finset.mem_univ i)
      rw [hk_zero, zero_add] at hle; exact hle
  rw [← hr_eq]
  have hsup := sup'_mem_of_isMaxTropConvex' (isMaxTropConvex_tropConvexHull (G : Set _))
    (Finset.univ.image fun k : ι ↦ fun i : ι ↦ colInfVec k K i + r k)
    (Finset.univ_nonempty.image _) fun f hf ↦ by
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hf
      rw [TropicalTorus.mk_add_const]
      exact subset_tropConvexHull _
        (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ k)))
  rwa [show (fun i : ι ↦ (Finset.univ.image fun k : ι ↦ fun j : ι ↦ colInfVec k K j + r k).sup'
      (Finset.univ_nonempty.image _) fun f ↦ f i) =
      fun i ↦ Finset.univ.sup' Finset.univ_nonempty fun k : ι ↦ colInfVec k K i + r k from
    funext fun i ↦ by rw [Finset.sup'_image]; rfl] at hsup

/-- Exact tropical generation identity for `tropicalVertices K` of a compact polytrope `K`. -/
theorem tropConvexHull_tropicalVertices [Fintype ι] {K : Set (TropicalTorus ι)} (hK : K.Nonempty)
    (hmax : IsMaxTropConvex K) (hmin : IsMinTropConvex K)
    (hcomp : ∀ k : ι, IsCompact (TropicalTorus.liftZero k '' K)) :
    tropConvexHull ((tropicalVertices K : Finset (TropicalTorus ι)) : Set (TropicalTorus ι)) =
      K := by
  classical
  by_cases hne : Nonempty ι
  · obtain ⟨k₀⟩ := hne
    rw [tropicalVertices_def]; split_ifs with hcond
    · exact (filter_notMem_erase_eq_min_card _).1.trans
        (@colInf_gen_eq _ _ ⟨k₀⟩ _ _ hK hmax hmin ⟨k₀, hcomp k₀⟩)
    · exact absurd ⟨hK, hmax, hmin, k₀, hcomp k₀⟩ hcond
    · exact absurd ⟨hK, hmax, hmin, k₀, hcomp k₀⟩ hcond
  · have hEmpty : IsEmpty ι := not_nonempty_iff.mp hne
    have hSub : Subsingleton (TropicalTorus ι) := TropicalTorus.subsingleton_of_subsingleton_index
    rw [tropicalVertices_def]; split_ifs with hcond h2
    · obtain ⟨_, _, _, k, _⟩ := hcond; exact absurd ⟨k⟩ hne
    · refine Set.Subset.antisymm (tropConvexHull_subset_of_isMaxTropConvex (fun x hx ↦ ?_) hmax)
        fun x _ ↦ ?_
      · rw [Finset.coe_singleton, Set.mem_singleton_iff] at hx
        obtain ⟨y, hy⟩ := hK; rwa [Subsingleton.elim x y]
      · rw [Finset.coe_singleton, Subsingleton.elim x 0]
        exact subset_tropConvexHull _ (Set.mem_singleton 0)
    · exact absurd ⟨hEmpty, hK⟩ h2

/-- Nonemptiness of `tropicalVertices K` for every nonempty compact polytrope `K`. -/
theorem tropicalVertices_nonempty [Fintype ι] {K : Set (TropicalTorus ι)} (hK : K.Nonempty)
    (hmax : IsMaxTropConvex K) (hmin : IsMinTropConvex K)
    (hcomp : ∀ k : ι, IsCompact (TropicalTorus.liftZero k '' K)) :
    (tropicalVertices K).Nonempty := by
  by_contra hempty
  have heq : (tropicalVertices K) = ∅ := Finset.not_nonempty_iff_eq_empty.mp hempty
  have hhull := tropConvexHull_tropicalVertices hK hmax hmin hcomp
  rw [heq, Finset.coe_empty] at hhull
  obtain ⟨x, hx⟩ := hK
  rw [← hhull] at hx
  obtain ⟨T, hT, _, _, hTsub, _⟩ := mem_tropConvexHull_iff.mp hx
  obtain ⟨t, ht⟩ := hT
  exact (hTsub ⟨t, ht⟩).1

/-- Every vertex in `tropicalVertices K` lies in `K`. -/
theorem tropicalVertices_subset [Fintype ι] {K : Set (TropicalTorus ι)} (hK : K.Nonempty)
    (hmax : IsMaxTropConvex K) (hmin : IsMinTropConvex K)
    (hcomp : ∀ k : ι, IsCompact (TropicalTorus.liftZero k '' K)) :
    ((tropicalVertices K : Finset (TropicalTorus ι)) : Set (TropicalTorus ι)) ⊆ K :=
  (subset_tropConvexHull _).trans (tropConvexHull_tropicalVertices hK hmax hmin hcomp).subset

/-- Universal minimality: `tropicalVertices K` is contained in every tropical generating set `S`
of `K` (`tropConvexHull S = K`). -/
theorem tropicalVertices_subset_of_tropConvexHull_eq [Fintype ι] {K : Set (TropicalTorus ι)}
    (hK : K.Nonempty) (hmax : IsMaxTropConvex K) (hmin : IsMinTropConvex K)
    (hcomp : ∀ k : ι, IsCompact (TropicalTorus.liftZero k '' K))
    {S : Set (TropicalTorus ι)} (hSK : tropConvexHull S = K) :
    ((tropicalVertices K : Finset (TropicalTorus ι)) : Set (TropicalTorus ι)) ⊆ S := by
  classical
  by_cases hne : Nonempty ι
  · obtain ⟨k₀⟩ := hne
    rw [tropicalVertices_def]; split_ifs with hcond
    · have hcol := @colInf_gen_eq _ _ ⟨k₀⟩ _ _ hK hmax hmin ⟨k₀, hcomp k₀⟩
      change tropConvexHull ((Finset.univ.image fun k : ι ↦ TropicalTorus.mk
        fun i ↦ sInf ((fun x : TropicalTorus ι ↦ TropicalTorus.liftZero k x i) '' K)) :
        Set (TropicalTorus ι)) = K at hcol
      have hsub_K : S ⊆ K := (subset_tropConvexHull S).trans hSK.subset
      exact (filter_notMem_erase_eq_min_card _).2 S (by rw [hcol]; exact hsub_K)
        (by rw [hcol, hSK])
    · exact absurd ⟨hK, hmax, hmin, k₀, hcomp k₀⟩ hcond
    · exact absurd ⟨hK, hmax, hmin, k₀, hcomp k₀⟩ hcond
  · have : IsEmpty ι := not_nonempty_iff.mp hne
    have : Subsingleton (TropicalTorus ι) := TropicalTorus.subsingleton_of_subsingleton_index
    intro v _
    have hSne : S.Nonempty := by
      by_contra hSe; rw [Set.not_nonempty_iff_eq_empty.mp hSe] at hSK
      obtain ⟨x, hx⟩ := hK; rw [← hSK] at hx
      obtain ⟨T, hT, _, _, hTsub, _⟩ := mem_tropConvexHull_iff.mp hx
      obtain ⟨t, ht⟩ := hT; exact (hTsub ⟨t, ht⟩).1
    obtain ⟨s, hs⟩ := hSne; rwa [Subsingleton.elim v s]

end PolytropeVertices

/-! ### The Tropical Median Consensus Point -/

section TropicalMedian

variable {ι : Type*}

/-- The tropical median of a finite dataset `S` in `TropicalTorus ι`: the ordinary arithmetic mean
of the minimal tropical vertices of `fermatWeberSet S`. -/
noncomputable def tropicalMedian [Fintype ι] (S : Finset (TropicalTorus ι)) :
    TropicalTorus ι :=
  let V := tropicalVertices (fermatWeberSet S)
  ((V.card : ℝ)⁻¹) • ∑ v ∈ V, v

theorem tropicalMedian_def [Fintype ι] (S : Finset (TropicalTorus ι)) :
    tropicalMedian S =
      ((tropicalVertices (fermatWeberSet S)).card : ℝ)⁻¹ •
        ∑ v ∈ tropicalVertices (fermatWeberSet S), v := rfl

/-- The tropical median always lies in the Fermat–Weber set `fermatWeberSet S`. -/
theorem tropicalMedian_mem_fermatWeberSet [Fintype ι] (S : Finset (TropicalTorus ι)) :
    tropicalMedian S ∈ fermatWeberSet S := by
  by_cases hS : S.Nonempty
  · by_cases hne : Nonempty ι
    · obtain ⟨k⟩ := hne
      have hK_ne : (fermatWeberSet S).Nonempty := fermatWeberSet_nonempty S
      have hmax := isMaxTropConvex_fermatWeberSet S
      have hmin := isMinTropConvex_fermatWeberSet S
      have hcomp : ∀ j : ι, IsCompact (TropicalTorus.liftZero j '' fermatWeberSet S) := fun j ↦
        isCompact_liftZero_fermatWeberSet hS j
      let V := tropicalVertices (fermatWeberSet S)
      have hV_ne : V.Nonempty := tropicalVertices_nonempty hK_ne hmax hmin hcomp
      have hV_sub := tropicalVertices_subset hK_ne hmax hmin hcomp
      have hconv := convex_liftZero_fermatWeberSet S k
      have hsum_pos : (0 : ℝ) < ∑ _v ∈ V, (1 : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_one]
        exact Nat.cast_pos.mpr hV_ne.card_pos
      have hcm := hconv.centerMass_mem (fun _ _ ↦ zero_le_one) hsum_pos
        (fun v hv ↦ Set.mem_image_of_mem _ (hV_sub hv))
      have hcm_eq : V.centerMass (fun _ ↦ (1 : ℝ)) (fun v ↦ TropicalTorus.liftZero k v) =
          TropicalTorus.liftZero k (tropicalMedian S) := by
        rw [Finset.centerMass, tropicalMedian_def]
        simp only [Finset.sum_const, nsmul_eq_mul, mul_one, one_smul, map_smul, map_sum]
        rfl
      rw [hcm_eq] at hcm
      have hcm2 := ((TropicalTorus.liftZero_image_eq_iff k).mp hcm).2
      rwa [TropicalTorus.mk_liftZero] at hcm2
    · have : IsEmpty ι := not_nonempty_iff.mp hne
      have : Subsingleton (TropicalTorus ι) := TropicalTorus.subsingleton_of_subsingleton_index
      obtain ⟨x, hx⟩ := fermatWeberSet_nonempty S
      rwa [Subsingleton.elim (tropicalMedian S) x]
  · rw [Finset.not_nonempty_iff_eq_empty.mp hS, fermatWeberSet_empty]; exact Set.mem_univ _

/-- `tropicalMedian S` minimizes `fermatWeberScore S`: `fermatWeberScore S (tropicalMedian S) =
fermatWeberValue S`. -/
theorem fermatWeberScore_tropicalMedian [Fintype ι] (S : Finset (TropicalTorus ι)) :
    fermatWeberScore S (tropicalMedian S) = fermatWeberValue S :=
  mem_fermatWeberSet_iff.mp (tropicalMedian_mem_fermatWeberSet S)

/-- For every nonempty `S`, `tropicalMedian S` is a generalized Fermat–Weber centroid for
`tropicalAsymDist` on `S` (`ProbabilityTheory.IsGenCentroid`). -/
theorem isGenCentroid_tropicalMedian [Fintype ι] (S : Finset (TropicalTorus ι)) :
    ProbabilityTheory.IsGenCentroid tropicalAsymDist Set.univ S (tropicalMedian S) :=
  ⟨Set.mem_univ _, fun y _ ↦ by
    simpa only [ProbabilityTheory.genClusterLoss_apply, ← fermatWeberScore_apply] using
      (mem_fermatWeberSet_iff_forall_le.mp (tropicalMedian_mem_fermatWeberSet S)) y⟩

/-- For every nonempty `S`, `tropicalMedian S ∈ tropConvexHull (S : Set _)`. -/
theorem tropicalMedian_mem_tropConvexHull [Fintype ι] {S : Finset (TropicalTorus ι)}
    (hS : S.Nonempty) :
    tropicalMedian S ∈ tropConvexHull (S : Set (TropicalTorus ι)) :=
  fermatWeberSet_subset_tropConvexHull hS (tropicalMedian_mem_fermatWeberSet S)

end TropicalMedian

/-! ### Concrete Positive, Non-Singleton Polytrope, and Extreme-Point Witnesses on `Fin 3` -/

section Witnesses

private lemma fin3_mk_eq_coords' {x y : Fin 3 → ℝ} (h : TropicalTorus.mk x = TropicalTorus.mk y) :
    x 0 - y 0 = x 1 - y 1 ∧ x 1 - y 1 = x 2 - y 2 := by
  obtain ⟨d, hd⟩ := TropicalTorus.mk_eq_mk_iff.mp h; exact ⟨by rw [hd 0, hd 1], by rw [hd 1, hd 2]⟩

private lemma fin3_asymDist_eq_three {x y : Fin 3 → ℝ} (hxsum : x 0 + x 1 + x 2 = 1)
    (hysum : y 0 + y 1 + y 2 = 1) (hsup : ∀ i : Fin 3, x i - y i ≤ 1)
    (i₀ : Fin 3) (hi₀ : x i₀ - y i₀ = 1) :
    tropicalAsymDist (TropicalTorus.mk x) (TropicalTorus.mk y) = 3 := by
  rw [tropicalAsymDist_mk, rawTropicalAsymDist_of_nonempty]
  have hm : Finset.univ.sup' Finset.univ_nonempty (fun i : Fin 3 ↦ x i - y i) = 1 :=
    le_antisymm (Finset.sup'_le _ _ fun i _ ↦ hsup i)
      (hi₀.symm.trans_le (Finset.le_sup' (fun i : Fin 3 ↦ x i - y i) (Finset.mem_univ i₀)))
  simp only [Fin.sum_univ_three, Fintype.card_fin]
  rw [hm]; norm_num; linarith

/-- Concrete singleton Fermat–Weber witness on `Fin 3`: `{[1, 3, 0], [0, 3, 1]}` has unique
Fermat–Weber point `[0, 2, 0]` with value `2`, single tropical vertex `[0, 2, 0]`, and
`tropicalMedian = [0, 2, 0]`. -/
theorem exists_fermatWeber_singleton_witness :
    let v₁ : TropicalTorus (Fin 3) := TropicalTorus.mk ![1, 3, 0]
    let v₂ : TropicalTorus (Fin 3) := TropicalTorus.mk ![0, 3, 1]
    let c₁ : TropicalTorus (Fin 3) := TropicalTorus.mk ![0, 2, 0]
    ∃ S : Finset (TropicalTorus (Fin 3)), (S : Set (TropicalTorus (Fin 3))) = {v₁, v₂} ∧
      fermatWeberValue S = 2 ∧ fermatWeberSet S = {c₁} ∧
      tropicalVertices (fermatWeberSet S) = {c₁} ∧ tropicalMedian S = c₁ := by
  classical
  intro v₁ v₂ c₁
  let S : Finset (TropicalTorus (Fin 3)) := {v₁, v₂}
  have hS_coe : (S : Set (TropicalTorus (Fin 3))) = {v₁, v₂} := by simp [S]
  have hne12 : v₁ ≠ v₂ := fun h ↦ by have := (fin3_mk_eq_coords' h).1; norm_num at this
  have hscore_c1 : fermatWeberScore S c₁ = 2 := by
    rw [fermatWeberScore_apply, Finset.sum_pair hne12]
    change rawTropicalAsymDist ![1, 3, 0] ![0, 2, 0] +
        rawTropicalAsymDist ![0, 3, 1] ![0, 2, 0] = 2
    simp only [rawTropicalAsymDist_of_nonempty, Fin.sum_univ_three, Fintype.card_fin]
    have hm1 : Finset.univ.sup' Finset.univ_nonempty
        (fun i : Fin 3 ↦ (![1, 3, 0] : Fin 3 → ℝ) i - (![0, 2, 0] : Fin 3 → ℝ) i) = 1 :=
      le_antisymm (Finset.sup'_le _ _ fun i _ ↦ by fin_cases i <;> norm_num)
        ((by norm_num : (1 : ℝ) = (![1, 3, 0] : Fin 3 → ℝ) 0 - (![0, 2, 0] : Fin 3 → ℝ) 0).trans_le
          (Finset.le_sup' (fun i : Fin 3 ↦ (![1, 3, 0] : Fin 3 → ℝ) i -
            (![0, 2, 0] : Fin 3 → ℝ) i) (Finset.mem_univ (0 : Fin 3))))
    have hm2 : Finset.univ.sup' Finset.univ_nonempty
        (fun i : Fin 3 ↦ (![0, 3, 1] : Fin 3 → ℝ) i - (![0, 2, 0] : Fin 3 → ℝ) i) = 1 :=
      le_antisymm (Finset.sup'_le _ _ fun i _ ↦ by fin_cases i <;> norm_num)
        ((by norm_num : (1 : ℝ) = (![0, 3, 1] : Fin 3 → ℝ) 1 - (![0, 2, 0] : Fin 3 → ℝ) 1).trans_le
          (Finset.le_sup' (fun i : Fin 3 ↦ (![0, 3, 1] : Fin 3 → ℝ) i -
            (![0, 2, 0] : Fin 3 → ℝ) i) (Finset.mem_univ (1 : Fin 3))))
    rw [hm1, hm2]; norm_num
  have hscore_lb : ∀ x : TropicalTorus (Fin 3), 2 ≤ fermatWeberScore S x ∧
      (fermatWeberScore S x = 2 → x = c₁) := by
    intro x; obtain ⟨y, rfl⟩ := TropicalTorus.exists_mk x
    rw [fermatWeberScore_apply, Finset.sum_pair hne12, tropicalAsymDist_mk, tropicalAsymDist_mk,
      rawTropicalAsymDist_of_nonempty, rawTropicalAsymDist_of_nonempty]
    simp only [Fin.sum_univ_three, Fintype.card_fin]
    let m₁ := Finset.univ.sup' Finset.univ_nonempty
      (fun i : Fin 3 ↦ (![1, 3, 0] : Fin 3 → ℝ) i - y i)
    let m₂ := Finset.univ.sup' Finset.univ_nonempty
      (fun i : Fin 3 ↦ (![0, 3, 1] : Fin 3 → ℝ) i - y i)
    have h10 : 1 - y 0 ≤ m₁ := Finset.le_sup' (fun i : Fin 3 ↦ (![1, 3, 0] : Fin 3 → ℝ) i - y i)
      (Finset.mem_univ (0 : Fin 3))
    have h11 : 3 - y 1 ≤ m₁ := Finset.le_sup' (fun i : Fin 3 ↦ (![1, 3, 0] : Fin 3 → ℝ) i - y i)
      (Finset.mem_univ (1 : Fin 3))
    have h21 : 3 - y 1 ≤ m₂ := Finset.le_sup' (fun i : Fin 3 ↦ (![0, 3, 1] : Fin 3 → ℝ) i - y i)
      (Finset.mem_univ (1 : Fin 3))
    have h22 : 1 - y 2 ≤ m₂ := Finset.le_sup' (fun i : Fin 3 ↦ (![0, 3, 1] : Fin 3 → ℝ) i - y i)
      (Finset.mem_univ (2 : Fin 3))
    change 2 ≤ (y 0 - 1 + (y 1 - 3) + (y 2 - 0) + 3 * m₁) +
        (y 0 - 0 + (y 1 - 3) + (y 2 - 1) + 3 * m₂) ∧
      ((y 0 - 1 + (y 1 - 3) + (y 2 - 0) + 3 * m₁) +
        (y 0 - 0 + (y 1 - 3) + (y 2 - 1) + 3 * m₂) = 2 → TropicalTorus.mk y = c₁)
    refine ⟨by linarith, fun heq ↦ TropicalTorus.mk_eq_mk_iff.mpr ⟨y 0, fun i ↦ ?_⟩⟩
    have hy1 : y 1 - 2 = y 0 := by linarith
    have hy2 : y 2 - 0 = y 0 := by linarith
    fin_cases i
    · change y 0 - 0 = y 0; ring
    · exact hy1
    · exact hy2
  have hval : fermatWeberValue S = 2 :=
    le_antisymm (hscore_c1 ▸ fermatWeberValue_le_score S c₁)
      (le_csInf ⟨fermatWeberScore S c₁, c₁, rfl⟩ fun _ ⟨x, hx⟩ ↦ hx ▸ (hscore_lb x).1)
  have hset : fermatWeberSet S = {c₁} := by
    ext x; rw [mem_fermatWeberSet_iff, hval, Set.mem_singleton_iff]
    exact ⟨(hscore_lb x).2, fun hx ↦ hx ▸ hscore_c1⟩
  have hS_ne : S.Nonempty := ⟨v₁, Finset.mem_insert_self v₁ {v₂}⟩
  have hverts : tropicalVertices (fermatWeberSet S) = {c₁} := by
    have hsub := tropicalVertices_subset (fermatWeberSet_nonempty S)
      (isMaxTropConvex_fermatWeberSet S) (isMinTropConvex_fermatWeberSet S)
      (isCompact_liftZero_fermatWeberSet hS_ne)
    have hne := tropicalVertices_nonempty (fermatWeberSet_nonempty S)
      (isMaxTropConvex_fermatWeberSet S) (isMinTropConvex_fermatWeberSet S)
      (isCompact_liftZero_fermatWeberSet hS_ne)
    rw [hset] at hsub hne ⊢
    obtain ⟨v, hv⟩ := hne
    have hvc : v = c₁ := Set.mem_singleton_iff.mp (hsub hv)
    apply Finset.Subset.antisymm
    · intro w hw; rw [Finset.mem_singleton]; exact Set.mem_singleton_iff.mp (hsub hw)
    · rw [Finset.singleton_subset_iff]; exact hvc ▸ hv
  have hmed : tropicalMedian S = c₁ := by
    rw [tropicalMedian_def, hverts]; simp
  exact ⟨S, hS_coe, hval, hset, hverts, hmed⟩

/-- Concrete non-singleton polytrope witness on `Fin 3`: for the three basis points `e₀, e₁, e₂`,
`fermatWeberSet S = tropConvexHull S` has `3` tropical vertices (`e₀, e₁, e₂`), and
`tropicalMedian S = 0 ∈ fermatWeberSet S \ S`. -/
theorem exists_fermatWeber_hexagon_witness :
    let e₀ : TropicalTorus (Fin 3) := TropicalTorus.mk ![1, 0, 0]
    let e₁ : TropicalTorus (Fin 3) := TropicalTorus.mk ![0, 1, 0]
    let e₂ : TropicalTorus (Fin 3) := TropicalTorus.mk ![0, 0, 1]
    ∃ S : Finset (TropicalTorus (Fin 3)), (S : Set (TropicalTorus (Fin 3))) = {e₀, e₁, e₂} ∧
      fermatWeberValue S = 6 ∧ fermatWeberSet S = tropConvexHull (S : Set (TropicalTorus (Fin 3))) ∧
      tropicalVertices (fermatWeberSet S) = S ∧ (tropicalVertices (fermatWeberSet S)).card = 3 ∧
      tropicalMedian S = 0 ∧ (0 : TropicalTorus (Fin 3)) ∈ fermatWeberSet S ∧
      (0 : TropicalTorus (Fin 3)) ∉ (S : Set (TropicalTorus (Fin 3))) := by
  classical
  intro e₀ e₁ e₂
  let S : Finset (TropicalTorus (Fin 3)) := {e₀, e₁, e₂}
  have hS_coe : (S : Set (TropicalTorus (Fin 3))) = {e₀, e₁, e₂} := by simp [S]
  have hne01 : e₀ ≠ e₁ := fun h ↦ by have := (fin3_mk_eq_coords' h).1; norm_num at this
  have hne02 : e₀ ≠ e₂ := fun h ↦ by have := (fin3_mk_eq_coords' h).2; norm_num at this
  have hne12 : e₁ ≠ e₂ := fun h ↦ by have := (fin3_mk_eq_coords' h).2; norm_num at this
  have hsum_S : ∀ f : TropicalTorus (Fin 3) → ℝ,
      ∑ s ∈ S, f s = f e₀ + f e₁ + f e₂ := fun f ↦ by
    rw [show S = insert e₀ {e₁, e₂} from rfl,
      Finset.sum_insert (by simp [hne01, hne02]), Finset.sum_pair hne12]; ring
  have hscore_lb : ∀ x : TropicalTorus (Fin 3), 6 ≤ fermatWeberScore S x := by
    intro x; obtain ⟨y, rfl⟩ := TropicalTorus.exists_mk x
    rw [fermatWeberScore_apply, hsum_S, tropicalAsymDist_mk, tropicalAsymDist_mk,
      tropicalAsymDist_mk, rawTropicalAsymDist_of_nonempty, rawTropicalAsymDist_of_nonempty,
      rawTropicalAsymDist_of_nonempty]
    simp only [Fin.sum_univ_three, Fintype.card_fin]
    have h0 : 1 - y 0 ≤ Finset.univ.sup' Finset.univ_nonempty
        (fun i : Fin 3 ↦ (![1, 0, 0] : Fin 3 → ℝ) i - y i) :=
      Finset.le_sup' (fun i : Fin 3 ↦ (![1, 0, 0] : Fin 3 → ℝ) i - y i)
        (Finset.mem_univ (0 : Fin 3))
    have h1 : 1 - y 1 ≤ Finset.univ.sup' Finset.univ_nonempty
        (fun i : Fin 3 ↦ (![0, 1, 0] : Fin 3 → ℝ) i - y i) :=
      Finset.le_sup' (fun i : Fin 3 ↦ (![0, 1, 0] : Fin 3 → ℝ) i - y i)
        (Finset.mem_univ (1 : Fin 3))
    have h2 : 1 - y 2 ≤ Finset.univ.sup' Finset.univ_nonempty
        (fun i : Fin 3 ↦ (![0, 0, 1] : Fin 3 → ℝ) i - y i) :=
      Finset.le_sup' (fun i : Fin 3 ↦ (![0, 0, 1] : Fin 3 → ℝ) i - y i)
        (Finset.mem_univ (2 : Fin 3))
    have hv0 : (![1, 0, 0] : Fin 3 → ℝ) 0 = 1 := rfl
    have hv1 : (![1, 0, 0] : Fin 3 → ℝ) 1 = 0 := rfl
    have hv2 : (![1, 0, 0] : Fin 3 → ℝ) 2 = 0 := rfl
    have hw0 : (![0, 1, 0] : Fin 3 → ℝ) 0 = 0 := rfl
    have hw1 : (![0, 1, 0] : Fin 3 → ℝ) 1 = 1 := rfl
    have hw2 : (![0, 1, 0] : Fin 3 → ℝ) 2 = 0 := rfl
    have hz0 : (![0, 0, 1] : Fin 3 → ℝ) 0 = 0 := rfl
    have hz1 : (![0, 0, 1] : Fin 3 → ℝ) 1 = 0 := rfl
    have hz2 : (![0, 0, 1] : Fin 3 → ℝ) 2 = 1 := rfl
    change 6 ≤ _
    rw [hv0, hv1, hv2, hw0, hw1, hw2, hz0, hz1, hz2]
    norm_num
    linarith
  have hscore_0 : fermatWeberScore S 0 = 6 := by
    rw [fermatWeberScore_apply, hsum_S, show (0 : TropicalTorus (Fin 3)) = TropicalTorus.mk 0 from
      (map_zero TropicalTorus.mk).symm, tropicalAsymDist_mk, tropicalAsymDist_mk,
      tropicalAsymDist_mk, rawTropicalAsymDist_of_nonempty, rawTropicalAsymDist_of_nonempty,
      rawTropicalAsymDist_of_nonempty]
    simp only [Fin.sum_univ_three, Pi.zero_apply, sub_zero, Fintype.card_fin]
    have hm0 : Finset.univ.sup' Finset.univ_nonempty
        (fun i : Fin 3 ↦ (![1, 0, 0] : Fin 3 → ℝ) i) = 1 :=
      le_antisymm (Finset.sup'_le _ _ fun i _ ↦ by fin_cases i <;> norm_num)
        ((by norm_num : (1 : ℝ) = (![1, 0, 0] : Fin 3 → ℝ) 0).trans_le
          (Finset.le_sup' (fun i : Fin 3 ↦ (![1, 0, 0] : Fin 3 → ℝ) i)
            (Finset.mem_univ (0 : Fin 3))))
    have hm1 : Finset.univ.sup' Finset.univ_nonempty
        (fun i : Fin 3 ↦ (![0, 1, 0] : Fin 3 → ℝ) i) = 1 :=
      le_antisymm (Finset.sup'_le _ _ fun i _ ↦ by fin_cases i <;> norm_num)
        ((by norm_num : (1 : ℝ) = (![0, 1, 0] : Fin 3 → ℝ) 1).trans_le
          (Finset.le_sup' (fun i : Fin 3 ↦ (![0, 1, 0] : Fin 3 → ℝ) i)
            (Finset.mem_univ (1 : Fin 3))))
    have hm2 : Finset.univ.sup' Finset.univ_nonempty
        (fun i : Fin 3 ↦ (![0, 0, 1] : Fin 3 → ℝ) i) = 1 :=
      le_antisymm (Finset.sup'_le _ _ fun i _ ↦ by fin_cases i <;> norm_num)
        ((by norm_num : (1 : ℝ) = (![0, 0, 1] : Fin 3 → ℝ) 2).trans_le
          (Finset.le_sup' (fun i : Fin 3 ↦ (![0, 0, 1] : Fin 3 → ℝ) i)
            (Finset.mem_univ (2 : Fin 3))))
    rw [hm0, hm1, hm2]; norm_num
  have hval : fermatWeberValue S = 6 :=
    le_antisymm (hscore_0 ▸ fermatWeberValue_le_score S 0)
      (le_csInf ⟨fermatWeberScore S 0, 0, rfl⟩ fun _ ⟨x, hx⟩ ↦ hx ▸ hscore_lb x)
  have hbasis_score : ∀ v ∈ S, fermatWeberScore S v = 6 := by
    intro v hv
    have hd_e01 : tropicalAsymDist e₀ e₁ = 3 := fin3_asymDist_eq_three
      (by norm_num) (by norm_num) (fun i ↦ by fin_cases i <;> norm_num) 0 (by norm_num)
    have hd_e02 : tropicalAsymDist e₀ e₂ = 3 := fin3_asymDist_eq_three
      (by norm_num) (by norm_num) (fun i ↦ by fin_cases i <;> norm_num) 0 (by norm_num)
    have hd_e10 : tropicalAsymDist e₁ e₀ = 3 := fin3_asymDist_eq_three
      (by norm_num) (by norm_num) (fun i ↦ by fin_cases i <;> norm_num) 1 (by norm_num)
    have hd_e12 : tropicalAsymDist e₁ e₂ = 3 := fin3_asymDist_eq_three
      (by norm_num) (by norm_num) (fun i ↦ by fin_cases i <;> norm_num) 1 (by norm_num)
    have hd_e20 : tropicalAsymDist e₂ e₀ = 3 := fin3_asymDist_eq_three
      (by norm_num) (by norm_num) (fun i ↦ by fin_cases i <;> norm_num) 2 (by norm_num)
    have hd_e21 : tropicalAsymDist e₂ e₁ = 3 := fin3_asymDist_eq_three
      (by norm_num) (by norm_num) (fun i ↦ by fin_cases i <;> norm_num) 2 (by norm_num)
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl <;>
      rw [fermatWeberScore_apply, hsum_S, tropicalAsymDist_self]
    · linarith [hd_e10, hd_e20]
    · linarith [hd_e01, hd_e21]
    · linarith [hd_e02, hd_e12]
  have hS_ne : S.Nonempty := ⟨e₀, Finset.mem_insert_self e₀ {e₁, e₂}⟩
  have hS_sub : (S : Set (TropicalTorus (Fin 3))) ⊆ fermatWeberSet S := fun v hv ↦
    mem_fermatWeberSet_iff.mpr ((hbasis_score v (Finset.mem_coe.mp hv)).trans hval.symm)
  have hfw_eq : fermatWeberSet S = tropConvexHull (S : Set (TropicalTorus (Fin 3))) :=
    Set.Subset.antisymm (fermatWeberSet_subset_tropConvexHull hS_ne)
      (tropConvexHull_subset_of_isMaxTropConvex hS_sub (isMaxTropConvex_fermatWeberSet S))
  have hnot0 : e₀ ∉ tropConvexHull ((S.erase e₀ : Finset _) : Set _) := by
    intro hm
    obtain ⟨T, hT, rep, c, hrep, heq⟩ := mem_tropConvexHull_iff.mp hm
    have hle_coord : ∀ t : T, rep t 0 ≤ rep t 1 ∨ rep t 0 ≤ rep t 2 := fun t ↦ by
      have htS : t.val ∈ S.erase e₀ := Finset.mem_coe.mp (hrep t).1
      have hne0 : t.val ≠ e₀ := (Finset.mem_erase.mp htS).1
      rcases (by simpa [S] using (Finset.mem_erase.mp htS).2 :
          t.val = e₀ ∨ t.val = e₁ ∨ t.val = e₂) with h | h | h
      · exact absurd h hne0
      · have hc := fin3_mk_eq_coords' ((hrep t).2.trans h)
        norm_num at hc; exact Or.inl (by linarith)
      · have hc := fin3_mk_eq_coords' ((hrep t).2.trans h)
        norm_num at hc; exact Or.inr (by linarith)
    let hneT := Finset.univ_nonempty_iff.mpr hT.to_subtype
    let s0 := Finset.univ.sup' hneT (fun t : T ↦ rep t 0 + c t)
    let s1 := Finset.univ.sup' hneT (fun t : T ↦ rep t 1 + c t)
    let s2 := Finset.univ.sup' hneT (fun t : T ↦ rep t 2 + c t)
    have hsup_le : s0 ≤ max s1 s2 :=
      Finset.sup'_le _ _ fun t ht ↦ (hle_coord t).elim
        (fun h ↦ le_max_of_le_left
          ((by linarith : rep t 0 + c t ≤ rep t 1 + c t).trans
            (Finset.le_sup' (fun u : T ↦ rep u 1 + c u) ht)))
        (fun h ↦ le_max_of_le_right
          ((by linarith : rep t 0 + c t ≤ rep t 2 + c t).trans
            (Finset.le_sup' (fun u : T ↦ rep u 2 + c u) ht)))
    have hc := fin3_mk_eq_coords' heq
    change (1 - s0 = 0 - s1) ∧ (0 - s1 = 0 - s2) at hc
    rcases le_max_iff.mp hsup_le with h | h <;> linarith [hc.1, hc.2]
  have hnot1 : e₁ ∉ tropConvexHull ((S.erase e₁ : Finset _) : Set _) := by
    intro hm
    obtain ⟨T, hT, rep, c, hrep, heq⟩ := mem_tropConvexHull_iff.mp hm
    have hle_coord : ∀ t : T, rep t 1 ≤ rep t 0 ∨ rep t 1 ≤ rep t 2 := fun t ↦ by
      have htS : t.val ∈ S.erase e₁ := Finset.mem_coe.mp (hrep t).1
      have hne1 : t.val ≠ e₁ := (Finset.mem_erase.mp htS).1
      rcases (by simpa [S] using (Finset.mem_erase.mp htS).2 :
          t.val = e₀ ∨ t.val = e₁ ∨ t.val = e₂) with h | h | h
      · have hc := fin3_mk_eq_coords' ((hrep t).2.trans h)
        norm_num at hc; exact Or.inl (by linarith)
      · exact absurd h hne1
      · have hc := fin3_mk_eq_coords' ((hrep t).2.trans h)
        norm_num at hc; exact Or.inr (by linarith)
    let hneT := Finset.univ_nonempty_iff.mpr hT.to_subtype
    let s0 := Finset.univ.sup' hneT (fun t : T ↦ rep t 0 + c t)
    let s1 := Finset.univ.sup' hneT (fun t : T ↦ rep t 1 + c t)
    let s2 := Finset.univ.sup' hneT (fun t : T ↦ rep t 2 + c t)
    have hsup_le : s1 ≤ max s0 s2 :=
      Finset.sup'_le _ _ fun t ht ↦ (hle_coord t).elim
        (fun h ↦ le_max_of_le_left
          ((by linarith : rep t 1 + c t ≤ rep t 0 + c t).trans
            (Finset.le_sup' (fun u : T ↦ rep u 0 + c u) ht)))
        (fun h ↦ le_max_of_le_right
          ((by linarith : rep t 1 + c t ≤ rep t 2 + c t).trans
            (Finset.le_sup' (fun u : T ↦ rep u 2 + c u) ht)))
    have hc := fin3_mk_eq_coords' heq
    change (0 - s0 = 1 - s1) ∧ (1 - s1 = 0 - s2) at hc
    rcases le_max_iff.mp hsup_le with h | h <;> linarith [hc.1, hc.2]
  have hnot2 : e₂ ∉ tropConvexHull ((S.erase e₂ : Finset _) : Set _) := by
    intro hm
    obtain ⟨T, hT, rep, c, hrep, heq⟩ := mem_tropConvexHull_iff.mp hm
    have hle_coord : ∀ t : T, rep t 2 ≤ rep t 0 ∨ rep t 2 ≤ rep t 1 := fun t ↦ by
      have htS : t.val ∈ S.erase e₂ := Finset.mem_coe.mp (hrep t).1
      have hne2 : t.val ≠ e₂ := (Finset.mem_erase.mp htS).1
      rcases (by simpa [S] using (Finset.mem_erase.mp htS).2 :
          t.val = e₀ ∨ t.val = e₁ ∨ t.val = e₂) with h | h | h
      · have hc := fin3_mk_eq_coords' ((hrep t).2.trans h)
        norm_num at hc; exact Or.inl (by linarith)
      · have hc := fin3_mk_eq_coords' ((hrep t).2.trans h)
        norm_num at hc; exact Or.inr (by linarith)
      · exact absurd h hne2
    let hneT := Finset.univ_nonempty_iff.mpr hT.to_subtype
    let s0 := Finset.univ.sup' hneT (fun t : T ↦ rep t 0 + c t)
    let s1 := Finset.univ.sup' hneT (fun t : T ↦ rep t 1 + c t)
    let s2 := Finset.univ.sup' hneT (fun t : T ↦ rep t 2 + c t)
    have hsup_le : s2 ≤ max s0 s1 :=
      Finset.sup'_le _ _ fun t ht ↦ (hle_coord t).elim
        (fun h ↦ le_max_of_le_left
          ((by linarith : rep t 2 + c t ≤ rep t 0 + c t).trans
            (Finset.le_sup' (fun u : T ↦ rep u 0 + c u) ht)))
        (fun h ↦ le_max_of_le_right
          ((by linarith : rep t 2 + c t ≤ rep t 1 + c t).trans
            (Finset.le_sup' (fun u : T ↦ rep u 1 + c u) ht)))
    have hc := fin3_mk_eq_coords' heq
    change (0 - s0 = 0 - s1) ∧ (0 - s1 = 1 - s2) at hc
    rcases le_max_iff.mp hsup_le with h | h <;> linarith [hc.1, hc.2]
  have hverts_sub : (tropicalVertices (fermatWeberSet S) : Set (TropicalTorus (Fin 3))) ⊆
      (S : Set (TropicalTorus (Fin 3))) :=
    tropicalVertices_subset_of_tropConvexHull_eq (fermatWeberSet_nonempty S)
      (isMaxTropConvex_fermatWeberSet S) (isMinTropConvex_fermatWeberSet S)
      (isCompact_liftZero_fermatWeberSet hS_ne) hfw_eq.symm
  have hS_sub_verts : S ⊆ tropicalVertices (fermatWeberSet S) := by
    intro v hvS
    by_contra hvnot
    have hsub_erase : (tropicalVertices (fermatWeberSet S) : Set (TropicalTorus (Fin 3))) ⊆
        ((S.erase v : Finset _) : Set (TropicalTorus (Fin 3))) := fun w hw ↦
      Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨fun hweq ↦ hvnot (hweq ▸ Finset.mem_coe.mp hw),
        Finset.mem_coe.mp (hverts_sub hw)⟩)
    have hv_hull := tropConvexHull_tropicalVertices (fermatWeberSet_nonempty S)
      (isMaxTropConvex_fermatWeberSet S) (isMinTropConvex_fermatWeberSet S)
      (isCompact_liftZero_fermatWeberSet hS_ne)
    have hv_in_hull : v ∈ tropConvexHull
        ((tropicalVertices (fermatWeberSet S) : Finset _) : Set _) := by
      rw [hv_hull]; exact hS_sub (Finset.mem_coe.mpr hvS)
    have hv_in_erase : v ∈ tropConvexHull ((S.erase v : Finset _) : Set _) :=
      tropConvexHull_mono hsub_erase hv_in_hull
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hvS
    rcases hvS with rfl | rfl | rfl
    · exact hnot0 hv_in_erase
    · exact hnot1 hv_in_erase
    · exact hnot2 hv_in_erase
  have hverts_eq : tropicalVertices (fermatWeberSet S) = S :=
    Finset.Subset.antisymm (fun v hv ↦ Finset.mem_coe.mp (hverts_sub hv)) hS_sub_verts
  have hcard : (tropicalVertices (fermatWeberSet S)).card = 3 := by
    rw [hverts_eq, show S = insert e₀ {e₁, e₂} from rfl,
      Finset.card_insert_of_notMem (by simp [hne01, hne02]), Finset.card_pair hne12]
  have hmed : tropicalMedian S = 0 := by
    have hcard_inv : ((S.card : ℝ)⁻¹) = (3 : ℝ)⁻¹ := by
      rw [show S = insert e₀ {e₁, e₂} from rfl,
        Finset.card_insert_of_notMem (by simp [hne01, hne02]), Finset.card_pair hne12]
      norm_num
    rw [tropicalMedian_def, hverts_eq, hcard_inv, show S = insert e₀ {e₁, e₂} from rfl,
      Finset.sum_insert (by simp [hne01, hne02]), Finset.sum_pair hne12]
    dsimp only [e₀, e₁, e₂]
    rw [← map_add, ← map_add, ← map_smul, show ((3 : ℝ)⁻¹ •
        ((![1, 0, 0] : Fin 3 → ℝ) + (![0, 1, 0] + ![0, 0, 1]))) =
        fun _ : Fin 3 ↦ (3 : ℝ)⁻¹ from by ext i; fin_cases i <;> norm_num,
      TropicalTorus.mk_const]
  have h0_mem : (0 : TropicalTorus (Fin 3)) ∈ fermatWeberSet S :=
    mem_fermatWeberSet_iff.mpr (hscore_0.trans hval.symm)
  have h0_not : (0 : TropicalTorus (Fin 3)) ∉ (S : Set (TropicalTorus (Fin 3))) := by
    simp only [S, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton]
    rw [show (0 : TropicalTorus (Fin 3)) = TropicalTorus.mk 0 from (map_zero TropicalTorus.mk).symm]
    rintro (h | h | h)
    · have := (fin3_mk_eq_coords' h).1; norm_num at this
    · have := (fin3_mk_eq_coords' h).1; norm_num at this
    · have := (fin3_mk_eq_coords' h).2; norm_num at this
  exact ⟨S, hS_coe, hval, hfw_eq, hverts_eq, hcard, hmed, h0_mem, h0_not⟩

end Witnesses

end Tropical

end
