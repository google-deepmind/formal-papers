module

public import PaperLib.Topology.Dimension.CoveringDimension
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Manifold.ChartedSpace

import PaperLib.Topology.Dimension.EuclideanDimension
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Compactness.Paracompact
import Mathlib.Topology.Metrizable.Urysohn

/-!
# Nowhere-Dense Subsets of Euclidean Spaces and Topological Manifolds
Hurewicz–Wallman characterization of closed subsets of covering dimension strictly less than $m$ in
$\mathbb{R}^m$ and in second-countable Hausdorff topological $m$-manifolds:
1. **Cubical hole-punching**: coordinate boxes `euclideanBox` and `euclideanOpenBox`, boundary
   `boxBoundary`, asymmetric $L^\infty$ gauge `boxGauge`, radial hole-punching retraction
   `boxHolePunch`, and uniform grid corners `cubicalGridLower` and `cubicalGridUpper`.
2. **Euclidean nowhere-dense dimension theorem**: empty-interior necessity on subsets and countable
   closed unions via Baire category, compactness and $\dim_{< m + 1}$ of `boxBoundary`, continuity
   and retraction of `boxHolePunch`, and `HasCoveringDimLT F m ↔ interior F = ∅` for closed subsets.
3. **Topological manifolds**: partial homeomorphism restrictions
   `OpenPartialHomeomorph.restrictPreimageHomeomorph`, empty-interior and compact subset dimension
   bounds on Hausdorff $m$-manifolds, and normality, $\dim M = m$, and the closed nowhere-dense
   equivalence on second-countable Hausdorff $m$-manifolds.

## Main declarations
- `euclideanBox`, `euclideanOpenBox`, `boxBoundary`, `boxGauge`, `boxHolePunch`, `cubicalGridLower`,
  `cubicalGridUpper`, `isCompact_boxBoundary`, `hasCoveringDimLT_boxBoundary`,
  `continuousOn_boxHolePunch`, `boxHolePunch_eq_self_of_notMem_openBox`,
  `boxHolePunch_mem_boxBoundary`.
- `interior_eq_empty_of_hasCoveringDimLT`, `interior_iUnion_eq_empty_of_isClosed_hasCoveringDimLT`,
  `IsClosed.hasCoveringDimLT_iff_interior_eq_empty`,
  `IsCompact.hasCoveringDimLT_iff_interior_eq_empty`.
- `OpenPartialHomeomorph.restrictPreimageHomeomorph`, `ChartedSpace.normalSpace`,
  `ChartedSpace.interior_eq_empty_of_hasCoveringDimLT`, `ChartedSpace.hasCoveringDimLE`,
  `ChartedSpace.interior_iUnion_eq_empty_of_isCompact_hasCoveringDimLT`,
  `ChartedSpace.hasCoveringDimLE_of_isCompact`, `ChartedSpace.coveringDim_eq`,
  `ChartedSpace.hasCoveringDimLT_of_isCompact_of_interior_eq_empty`,
  `ChartedSpace.hasCoveringDimLT_iff_interior_eq_empty_of_isClosed`,
  `ChartedSpace.hasCoveringDimLT_compl_of_isOpen_dense`.
-/

@[expose] public section

open Function Set Filter Metric Topology TopologicalSpace

section PrivateHelpers
private lemma hasCoveringDimLT_of_finite_isClosed_subset_cover {X α : Type*} [TopologicalSpace X]
    [Finite α] {S : Set X} {C : α → Set X} (hC_closed : ∀ i, IsClosed (C i)) (hCS : ∀ i, C i ⊆ S)
    (hcov : S ⊆ ⋃ i, C i) {k : ℕ} (hdim : ∀ i, HasCoveringDimLT (C i) k) :
    HasCoveringDimLT S k :=
  hasCoveringDimLT_of_finite_closed_cover (F := fun i ↦ (Subtype.val : S → X) ⁻¹' C i)
    (fun i ↦ (hC_closed i).preimage continuous_subtypeVal) (eq_univ_of_forall fun x ↦ by
      obtain ⟨i, hxi⟩ := mem_iUnion.mp (hcov x.property); exact mem_iUnion.mpr ⟨i, hxi⟩)
    fun i ↦ ((Set.subtypePreimageHomeomorph (hCS i)).hasCoveringDimLT k).mpr (hdim i)
end PrivateHelpers

section CoordinateBoxes
variable {n : ℕ}
/-- Closed coordinate box $[a, b] = \prod_{i=0}^{n-1} [a_i, b_i]$ in `EuclideanSpace ℝ (Fin n)`. -/
def euclideanBox (a b : EuclideanSpace ℝ (Fin n)) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | ∀ i, x i ∈ Icc (a i) (b i)}

/-- Definitional formula for `euclideanBox`. -/
theorem euclideanBox_def (a b : EuclideanSpace ℝ (Fin n)) :
    euclideanBox a b = {x | ∀ i, x i ∈ Icc (a i) (b i)} := rfl

/-- Membership characterization of `euclideanBox`. -/
@[simp, grind =] theorem mem_euclideanBox_iff {a b x : EuclideanSpace ℝ (Fin n)} :
    x ∈ euclideanBox a b ↔ ∀ i, x i ∈ Icc (a i) (b i) := Iff.rfl

/-- Open coordinate box $\prod_{i=0}^{n-1} (a_i, b_i)$ in `EuclideanSpace ℝ (Fin n)`. -/
def euclideanOpenBox (a b : EuclideanSpace ℝ (Fin n)) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | ∀ i, x i ∈ Ioo (a i) (b i)}

/-- Definitional formula for `euclideanOpenBox`. -/
theorem euclideanOpenBox_def (a b : EuclideanSpace ℝ (Fin n)) :
    euclideanOpenBox a b = {x | ∀ i, x i ∈ Ioo (a i) (b i)} := rfl

/-- Membership characterization of `euclideanOpenBox`. -/
@[simp, grind =] theorem mem_euclideanOpenBox_iff {a b x : EuclideanSpace ℝ (Fin n)} :
    x ∈ euclideanOpenBox a b ↔ ∀ i, x i ∈ Ioo (a i) (b i) := Iff.rfl

/-- Coordinate box boundary $[a, b] \setminus \prod_i (a_i, b_i)$ in `EuclideanSpace ℝ (Fin n)`. -/
def boxBoundary (a b : EuclideanSpace ℝ (Fin n)) : Set (EuclideanSpace ℝ (Fin n)) :=
  euclideanBox a b \ euclideanOpenBox a b

/-- Definitional formula for `boxBoundary`. -/
theorem boxBoundary_def (a b : EuclideanSpace ℝ (Fin n)) :
    boxBoundary a b = euclideanBox a b \ euclideanOpenBox a b := rfl

/-- Membership characterization of `boxBoundary`. -/
@[simp, grind =] theorem mem_boxBoundary_iff {a b x : EuclideanSpace ℝ (Fin n)} :
    x ∈ boxBoundary a b ↔ x ∈ euclideanBox a b ∧ x ∉ euclideanOpenBox a b := Iff.rfl

private lemma dist_le_of_mem_euclideanBox {a b x y : EuclideanSpace ℝ (Fin n)} {δ : ℝ} (hδ : 0 ≤ δ)
    (hab : ∀ i, b i - a i ≤ δ) (hx : x ∈ euclideanBox a b) (hy : y ∈ euclideanBox a b) :
    dist x y ≤ ((n : ℝ) + 1) * δ := by
  rw [EuclideanSpace.dist_eq, Real.sqrt_le_iff]
  refine ⟨by positivity, (show ∑ i : Fin n, dist (x.ofLp i) (y.ofLp i) ^ 2 ≤ (n : ℝ) * δ ^ 2 by
    simpa using Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦
      pow_le_pow_left₀ dist_nonneg (show dist (x.ofLp i) (y.ofLp i) ≤ δ by
        rw [Real.dist_eq, abs_le]; exact ⟨by linarith [(hx i).1, (hy i).2, hab i],
          by linarith [(hx i).2, (hy i).1, hab i]⟩) 2).trans
    (by nlinarith [sq_nonneg δ, show (0 : ℝ) ≤ n by positivity])⟩

/-- Every closed coordinate box `euclideanBox a b` is closed in `EuclideanSpace ℝ (Fin n)`. -/
theorem isClosed_euclideanBox (a b : EuclideanSpace ℝ (Fin n)) : IsClosed (euclideanBox a b) :=
  (show euclideanBox a b = ⋂ i, (fun x : EuclideanSpace ℝ (Fin n) ↦ x i) ⁻¹' Icc (a i) (b i) by
    ext; simp) ▸ isClosed_iInter fun i ↦ isClosed_Icc.preimage (PiLp.continuous_apply 2 _ i)

/-- Every closed coordinate box `euclideanBox a b` is compact in `EuclideanSpace ℝ (Fin n)`. -/
theorem isCompact_euclideanBox (a b : EuclideanSpace ℝ (Fin n)) : IsCompact (euclideanBox a b) := by
  have heq : euclideanBox a b = (EuclideanSpace.equiv (Fin n) ℝ).symm ''
      (univ.pi fun i : Fin n ↦ Icc (a i) (b i)) := by
    ext x; simp only [mem_euclideanBox_iff, mem_image, mem_univ_pi]
    exact ⟨fun hx ↦ ⟨x.ofLp, hx, rfl⟩, fun ⟨y, hy, hxy⟩ ↦ hxy ▸ hy⟩
  exact heq ▸ (isCompact_univ_pi fun _ ↦ isCompact_Icc).image
    (EuclideanSpace.equiv (Fin n) ℝ).symm.continuous

/-- Every open coordinate box `euclideanOpenBox a b` is open in `EuclideanSpace ℝ (Fin n)`. -/
theorem isOpen_euclideanOpenBox (a b : EuclideanSpace ℝ (Fin n)) :
    IsOpen (euclideanOpenBox a b) :=
  (show euclideanOpenBox a b = ⋂ i, (fun x : EuclideanSpace ℝ (Fin n) ↦ x i) ⁻¹' Ioo (a i) (b i) by
    ext; simp) ▸ isOpen_iInter_of_finite fun i ↦ isOpen_Ioo.preimage (PiLp.continuous_apply 2 _ i)

/-- The open coordinate box is contained in the closed coordinate box. -/
theorem euclideanOpenBox_subset_euclideanBox (a b : EuclideanSpace ℝ (Fin n)) :
    euclideanOpenBox a b ⊆ euclideanBox a b := fun _ hx i ↦ Ioo_subset_Icc_self (hx i)

/-- Every coordinate box `euclideanBox a b` in `EuclideanSpace ℝ (Fin n)` has $\dim \le n$. -/
theorem hasCoveringDimLE_euclideanBox (a b : EuclideanSpace ℝ (Fin n)) :
    HasCoveringDimLE (euclideanBox a b) n := hasCoveringDimLE_euclidean_box n a.ofLp b.ofLp

/-- Every coordinate box boundary `boxBoundary a b` is closed in `EuclideanSpace ℝ (Fin n)`. -/
theorem isClosed_boxBoundary (a b : EuclideanSpace ℝ (Fin n)) : IsClosed (boxBoundary a b) :=
  (isClosed_euclideanBox a b).sdiff (isOpen_euclideanOpenBox a b)

/-- Every coordinate box boundary `boxBoundary a b` is compact in `EuclideanSpace ℝ (Fin n)`. -/
theorem isCompact_boxBoundary (a b : EuclideanSpace ℝ (Fin n)) : IsCompact (boxBoundary a b) :=
  (isCompact_euclideanBox a b).diff (isOpen_euclideanOpenBox a b)

/-- Every coordinate box boundary `boxBoundary a b` in `EuclideanSpace ℝ (Fin n)` satisfies
`HasCoveringDimLT (boxBoundary a b) n` (in particular, $\dim_{< m + 1}$ on $\mathbb{R}^{m+1}$). -/
theorem hasCoveringDimLT_boxBoundary (a b : EuclideanSpace ℝ (Fin n)) :
    HasCoveringDimLT (boxBoundary a b) n := by
  rcases n with _ | m
  · have : IsEmpty (boxBoundary a b) := ⟨fun ⟨x, hx⟩ ↦ hx.2 fun i ↦ i.elim0⟩
    exact hasCoveringDimLT_of_isEmpty _ 0
  · by_cases hab : ∀ i : Fin (m + 1), a i ≤ b i
    · let Face : Fin (m + 1) × Bool → Set (EuclideanSpace ℝ (Fin (m + 1))) := fun q ↦
        {x ∈ euclideanBox a b | x q.1 = cond q.2 (b q.1) (a q.1)}
      have hFc : ∀ q, IsClosed (Face q) := fun q ↦ (isClosed_euclideanBox a b).inter
        (isClosed_eq (PiLp.continuous_apply 2 _ q.1) continuous_const)
      have hFs : ∀ q, Face q ⊆ boxBoundary a b := fun ⟨i, s⟩ x ⟨hx_box, hxi⟩ ↦
        ⟨hx_box, fun hx_open ↦ by have hi := hx_open i; cases s <;> simp [hxi] at hi⟩
      refine hasCoveringDimLT_of_finite_isClosed_subset_cover hFc hFs (fun x ⟨hx_b, hx_no⟩ ↦ ?_)
        fun ⟨i, s⟩ ↦ ?_
      · simp only [mem_euclideanOpenBox_iff, not_forall] at hx_no; obtain ⟨i, hi⟩ := hx_no
        exact (eq_or_lt_of_le (hx_b i).1).elim (fun hxa ↦ mem_iUnion.mpr ⟨(i, false), hx_b,
          hxa.symm⟩) fun hax ↦ mem_iUnion.mpr ⟨(i, true), hx_b,
            le_antisymm (hx_b i).2 (not_lt.mp fun hxb ↦ hi ⟨hax, hxb⟩)⟩
      · have : CompactSpace (Face (i, s)) := isCompact_iff_compactSpace.mp
          ((isCompact_boxBoundary a b).of_isClosed_subset (hFc (i, s)) (hFs (i, s)))
        let g : Face (i, s) → univ.pi fun j : Fin m ↦ Icc (a (i.succAbove j)) (b (i.succAbove j)) :=
          fun x ↦ ⟨fun j ↦ x.val (i.succAbove j), fun j _ ↦ x.property.1 (i.succAbove j)⟩
        have hg_cont : Continuous g := (continuous_pi fun j ↦
          (PiLp.continuous_apply 2 (fun _ : Fin (m + 1) ↦ ℝ) (i.succAbove j)).comp
            continuous_subtypeVal).subtype_mk _
        have hg_inj : Function.Injective g := fun x₁ x₂ h ↦ Subtype.ext <| PiLp.ext fun k ↦
          if hki : k = i then hki ▸ x₁.property.2.trans x₂.property.2.symm else
            let ⟨j, hj⟩ := Fin.exists_succAbove_eq hki; hj ▸ congr_fun (congr_arg Subtype.val h) j
        exact (hg_cont.isClosedEmbedding hg_inj).hasCoveringDimLE (hasCoveringDimLE_pi_Icc m _ _)
    · push Not at hab; obtain ⟨i₀, hi₀⟩ := hab
      have : IsEmpty (boxBoundary a b) :=
        ⟨fun ⟨x, hx, _⟩ ↦ not_le_of_gt hi₀ ((hx i₀).1.trans (hx i₀).2)⟩
      exact hasCoveringDimLT_of_isEmpty _ (m + 1)
end CoordinateBoxes

section HolePunchingAndGrid
variable {m : ℕ}
/-- Asymmetric $L^\infty$ box gauge $\mu_{a, b, p}$ on `EuclideanSpace ℝ (Fin (m + 1))`. -/
noncomputable def boxGauge (a b p x : EuclideanSpace ℝ (Fin (m + 1))) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun i ↦
    max ((x i - p i) / (b i - p i)) ((p i - x i) / (p i - a i))

/-- Definitional formula for `boxGauge`. -/
theorem boxGauge_def (a b p x : EuclideanSpace ℝ (Fin (m + 1))) :
    boxGauge a b p x = Finset.univ.sup' Finset.univ_nonempty fun i ↦
      max ((x i - p i) / (b i - p i)) ((p i - x i) / (p i - a i)) := rfl

/-- At the center `p`, `boxGauge a b p p` vanishes. -/
@[simp, grind =] theorem boxGauge_self (a b p : EuclideanSpace ℝ (Fin (m + 1))) :
    boxGauge a b p p = 0 := by simp [boxGauge]

/-- Radial hole-punching map $\pi_{a, b, p}$ on `EuclideanSpace ℝ (Fin (m + 1))`. -/
noncomputable def boxHolePunch (a b p x : EuclideanSpace ℝ (Fin (m + 1))) :
    EuclideanSpace ℝ (Fin (m + 1)) :=
  @ite _ (x = p) (Classical.propDecidable _) p
    (WithLp.toLp 2 fun i ↦ p i + (min (boxGauge a b p x) 1)⁻¹ * (x i - p i))

/-- Definitional formula for `boxHolePunch`. -/
theorem boxHolePunch_def (a b p x : EuclideanSpace ℝ (Fin (m + 1))) : boxHolePunch a b p x =
    @ite _ (x = p) (Classical.propDecidable _) p
      (WithLp.toLp 2 fun i ↦ p i + (min (boxGauge a b p x) 1)⁻¹ * (x i - p i)) := rfl

/-- At the center `p`, `boxHolePunch a b p` fixes `p`. -/
@[simp, grind =] theorem boxHolePunch_self (a b p : EuclideanSpace ℝ (Fin (m + 1))) :
    boxHolePunch a b p p = p := by simp [boxHolePunch]

/-- Formula for `boxHolePunch a b p x` when $x \neq p$. -/
theorem boxHolePunch_of_ne {a b p x : EuclideanSpace ℝ (Fin (m + 1))} (hx : x ≠ p) :
    boxHolePunch a b p x = WithLp.toLp 2 fun i ↦ p i + (min (boxGauge a b p x) 1)⁻¹ * (x i - p i) :=
  by simp [boxHolePunch, hx]

/-- Coordinate evaluation of `boxHolePunch a b p x` when $x \neq p$. -/
theorem boxHolePunch_apply_of_ne {a b p x : EuclideanSpace ℝ (Fin (m + 1))} (hx : x ≠ p)
    (i : Fin (m + 1)) : boxHolePunch a b p x i = p i + (min (boxGauge a b p x) 1)⁻¹ * (x i - p i) :=
  by rw [boxHolePunch_of_ne hx]

/-- Lower corner $a^{(\alpha)}_i = -R + \alpha_i \delta$ of the uniform cubical grid cell. -/
noncomputable def cubicalGridLower {N : ℕ} (R δ : ℝ) (α : Fin (m + 1) → Fin N) :
    EuclideanSpace ℝ (Fin (m + 1)) := WithLp.toLp 2 fun i ↦ -R + ((α i : ℕ) : ℝ) * δ

/-- Definitional formula for `cubicalGridLower`. -/
theorem cubicalGridLower_def {N : ℕ} (R δ : ℝ) (α : Fin (m + 1) → Fin N) :
    cubicalGridLower R δ α = WithLp.toLp 2 fun i ↦ -R + ((α i : ℕ) : ℝ) * δ := rfl

/-- Coordinate evaluation of `cubicalGridLower`. -/
@[simp, grind =] theorem cubicalGridLower_apply {N : ℕ} (R δ : ℝ) (α : Fin (m + 1) → Fin N)
    (i : Fin (m + 1)) : cubicalGridLower R δ α i = -R + ((α i : ℕ) : ℝ) * δ := rfl

/-- Upper corner $b^{(\alpha)}_i = -R + (\alpha_i + 1)\delta$ of the uniform cubical grid cell. -/
noncomputable def cubicalGridUpper {N : ℕ} (R δ : ℝ) (α : Fin (m + 1) → Fin N) :
    EuclideanSpace ℝ (Fin (m + 1)) := WithLp.toLp 2 fun i ↦ -R + (((α i : ℕ) : ℝ) + 1) * δ

/-- Definitional formula for `cubicalGridUpper`. -/
theorem cubicalGridUpper_def {N : ℕ} (R δ : ℝ) (α : Fin (m + 1) → Fin N) :
    cubicalGridUpper R δ α = WithLp.toLp 2 fun i ↦ -R + (((α i : ℕ) : ℝ) + 1) * δ := rfl

/-- Coordinate evaluation of `cubicalGridUpper`. -/
@[simp, grind =] theorem cubicalGridUpper_apply {N : ℕ} (R δ : ℝ) (α : Fin (m + 1) → Fin N)
    (i : Fin (m + 1)) : cubicalGridUpper R δ α i = -R + (((α i : ℕ) : ℝ) + 1) * δ := rfl

/-- The asymmetric box gauge `boxGauge a b p` is continuous on `EuclideanSpace ℝ (Fin (m + 1))`. -/
theorem continuous_boxGauge (a b p : EuclideanSpace ℝ (Fin (m + 1))) :
    Continuous (boxGauge a b p) := by
  have heq : boxGauge a b p = Finset.univ.sup' (Finset.univ_nonempty (α := Fin (m + 1)))
      fun i x ↦ max ((x i - p i) / (b i - p i)) ((p i - x i) / (p i - a i)) := by
    ext x; simp [boxGauge_def]
  exact heq ▸ Continuous.finset_sup' _ fun i _ ↦ Continuous.max
    (((PiLp.continuous_apply 2 _ i).sub continuous_const).div_const _)
    ((continuous_const.sub (PiLp.continuous_apply 2 _ i)).div_const _)

/-- For $p \in \prod_i (a_i, b_i)$ and $x \neq p$, the box gauge $\mu_{a, b, p}(x)$ is positive. -/
theorem boxGauge_pos_of_ne {a b p x : EuclideanSpace ℝ (Fin (m + 1))}
    (hp : p ∈ euclideanOpenBox a b) (hx : x ≠ p) : 0 < boxGauge a b p x := by
  have ⟨i, hne⟩ : ∃ i : Fin (m + 1), x i ≠ p i := by by_contra! hall; exact hx (PiLp.ext hall)
  refine lt_of_lt_of_le ?_ (Finset.le_sup' (f := fun j ↦
    max ((x j - p j) / (b j - p j)) ((p j - x j) / (p j - a j))) (Finset.mem_univ i))
  exact (lt_or_gt_of_ne hne).elim
    (fun _ ↦ lt_max_of_lt_right (div_pos (by linarith) (by linarith [(hp i).1])))
    (fun _ ↦ lt_max_of_lt_left (div_pos (by linarith) (by linarith [(hp i).2])))

/-- For $p \in \prod_i (a_i, b_i)$, $\mu_{a, b, p}(x) < 1$ iff $x \in \prod_i (a_i, b_i)$. -/
theorem boxGauge_lt_one_iff {a b p x : EuclideanSpace ℝ (Fin (m + 1))}
    (hp : p ∈ euclideanOpenBox a b) : boxGauge a b p x < 1 ↔ x ∈ euclideanOpenBox a b := by
  rw [boxGauge_def, Finset.sup'_lt_iff, mem_euclideanOpenBox_iff]
  refine ⟨fun h i ↦ ?_, fun h i _ ↦ max_lt
    ((div_lt_one (sub_pos.mpr (hp i).2)).mpr (by linarith [(h i).2]))
    ((div_lt_one (sub_pos.mpr (hp i).1)).mpr (by linarith [(h i).1]))⟩
  obtain ⟨h1, h2⟩ := max_lt_iff.mp (h i (Finset.mem_univ i))
  rw [div_lt_one (sub_pos.mpr (hp i).2)] at h1; rw [div_lt_one (sub_pos.mpr (hp i).1)] at h2
  exact ⟨by linarith, by linarith⟩

/-- For $p \in \prod_i (a_i, b_i)$, $\mu_{a, b, p}(x) \le 1$ iff $x \in [a, b]$. -/
theorem boxGauge_le_one_iff {a b p x : EuclideanSpace ℝ (Fin (m + 1))}
    (hp : p ∈ euclideanOpenBox a b) : boxGauge a b p x ≤ 1 ↔ x ∈ euclideanBox a b := by
  rw [boxGauge_def, Finset.sup'_le_iff, mem_euclideanBox_iff]
  refine ⟨fun h i ↦ ?_, fun h i _ ↦ max_le
    ((div_le_one (sub_pos.mpr (hp i).2)).mpr (by linarith [(h i).2]))
    ((div_le_one (sub_pos.mpr (hp i).1)).mpr (by linarith [(h i).1]))⟩
  obtain ⟨h1, h2⟩ := max_le_iff.mp (h i (Finset.mem_univ i))
  rw [div_le_one (sub_pos.mpr (hp i).2)] at h1; rw [div_le_one (sub_pos.mpr (hp i).1)] at h2
  exact ⟨by linarith, by linarith⟩

/-- For $p \in \prod_i (a_i, b_i)$, $\mu_{a, b, p}(x) = 1$ iff $x \in \partial_{\mathrm{box}}$. -/
theorem boxGauge_eq_one_iff {a b p x : EuclideanSpace ℝ (Fin (m + 1))}
    (hp : p ∈ euclideanOpenBox a b) : boxGauge a b p x = 1 ↔ x ∈ boxBoundary a b := by
  rw [eq_iff_le_not_lt, boxGauge_le_one_iff hp, boxGauge_lt_one_iff hp, mem_boxBoundary_iff]

private lemma boxGauge_ray_scale (a b p x : EuclideanSpace ℝ (Fin (m + 1))) {t : ℝ} (ht : 0 ≤ t) :
    boxGauge a b p (WithLp.toLp 2 fun i ↦ p i + t * (x i - p i)) = t * boxGauge a b p x := by
  let g (z : EuclideanSpace ℝ (Fin (m + 1))) (i : Fin (m + 1)) : ℝ :=
    max ((z i - p i) / (b i - p i)) ((p i - z i) / (p i - a i))
  let y : EuclideanSpace ℝ (Fin (m + 1)) := WithLp.toLp 2 fun i ↦ p i + t * (x i - p i)
  have hgy (i) : g y i = t * g x i := by
    change max ((p i + t * (x i - p i) - p i) / (b i - p i))
      ((p i - (p i + t * (x i - p i))) / (p i - a i)) = _
    rw [mul_max_of_nonneg _ _ ht]; congr 1 <;> ring
  change Finset.univ.sup' Finset.univ_nonempty (g y) =
    t * Finset.univ.sup' Finset.univ_nonempty (g x)
  refine le_antisymm (Finset.sup'_le _ _ fun i _ ↦ ?_) ?_
  · rw [hgy i]; exact mul_le_mul_of_nonneg_left (Finset.le_sup' (g x) (Finset.mem_univ i)) ht
  · obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (g x)
    rw [hi, ← hgy i]; exact Finset.le_sup' (g y) (Finset.mem_univ i)

/-- For $p \in \prod_i (a_i, b_i)$, `boxHolePunch a b p` is continuous on $\{p\}^c$. -/
theorem continuousOn_boxHolePunch {a b p : EuclideanSpace ℝ (Fin (m + 1))}
    (hp : p ∈ euclideanOpenBox a b) : ContinuousOn (boxHolePunch a b p) ({p}ᶜ) := by
  refine ContinuousOn.congr ?_ fun x hx ↦ boxHolePunch_of_ne hx
  refine (PiLp.continuous_toLp 2 _).comp_continuousOn (continuousOn_pi.mpr fun i ↦ ?_)
  refine continuousOn_const.add (ContinuousOn.mul ?_
    ((PiLp.continuous_apply 2 _ i).sub continuous_const).continuousOn)
  exact ((continuous_boxGauge a b p).min continuous_const).continuousOn.inv₀ fun x hx ↦
    (lt_min (boxGauge_pos_of_ne hp hx) zero_lt_one).ne'

/-- Outside $\prod_i (a_i, b_i)$, `boxHolePunch a b p` fixes $x$ when $p$ lies in the open box. -/
theorem boxHolePunch_eq_self_of_notMem_openBox {a b p x : EuclideanSpace ℝ (Fin (m + 1))}
    (hp : p ∈ euclideanOpenBox a b) (hx : x ∉ euclideanOpenBox a b) :
    boxHolePunch a b p x = x := by
  have hne : x ≠ p := fun h ↦ hx (h ▸ hp)
  rw [boxHolePunch_of_ne hne,
    min_eq_right (not_lt.mp ((boxGauge_lt_one_iff hp).not.mpr hx)), inv_one]
  exact PiLp.ext fun i ↦ by change p i + 1 * (x i - p i) = x i; ring

/-- Every point of `boxBoundary a b` is fixed by `boxHolePunch a b p` for $p$ in the open box. -/
theorem boxHolePunch_eq_self_of_mem_boxBoundary {a b p x : EuclideanSpace ℝ (Fin (m + 1))}
    (hp : p ∈ euclideanOpenBox a b) (hx : x ∈ boxBoundary a b) :
    boxHolePunch a b p x = x := boxHolePunch_eq_self_of_notMem_openBox hp hx.2

/-- For $p \in \prod_i (a_i, b_i)$, `boxHolePunch` maps $[a, b] \setminus \{p\}$ to the boundary. -/
theorem boxHolePunch_mem_boxBoundary {a b p x : EuclideanSpace ℝ (Fin (m + 1))}
    (hp : p ∈ euclideanOpenBox a b) (hx : x ∈ euclideanBox a b \ {p}) :
    boxHolePunch a b p x ∈ boxBoundary a b := by
  have hpos : 0 < boxGauge a b p x := boxGauge_pos_of_ne hp hx.2
  rw [← boxGauge_eq_one_iff hp, boxHolePunch_of_ne hx.2,
    min_eq_left ((boxGauge_le_one_iff hp).mpr hx.1),
    boxGauge_ray_scale a b p x (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne']

/-- `Set.MapsTo` formulation of the radial retraction onto `boxBoundary a b`. -/
theorem mapsTo_boxHolePunch_boxBoundary {a b p : EuclideanSpace ℝ (Fin (m + 1))}
    (hp : p ∈ euclideanOpenBox a b) :
    MapsTo (boxHolePunch a b p) (euclideanBox a b \ {p}) (boxBoundary a b) :=
  fun _ hx ↦ boxHolePunch_mem_boxBoundary hp hx

/-- For $p \in \prod_i (a_i, b_i)$, `boxHolePunch a b p` maps `euclideanBox a b` into itself. -/
theorem boxHolePunch_mem_box {a b p x : EuclideanSpace ℝ (Fin (m + 1))}
    (hp : p ∈ euclideanOpenBox a b) (hx : x ∈ euclideanBox a b) :
    boxHolePunch a b p x ∈ euclideanBox a b := by
  by_cases hxp : x = p
  · subst hxp; rw [boxHolePunch_self]; exact euclideanOpenBox_subset_euclideanBox a b hp
  · exact (boxHolePunch_mem_boxBoundary hp ⟨hx, hxp⟩).1
end HolePunchingAndGrid

section EuclideanNowhereDense
/-- Every subset $A \subseteq \mathbb{R}^m$ with `HasCoveringDimLT A m` has empty interior. -/
theorem interior_eq_empty_of_hasCoveringDimLT {m : ℕ} {A : Set (EuclideanSpace ℝ (Fin m))}
    (hA : HasCoveringDimLT A m) : interior A = ∅ := by
  refine eq_empty_iff_forall_notMem.mpr fun x₀ hx₀ ↦ ?_
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp isOpen_interior x₀ hx₀
  let Cube : Set (EuclideanSpace ℝ (Fin m)) := euclideanBox 0 (WithLp.toLp 2 fun _ ↦ (1 : ℝ))
  have : CompactSpace Cube := isCompact_iff_compactSpace.mp (isCompact_euclideanBox _ _)
  let δ : ℝ := r / ((m : ℝ) + 2); have hδ_pos : 0 < δ := div_pos hr_pos (by positivity)
  have hf_mem : ∀ u : Cube, x₀ + δ • u.val ∈ A := fun u ↦ by
    refine interior_subset (hr_sub (mem_ball.mpr ?_))
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hδ_pos.le]
    have hu : ‖u.val‖ ≤ (m : ℝ) + 1 := by
      simpa using dist_le_of_mem_euclideanBox zero_le_one (fun _ ↦ by simp) u.property
        (fun _ ↦ ⟨le_rfl, zero_le_one⟩)
    exact (mul_le_mul_of_nonneg_left hu hδ_pos.le).trans_lt
      ((mul_lt_mul_of_pos_left (by linarith) hδ_pos).trans_eq (div_mul_cancel₀ r (by positivity)))
  exact not_hasCoveringDimLT_unitCube m <|
    (((continuous_const.add (continuous_subtypeVal.const_smul δ)).subtype_mk
      hf_mem).isClosedEmbedding fun _ _ h ↦ Subtype.ext <| smul_right_injective _ hδ_pos.ne'
        (add_left_cancel (congr_arg Subtype.val h))).hasCoveringDimLT hA

/-- Countable unions of closed subsets of $\mathbb{R}^m$ with $\dim_{< m}$ have empty interior. -/
theorem interior_iUnion_eq_empty_of_isClosed_hasCoveringDimLT {m : ℕ} {ι : Sort*} [Countable ι]
    {K : ι → Set (EuclideanSpace ℝ (Fin m))} (hK_closed : ∀ i, IsClosed (K i))
    (hK_dim : ∀ i, HasCoveringDimLT (K i) m) : interior (⋃ i, K i) = ∅ :=
  interior_iUnion_of_isClosed hK_closed fun i ↦ by
    rw [IsNowhereDense, (hK_closed i).closure_eq]
    exact interior_eq_empty_of_hasCoveringDimLT (hK_dim i)

private lemma disjoint_cubicalGrid_boxBoundary_openBox {m N : ℕ} {R δ : ℝ} (hδ : 0 < δ)
    (α β : Fin (m + 1) → Fin N) :
    Disjoint (boxBoundary (cubicalGridLower R δ β) (cubicalGridUpper R δ β))
      (euclideanOpenBox (cubicalGridLower R δ α) (cubicalGridUpper R δ α)) := by
  refine Set.disjoint_left.mpr fun y ⟨hy_box, hy_no⟩ hy_open ↦ ?_
  simp only [mem_euclideanOpenBox_iff, not_forall] at hy_no; obtain ⟨i, hi⟩ := hy_no
  obtain ⟨k : ℕ, hk⟩ : ∃ k : ℕ, y i = -R + (k : ℝ) * δ := (eq_or_lt_of_le (hy_box i).1).elim
    (fun h1 ↦ ⟨(β i).val, h1.symm⟩) fun h1 ↦ ⟨(β i).val + 1, by
      rw [le_antisymm (hy_box i).2 (not_lt.mp fun h2 ↦ hi ⟨h1, h2⟩), cubicalGridUpper_apply]
      push_cast; ring⟩
  obtain ⟨hl, hu⟩ := hy_open i
  rw [cubicalGridLower_apply, hk] at hl; rw [cubicalGridUpper_apply, hk] at hu
  have h1 : ((α i : ℕ) : ℝ) < (k : ℝ) := lt_of_mul_lt_mul_right (by linarith) hδ.le
  have h2 : (k : ℝ) < (((α i : ℕ) + 1 : ℕ) : ℝ) :=
    lt_of_mul_lt_mul_right (by push_cast; linarith) hδ.le
  exact absurd (Nat.cast_lt.mp h1) (by have := Nat.cast_lt.mp h2; omega)

private noncomputable def gridCompose {m N : ℕ} (R δ : ℝ)
    (p : (Fin (m + 1) → Fin N) → EuclideanSpace ℝ (Fin (m + 1))) :
    List (Fin (m + 1) → Fin N) → EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1))
  | [], x => x
  | α :: l, x =>
      gridCompose R δ p l (boxHolePunch (cubicalGridLower R δ α) (cubicalGridUpper R δ α) (p α) x)

private lemma hasCoveringDimLT_of_isCompact_of_interior_eq_empty_succ {m : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hK : IsCompact K) (hint : interior K = ∅) :
    HasCoveringDimLT K (m + 1) := by
  refine Metric.hasCoveringDimLT_of_forall_pos_exists_continuous_dist_lt hK fun ε hε ↦ ?_
  obtain ⟨C, hKC⟩ := hK.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin (m + 1)))
  let R : ℝ := max C 1
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right C 1)
  have hKR : ∀ x ∈ K, ∀ i : Fin (m + 1), x i ∈ Icc (-R) R := fun x hx i ↦
    abs_le.mp <| Real.norm_eq_abs _ ▸ (PiLp.norm_apply_le x i).trans
      ((mem_closedBall_zero_iff.mp (hKC hx)).trans (le_max_left C 1))
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (((m + 1 : ℕ) + 1 : ℝ) * (2 * R) / ε)
  let N : ℕ := N₀ + 1; have hN_pos : 0 < N := Nat.succ_pos N₀
  have hN_real : (0 : ℝ) < N := Nat.cast_pos.mpr hN_pos
  let δ : ℝ := 2 * R / (N : ℝ); have hδ_pos : 0 < δ := div_pos (by positivity) hN_real
  have hRN : -R + (N : ℝ) * δ = R := by dsimp [δ]; rw [mul_div_cancel₀ _ hN_real.ne']; ring
  have hδ_lt : (((m + 1 : ℕ) : ℝ) + 1) * δ < ε := by
    have hmul : (((m + 1 : ℕ) : ℝ) + 1) * (2 * R) < (N : ℝ) * ε :=
      (div_lt_iff₀ hε).mp (hN₀.trans_le (Nat.cast_le.mpr (Nat.le_succ N₀)))
    dsimp [δ]; rw [← mul_div_assoc, div_lt_iff₀ hN_real]; linarith
  let Idx := Fin (m + 1) → Fin N
  let a := cubicalGridLower (m := m) (N := N) R δ
  let b := cubicalGridUpper (m := m) (N := N) R δ
  have hp_ex : ∀ α : Idx, ∃ p₀ ∈ euclideanOpenBox (a α) (b α), p₀ ∉ K := fun α ↦ by
    have hmid : (WithLp.toLp 2 fun i ↦ (a α i + b α i) / 2) ∈ euclideanOpenBox (a α) (b α) :=
      fun i ↦ by
        have : b α i - a α i = δ := by simp [a, b]; ring
        change a α i < (a α i + b α i) / 2 ∧ (a α i + b α i) / 2 < b α i; constructor <;> linarith
    by_contra! hsub; exact (hint ▸ interior_maximal hsub (isOpen_euclideanOpenBox (a α) (b α))) hmid
  choose p hp_open hp_notK using hp_ex
  let S₀ : Set (EuclideanSpace ℝ (Fin (m + 1))) := ⋃ α : Idx, boxBoundary (a α) (b α)
  have hS₀_dim : HasCoveringDimLT S₀ (m + 1) :=
    hasCoveringDimLT_of_finite_isClosed_subset_cover (fun α ↦ isClosed_boxBoundary (a α) (b α))
      (fun α ↦ subset_iUnion (fun β ↦ boxBoundary (a β) (b β)) α) Subset.rfl
      (fun α ↦ hasCoveringDimLT_boxBoundary (a α) (b α))
  let Inv (x y : EuclideanSpace ℝ (Fin (m + 1))) : Prop :=
    y = x ∨ ∃ β : Idx, x ∈ euclideanOpenBox (a β) (b β) ∧ y ∈ boxBoundary (a β) (b β)
  have h_ne_p : ∀ {x y}, x ∈ K → Inv x y → ∀ α : Idx, y ≠ p α := by
    rintro x y hxK (rfl | ⟨β, -, hyβ⟩) α hyeq
    · exact hp_notK α (hyeq ▸ hxK)
    · exact Set.disjoint_left.mp (disjoint_cubicalGrid_boxBoundary_openBox hδ_pos α β) hyβ
        (hyeq ▸ hp_open α)
  have h_step_inv : ∀ {x y} (α : Idx), x ∈ K → Inv x y →
      Inv x (boxHolePunch (a α) (b α) (p α) y) := fun {x y} α hxK hinv ↦ by
    by_cases hy_open : y ∈ euclideanOpenBox (a α) (b α)
    · rcases hinv with rfl | ⟨β, -, hyβ⟩
      · exact Or.inr ⟨α, hy_open, boxHolePunch_mem_boxBoundary (hp_open α)
          ⟨euclideanOpenBox_subset_euclideanBox _ _ hy_open, fun hp' ↦ hp_notK α (hp' ▸ hxK)⟩⟩
      · exact False.elim (Set.disjoint_left.mp
          (disjoint_cubicalGrid_boxBoundary_openBox hδ_pos α β) hyβ hy_open)
    · rw [boxHolePunch_eq_self_of_notMem_openBox (hp_open α) hy_open]; exact hinv
  have h_step_avoid : ∀ {y} (α γ : Idx), y ≠ p γ → (γ = α ∨ y ∉ euclideanOpenBox (a α) (b α)) →
      boxHolePunch (a γ) (b γ) (p γ) y ∉ euclideanOpenBox (a α) (b α) := fun {y} α γ hne hcond ↦ by
    by_cases hy_γ : y ∈ euclideanOpenBox (a γ) (b γ)
    · exact Set.disjoint_left.mp (disjoint_cubicalGrid_boxBoundary_openBox hδ_pos α γ)
        (boxHolePunch_mem_boxBoundary (hp_open γ)
          ⟨euclideanOpenBox_subset_euclideanBox (a γ) (b γ) hy_γ, hne⟩)
    · rw [boxHolePunch_eq_self_of_notMem_openBox (hp_open γ) hy_γ]
      exact hcond.elim (fun h ↦ h ▸ hy_γ) id
  have h_list : ∀ l : List Idx, ContinuousOn (gridCompose R δ p l) {y | ∃ x ∈ K, Inv x y} ∧
      ∀ x ∈ K, ∀ y, Inv x y → Inv x (gridCompose R δ p l y) ∧
        ∀ α : Idx, (α ∈ l ∨ y ∉ euclideanOpenBox (a α) (b α)) →
          gridCompose R δ p l y ∉ euclideanOpenBox (a α) (b α) := fun l ↦ by
    induction l with
    | nil =>
      refine ⟨continuousOn_id, fun _ _ _ hinv ↦ ⟨hinv, fun _ hα ↦ ?_⟩⟩
      dsimp [gridCompose]; exact hα.elim (fun h ↦ False.elim (List.not_mem_nil h)) id
    | cons γ l ih =>
      let step := boxHolePunch (a γ) (b γ) (p γ)
      have hc : ContinuousOn step {y | ∃ x ∈ K, Inv x y} :=
        (continuousOn_boxHolePunch (hp_open γ)).mono fun y ⟨x, hxK, hinv⟩ ↦ h_ne_p hxK hinv γ
      refine ⟨ih.1.comp hc fun y ⟨x, hxK, hinv⟩ ↦ ⟨x, hxK, h_step_inv γ hxK hinv⟩,
        fun x hxK y hinv ↦ ?_⟩
      obtain ⟨hinv_l, havoid_l⟩ := ih.2 x hxK (step y) (h_step_inv γ hxK hinv)
      exact ⟨hinv_l, fun α hα ↦ havoid_l α <| hα.elim (fun h ↦ (List.mem_cons.mp h).elim
        (fun hαγ ↦ Or.inr (hαγ ▸ h_step_avoid γ γ (h_ne_p hxK hinv γ) (Or.inl rfl))) Or.inl)
        fun hnot ↦ Or.inr (h_step_avoid α γ (h_ne_p hxK hinv γ) (Or.inr hnot))⟩
  classical
  let allIdx : List Idx := (Finset.univ : Finset Idx).toList
  obtain ⟨hcont_all, hprop_all⟩ := h_list allIdx
  have hbox_cov : ∀ x ∈ K, ∃ α : Idx, x ∈ euclideanBox (a α) (b α) := fun x hxK ↦ by
    let α : Idx := fun i ↦ ⟨min (Nat.floor ((x i + R) / δ)) (N - 1), by omega⟩
    refine ⟨α, fun i ↦ ?_⟩; obtain ⟨hxL, hxU⟩ := hKR x hxK i
    have hlow : a α i ≤ x i := by
      have h1 : (((α i : ℕ) : ℝ)) ≤ (x i + R) / δ := (Nat.cast_le.mpr (min_le_left _ (N - 1))).trans
        (Nat.floor_le (div_nonneg (by linarith) hδ_pos.le))
      have := (le_div_iff₀ hδ_pos).mp h1; rw [cubicalGridLower_apply]; linarith
    refine ⟨hlow, ?_⟩
    by_cases hfl : Nat.floor ((x i + R) / δ) ≤ N - 1
    · have hidx : (α i : ℕ) = Nat.floor ((x i + R) / δ) := min_eq_left hfl
      have := (div_lt_iff₀ hδ_pos).mp (hidx ▸ Nat.lt_floor_add_one ((x i + R) / δ))
      rw [cubicalGridUpper_apply]; linarith
    · have hN1 : ((α i : ℕ) : ℝ) + 1 = (N : ℝ) := by
        rw [show (α i : ℕ) = N - 1 from min_eq_right (by omega)]
        exact_mod_cast Nat.sub_add_cancel hN_pos
      rw [cubicalGridUpper_apply, hN1, hRN]; exact hxU
  have h_end : ∀ x ∈ K,
      gridCompose R δ p allIdx x ∈ S₀ ∧ dist x (gridCompose R δ p allIdx x) < ε := fun x hxK ↦ by
    obtain ⟨hinv_end, havoid_end⟩ := hprop_all x hxK x (Or.inl rfl)
    rcases hinv_end with heq | ⟨β, hx_open, hz_bd⟩
    · obtain ⟨α, hx_box⟩ := hbox_cov x hxK
      have hz_no := havoid_end α (Or.inl (Finset.mem_toList.mpr (Finset.mem_univ α)))
      rw [heq] at hz_no ⊢; exact ⟨mem_iUnion.mpr ⟨α, hx_box, hz_no⟩, by simpa using hε⟩
    · exact ⟨mem_iUnion.mpr ⟨β, hz_bd⟩, (dist_le_of_mem_euclideanBox hδ_pos.le
        (fun i ↦ by simp [a, b]; linarith)
        (euclideanOpenBox_subset_euclideanBox (a β) (b β) hx_open) hz_bd.1).trans_lt hδ_lt⟩
  exact ⟨S₀, isCompact_iUnion fun α ↦ isCompact_boxBoundary (a α) (b α), hS₀_dim,
    fun x ↦ ⟨gridCompose R δ p allIdx x.val, (h_end x.val x.property).1⟩,
    ((hcont_all.mono fun x hx ↦ ⟨x, hx, Or.inl rfl⟩).comp_continuous
      continuous_subtypeVal fun x ↦ x.property).subtype_mk _, fun x ↦ (h_end x.val x.property).2⟩

/-- **Hurewicz–Wallman Euclidean nowhere-dense theorem** (closed subset form): a closed subset
$F \subseteq \mathbb{R}^m$ satisfies `HasCoveringDimLT F m` if and only if `interior F = ∅`. -/
theorem IsClosed.hasCoveringDimLT_iff_interior_eq_empty {m : ℕ}
    {F : Set (EuclideanSpace ℝ (Fin m))} (hF : IsClosed F) :
    HasCoveringDimLT F m ↔ interior F = ∅ := by
  refine ⟨interior_eq_empty_of_hasCoveringDimLT, fun hint ↦ ?_⟩
  rcases m with _ | m
  · have hF_emp : F = ∅ := by rwa [← (isOpen_discrete F).interior_eq]
    have : IsEmpty F := ⟨fun x ↦ by rw [hF_emp] at x; exact x.property⟩
    exact hasCoveringDimLT_of_isEmpty F 0
  · refine hasCoveringDimLT_of_closed_shells (f := fun x : F ↦ ‖x.val‖)
      (continuous_norm.comp continuous_subtypeVal) (fun x ↦ norm_nonneg x.val) fun N ↦ ?_
    let G : Set (EuclideanSpace ℝ (Fin (m + 1))) :=
      (fun y : EuclideanSpace ℝ (Fin (m + 1)) ↦ ‖y‖) ⁻¹' Icc (N : ℝ) ((N : ℝ) + 1)
    have hFG_comp : IsCompact (F ∩ G) := Metric.isCompact_of_isClosed_isBounded
      (hF.inter (isClosed_Icc.preimage continuous_norm))
      ((isBounded_closedBall (x := (0 : EuclideanSpace ℝ (Fin (m + 1)))) (r := (N : ℝ) + 1)).subset
        fun _ hy ↦ mem_closedBall_zero_iff.mpr hy.2.2)
    exact ((Set.subtypeInterHomeomorph F G).hasCoveringDimLT (m + 1)).mpr
      (hasCoveringDimLT_of_isCompact_of_interior_eq_empty_succ hFG_comp
        (eq_empty_of_subset (interior_mono inter_subset_left) hint))

/-- **Hurewicz–Wallman Euclidean nowhere-dense theorem** (compact subset form): a compact subset
$K \subseteq \mathbb{R}^m$ satisfies `HasCoveringDimLT K m` if and only if `interior K = ∅`. -/
theorem IsCompact.hasCoveringDimLT_iff_interior_eq_empty {m : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin m))} (hK : IsCompact K) :
    HasCoveringDimLT K m ↔ interior K = ∅ := hK.isClosed.hasCoveringDimLT_iff_interior_eq_empty

/-- Complement of an open dense subset $A \subseteq \mathbb{R}^m$ has `HasCoveringDimLT Aᶜ m`. -/
theorem IsOpen.hasCoveringDimLT_compl_of_dense {m : ℕ} {A : Set (EuclideanSpace ℝ (Fin m))}
    (hA : IsOpen A) (hd : Dense A) : HasCoveringDimLT (Aᶜ : Set (EuclideanSpace ℝ (Fin m))) m :=
  hA.isClosed_compl.hasCoveringDimLT_iff_interior_eq_empty.mpr
    (by rw [interior_compl, hd.closure_eq, compl_univ])

/-- The unit circle $S^1 \subseteq \mathbb{R}^2$ is a nontrivial topological space. -/
theorem nontrivial_sphere_two : Nontrivial (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) := by
  refine ⟨⟨EuclideanSpace.single 0 1, by simp⟩, ⟨EuclideanSpace.single 1 1, by simp⟩, fun h ↦ ?_⟩
  have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) (congr_arg Subtype.val h)
  simp at h0

/-- Nontrivial positive witness on $\mathbb{R}^2$: `HasCoveringDimLT (sphere 0 1) 2`. -/
theorem hasCoveringDimLT_sphere_two :
    HasCoveringDimLT (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) 2 :=
  Metric.isClosed_sphere.hasCoveringDimLT_iff_interior_eq_empty.mpr
    (interior_sphere (0 : EuclideanSpace ℝ (Fin 2)) one_ne_zero)

/-- Nontrivial negative witness on $\mathbb{R}^2$: `¬ HasCoveringDimLT (closedBall 0 1) 2`. -/
theorem not_hasCoveringDimLT_closedBall_two :
    ¬ HasCoveringDimLT (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) 2 := by
  rw [Metric.isClosed_closedBall.hasCoveringDimLT_iff_interior_eq_empty]
  exact ne_empty_iff_nonempty.mpr ⟨0, interior_maximal Metric.ball_subset_closedBall
    Metric.isOpen_ball (Metric.mem_ball_self zero_lt_one)⟩
end EuclideanNowhereDense

section TopologicalManifolds
namespace OpenPartialHomeomorph
variable {M H : Type*} [TopologicalSpace M] [TopologicalSpace H]
  (e : OpenPartialHomeomorph M H) {B : Set H}

/-- Restriction of $e : M \rightharpoonup H$ over $B \subseteq \mathrm{target}(e)$ between
$K \cap (\mathrm{source}(e) \cap e^{-1}(B))$ and $B \cap (e^{-1})^{-1}(K)$. -/
def restrictPreimageHomeomorph (hB : B ⊆ e.target) (K : Set M) :
    ↥(K ∩ (e.source ∩ e ⁻¹' B)) ≃ₜ ↥(B ∩ e.symm ⁻¹' K) where
  toFun y := ⟨e y.val, y.property.2.2, by rw [mem_preimage, e.left_inv y.property.2.1]; exact
      y.property.1⟩
  invFun z := ⟨e.symm z.val, z.property.2, e.map_target (hB z.property.1),
    by rw [mem_preimage, e.right_inv (hB z.property.1)]; exact z.property.1⟩
  left_inv y := Subtype.ext (e.left_inv y.property.2.1)
  right_inv z := Subtype.ext (e.right_inv (hB z.property.1))
  continuous_toFun := (e.continuousOn.comp_continuous continuous_subtypeVal
    fun y ↦ y.property.2.1).subtype_mk _
  continuous_invFun := (e.continuousOn_symm.comp_continuous continuous_subtypeVal
    fun z ↦ hB z.property.1).subtype_mk _

/-- Forward evaluation of `OpenPartialHomeomorph.restrictPreimageHomeomorph`. -/
@[simp, grind =] theorem restrictPreimageHomeomorph_apply (hB : B ⊆ e.target) (K : Set M)
    (y : ↥(K ∩ (e.source ∩ e ⁻¹' B))) : ((e.restrictPreimageHomeomorph hB K y) : H) = e y.val := rfl

/-- Inverse evaluation of `OpenPartialHomeomorph.restrictPreimageHomeomorph`. -/
@[simp, grind =] theorem restrictPreimageHomeomorph_symm_apply (hB : B ⊆ e.target) (K : Set M)
    (z : ↥(B ∩ e.symm ⁻¹' K)) :
    (((e.restrictPreimageHomeomorph hB K).symm z) : M) = e.symm z.val := rfl

/-- When $B \subseteq \mathrm{target}(e)$ is compact and $K \subseteq M$ is closed,
$B \cap (e^{-1})^{-1}(K)$ is compact in $H$. -/
theorem isCompact_inter_symm_preimage (hB_comp : IsCompact B) (hB : B ⊆ e.target) {K : Set M}
    (hK : IsClosed K) : IsCompact (B ∩ e.symm ⁻¹' K) := by
  have : CompactSpace B := isCompact_iff_compactSpace.mp hB_comp
  have hcl : IsClosed {z : B | e.symm z.val ∈ K} :=
    hK.preimage (e.continuousOn_symm.comp_continuous continuous_subtypeVal fun z ↦ hB z.property)
  have himg : (Subtype.val : B → H) '' {z : B | e.symm z.val ∈ K} = B ∩ e.symm ⁻¹' K := by
    ext z; simp only [mem_image, mem_ofPred_eq, mem_inter_iff, mem_preimage]
    exact ⟨fun ⟨w, hw, heq⟩ ↦ heq ▸ ⟨w.property, hw⟩, fun ⟨hzB, hzK⟩ ↦ ⟨⟨z, hzB⟩, hzK, rfl⟩⟩
  exact himg ▸ hcl.isCompact.image continuous_subtypeVal

/-- When $B \subseteq \mathrm{target}(e)$ is compact and $K \subseteq M$ is closed,
$K \cap (\mathrm{source}(e) \cap e^{-1}(B))$ is compact in $M$. -/
theorem isCompact_inter_source_inter_preimage (hB_comp : IsCompact B) (hB : B ⊆ e.target)
    {K : Set M} (hK : IsClosed K) : IsCompact (K ∩ (e.source ∩ e ⁻¹' B)) := by
  have : CompactSpace ↥(B ∩ e.symm ⁻¹' K) :=
    isCompact_iff_compactSpace.mp (e.isCompact_inter_symm_preimage hB_comp hB hK)
  exact isCompact_iff_compactSpace.mpr (e.restrictPreimageHomeomorph hB K).symm.compactSpace
end OpenPartialHomeomorph

namespace ChartedSpace
section HausdorffManifold
private lemma exists_closedBall_subset_target_preimage_interior (m : ℕ) {M : Type*}
    [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin m)) M] {S : Set M} {x₀ : M}
    (hx₀ : x₀ ∈ interior S) :
    ∃ r > 0, Metric.closedBall (chartAt (EuclideanSpace ℝ (Fin m)) x₀ x₀) r ⊆
      (chartAt (EuclideanSpace ℝ (Fin m)) x₀).target ∩
        (chartAt (EuclideanSpace ℝ (Fin m)) x₀).symm ⁻¹' interior S := by
  let e := chartAt (EuclideanSpace ℝ (Fin m)) x₀
  obtain ⟨R, hR_pos, hR_sub⟩ := Metric.isOpen_iff.mp
    (e.isOpen_inter_preimage_symm isOpen_interior) (e x₀)
    ⟨mem_chart_target _ x₀, by simpa [e, e.left_inv (mem_chart_source _ x₀)] using hx₀⟩
  exact ⟨R / 2, half_pos hR_pos, (Metric.closedBall_subset_ball (half_lt_self hR_pos)).trans hR_sub⟩
variable {m : ℕ} {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin m)) M]
/-- On a Hausdorff $m$-manifold $M$, every $A \subseteq M$ with `HasCoveringDimLT A m` has empty
interior. -/
theorem interior_eq_empty_of_hasCoveringDimLT {A : Set M} (hA : HasCoveringDimLT A m) :
    interior A = ∅ := by
  refine eq_empty_iff_forall_notMem.mpr fun x₀ hx₀ ↦ ?_
  let e := chartAt (EuclideanSpace ℝ (Fin m)) x₀
  obtain ⟨r, hr_pos, hB_sub_all⟩ := exists_closedBall_subset_target_preimage_interior m hx₀
  let B := Metric.closedBall (e x₀) r; have hB : B ⊆ e.target := fun z hz ↦ (hB_sub_all hz).1
  have hBA : B ∩ e.symm ⁻¹' A = B := inter_eq_left.mpr fun _ hz ↦
    mem_preimage.mpr (interior_subset (hB_sub_all hz).2)
  have hP_comp : IsCompact (A ∩ (e.source ∩ e ⁻¹' B)) := (show A ∩ (e.source ∩ e ⁻¹' B) =
      e.symm '' B from Set.ext fun y ↦ ⟨fun ⟨_, hs, hb⟩ ↦ ⟨e y, hb, e.left_inv hs⟩,
        fun ⟨z, hzB, hzy⟩ ↦ hzy ▸ ⟨interior_subset (show e.symm z ∈ interior A from
          (hB_sub_all hzB).2), e.map_target (hB hzB),
          by rw [mem_preimage, e.right_inv (hB hzB)]; exact hzB⟩⟩) ▸
    (isCompact_closedBall (e x₀) r).image_of_continuousOn (e.continuousOn_symm.mono hB)
  have hB_dim : HasCoveringDimLT B m := hBA ▸ ((e.restrictPreimageHomeomorph hB A).hasCoveringDimLT
    m).mp (hP_comp.isClosed.hasCoveringDimLT_of_subset inter_subset_left hA)
  exact (_root_.interior_eq_empty_of_hasCoveringDimLT hB_dim ▸
    interior_maximal Metric.ball_subset_closedBall Metric.isOpen_ball
      (Metric.mem_ball_self hr_pos) : e x₀ ∈ (∅ : Set (EuclideanSpace ℝ (Fin m))))

/-- On a Hausdorff $m$-manifold $M$, a countable union of compact $\dim_{< m}$ sets has empty
interior. -/
theorem interior_iUnion_eq_empty_of_isCompact_hasCoveringDimLT {ι : Sort*} [Countable ι]
    {K : ι → Set M} (hK_comp : ∀ i, IsCompact (K i)) (hK_dim : ∀ i, HasCoveringDimLT (K i) m) :
    interior (⋃ i, K i) = ∅ := by
  refine eq_empty_iff_forall_notMem.mpr fun x₀ hx₀ ↦ ?_
  let e := chartAt (EuclideanSpace ℝ (Fin m)) x₀
  obtain ⟨r, hr_pos, hB_sub_all⟩ := exists_closedBall_subset_target_preimage_interior m hx₀
  let B := Metric.closedBall (e x₀) r; have hB : B ⊆ e.target := fun z hz ↦ (hB_sub_all hz).1
  let L : ι → Set (EuclideanSpace ℝ (Fin m)) := fun i ↦ B ∩ e.symm ⁻¹' K i
  have hL_closed : ∀ i, IsClosed (L i) := fun i ↦
    (e.isCompact_inter_symm_preimage (isCompact_closedBall _ _) hB (hK_comp i).isClosed).isClosed
  have hL_dim : ∀ i, HasCoveringDimLT (L i) m := fun i ↦
    ((e.restrictPreimageHomeomorph hB (K i)).hasCoveringDimLT m).mp
      ((e.isCompact_inter_source_inter_preimage (isCompact_closedBall _ _) hB
        (hK_comp i).isClosed).isClosed.hasCoveringDimLT_of_subset inter_subset_left (hK_dim i))
  have hB_sub_L : B ⊆ ⋃ i, L i := fun z hz ↦ by
    obtain ⟨i, hzi⟩ := mem_iUnion.mp
      (interior_subset (show e.symm z ∈ interior (⋃ i, K i) from (hB_sub_all hz).2))
    exact mem_iUnion.mpr ⟨i, hz, hzi⟩
  exact (interior_iUnion_eq_empty_of_isClosed_hasCoveringDimLT hL_closed hL_dim ▸
    interior_mono hB_sub_L (interior_maximal Metric.ball_subset_closedBall Metric.isOpen_ball
      (Metric.mem_ball_self hr_pos)) : e x₀ ∈ (∅ : Set (EuclideanSpace ℝ (Fin m))))

private lemma hasCoveringDimLT_of_isCompact_of_chart_bound {K : Set M} (hK : IsCompact K) {k : ℕ}
    (hchart : ∀ (e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin m)))
      (B : Set (EuclideanSpace ℝ (Fin m))), IsCompact B → B ⊆ e.target →
        HasCoveringDimLT ↥(B ∩ e.symm ⁻¹' K) k) : HasCoveringDimLT K k := by
  let e : M → OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin m)) :=
    chartAt (EuclideanSpace ℝ (Fin m))
  have hball : ∀ x : M, ∃ r > 0, Metric.closedBall (e x x) r ⊆ (e x).target := fun x ↦ by
    obtain ⟨R, hR_pos, hR_sub⟩ := Metric.isOpen_iff.mp (e x).open_target (e x x)
      (mem_chart_target _ x)
    exact ⟨R / 2, half_pos hR_pos,
      (Metric.closedBall_subset_ball (half_lt_self hR_pos)).trans hR_sub⟩
  choose r hr_pos hr_sub using hball
  obtain ⟨t, ht_cov⟩ := hK.elim_finite_subcover
    (fun x ↦ (e x).source ∩ (e x) ⁻¹' Metric.ball (e x x) (r x))
    (fun x ↦ (e x).isOpen_inter_preimage Metric.isOpen_ball)
    (fun x _ ↦ mem_iUnion.mpr ⟨x, mem_chart_source _ x, Metric.mem_ball_self (hr_pos x)⟩)
  refine hasCoveringDimLT_of_finite_isClosed_subset_cover
    (C := fun x : t ↦ K ∩ ((e x.val).source ∩ (e x.val) ⁻¹' Metric.closedBall (e x.val x.val)
        (r x.val)))
    (fun x ↦ ((e x.val).isCompact_inter_source_inter_preimage
      (isCompact_closedBall _ _) (hr_sub x.val) hK.isClosed).isClosed) (fun _ ↦ inter_subset_left)
    (fun y hyK ↦ by
      obtain ⟨x, hxt, hyU⟩ := mem_iUnion₂.mp (ht_cov hyK)
      exact mem_iUnion.mpr ⟨⟨x, hxt⟩, hyK, hyU.1, Metric.ball_subset_closedBall hyU.2⟩)
    fun x ↦ ((e x.val).restrictPreimageHomeomorph (hr_sub x.val) K |>.hasCoveringDimLT k).mpr
      (hchart (e x.val) _ (isCompact_closedBall _ _) (hr_sub x.val))

/-- Every compact subset $K$ of a Hausdorff $m$-manifold $M$ satisfies `HasCoveringDimLE K m`. -/
theorem hasCoveringDimLE_of_isCompact {K : Set M} (hK : IsCompact K) : HasCoveringDimLE K m :=
  hasCoveringDimLT_of_isCompact_of_chart_bound hK fun e _ hB_comp hB ↦
    (e.isCompact_inter_symm_preimage hB_comp hB hK.isClosed).isClosed.hasCoveringDimLE
      (hasCoveringDimLE_euclideanSpace m)

/-- Every compact $K \subseteq M$ on a Hausdorff $m$-manifold with `interior K = ∅` has $\dim_{<
m}$. -/
theorem hasCoveringDimLT_of_isCompact_of_interior_eq_empty {K : Set M} (hK : IsCompact K)
    (hint : interior K = ∅) : HasCoveringDimLT K m :=
  hasCoveringDimLT_of_isCompact_of_chart_bound hK fun e B hB_comp hB ↦ by
    refine (e.isCompact_inter_symm_preimage hB_comp hB
      hK.isClosed).hasCoveringDimLT_iff_interior_eq_empty.mpr
      (eq_empty_iff_forall_notMem.mpr fun z₀ hz₀ ↦ ?_)
    let W := interior (B ∩ e.symm ⁻¹' K)
    have hW_target : W ⊆ e.target := fun z hz ↦ hB (interior_subset hz).1
    have hV_sub : e.source ∩ e ⁻¹' W ⊆ K := fun y ⟨hy_src, hyeW⟩ ↦ by
      have hzK : e.symm (e y) ∈ K := (interior_subset hyeW).2; rwa [e.left_inv hy_src] at hzK
    exact (hint ▸ interior_maximal hV_sub (e.isOpen_inter_preimage isOpen_interior)
      ⟨e.map_target (hW_target hz₀), by rw [mem_preimage, e.right_inv (hW_target hz₀)]; exact hz₀⟩ :
      e.symm z₀ ∈ (∅ : Set M))

/-- A compact subset $K$ of a Hausdorff $m$-manifold $M$ has $\dim_{< m}$ iff `interior K = ∅`. -/
theorem hasCoveringDimLT_iff_interior_eq_empty_of_isCompact {K : Set M} (hK : IsCompact K) :
    HasCoveringDimLT K m ↔ interior K = ∅ :=
  ⟨interior_eq_empty_of_hasCoveringDimLT, hasCoveringDimLT_of_isCompact_of_interior_eq_empty hK⟩
end HausdorffManifold

section SecondCountableWholeSpace

private lemma metrizableSpace_of_chartedSpace (m : ℕ) (M : Type*) [TopologicalSpace M] [T2Space M]
    [SecondCountableTopology M] [ChartedSpace (EuclideanSpace ℝ (Fin m)) M] :
    LocallyCompactSpace M ∧ MetrizableSpace M :=
  have hlc : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin m)) M
  ⟨hlc, metrizableSpace_of_t3_secondCountable M⟩

/-- Every second-countable Hausdorff topological $m$-manifold $M$ is a normal space. -/
theorem normalSpace (m : ℕ) (M : Type*) [TopologicalSpace M] [T2Space M]
    [SecondCountableTopology M] [ChartedSpace (EuclideanSpace ℝ (Fin m)) M] : NormalSpace M := by
  obtain ⟨_, _⟩ := metrizableSpace_of_chartedSpace m M
  let _ : MetricSpace M := metrizableSpaceMetric M; exact inferInstance

private lemma exists_locallyFinite_compact_cover (m : ℕ) (M : Type*) [TopologicalSpace M]
    [T2Space M] [SecondCountableTopology M] [ChartedSpace (EuclideanSpace ℝ (Fin m)) M] :
    ∃ K : M → Set M, LocallyFinite K ∧ (∀ x, IsCompact (K x)) ∧ (⋃ x, K x) = univ := by
  obtain ⟨_, _⟩ := metrizableSpace_of_chartedSpace m M
  let _ : MetricSpace M := metrizableSpaceMetric M
  choose V hV_comp hV_nhds using fun x : M ↦ exists_compact_mem_nhds x
  obtain ⟨W, _, hW_cov, hW_lf, hW_sub⟩ := precise_refinement (fun x : M ↦ interior (V x))
    (fun _ ↦ isOpen_interior)
    (eq_univ_of_forall fun x ↦ mem_iUnion.mpr ⟨x, mem_interior_iff_mem_nhds.mpr (hV_nhds x)⟩)
  refine ⟨fun x ↦ closure (W x), hW_lf.closure, fun x ↦ (hV_comp x).of_isClosed_subset
    isClosed_closure ((hV_comp x).isClosed.closure_subset_iff.mpr
      ((hW_sub x).trans interior_subset)), eq_univ_of_forall fun x ↦ ?_⟩
  obtain ⟨y, hxy⟩ := mem_iUnion.mp (hW_cov ▸ mem_univ x)
  exact mem_iUnion.mpr ⟨y, subset_closure hxy⟩

/-- Every second-countable Hausdorff $m$-manifold $M$ satisfies `HasCoveringDimLE M m`. -/
theorem hasCoveringDimLE (m : ℕ) (M : Type*) [TopologicalSpace M] [T2Space M]
    [SecondCountableTopology M] [ChartedSpace (EuclideanSpace ℝ (Fin m)) M] :
    HasCoveringDimLE M m := by
  obtain ⟨K, hK_lf, hK_comp, hK_cov⟩ := exists_locallyFinite_compact_cover m M
  exact hK_lf.hasCoveringDimLE_of_isClosed_cover (fun x ↦ (hK_comp x).isClosed) hK_cov
    fun x ↦ hasCoveringDimLE_of_isCompact (hK_comp x)

/-- Every nonempty second-countable Hausdorff topological $m$-manifold $M$ has $\dim M = m$. -/
theorem coveringDim_eq (m : ℕ) (M : Type*) [TopologicalSpace M] [T2Space M]
    [SecondCountableTopology M] [ChartedSpace (EuclideanSpace ℝ (Fin m)) M] [Nonempty M] :
    coveringDim M = m := by
  refine _root_.coveringDim_eq m (hasCoveringDimLE m M) fun hlt ↦ ?_
  have hint := interior_eq_empty_of_hasCoveringDimLT
    (((Homeomorph.Set.univ M).hasCoveringDimLT m).mpr hlt)
  rw [interior_univ] at hint; exact univ_nonempty.ne_empty hint
end SecondCountableWholeSpace

section SecondCountableSubsets
variable {m : ℕ} {M : Type*} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
  [ChartedSpace (EuclideanSpace ℝ (Fin m)) M]
/-- On a second-countable Hausdorff $m$-manifold $M$, closed $F$ has $\dim_{< m}$ iff `interior F
= ∅`. -/
theorem hasCoveringDimLT_iff_interior_eq_empty_of_isClosed {F : Set M} (hF : IsClosed F) :
    HasCoveringDimLT F m ↔ interior F = ∅ := by
  refine ⟨interior_eq_empty_of_hasCoveringDimLT, fun hint ↦ ?_⟩
  obtain ⟨K, hK_lf, hK_comp, hK_cov⟩ := exists_locallyFinite_compact_cover m M
  refine (hK_lf.preimage_continuous continuous_subtypeVal).hasCoveringDimLT_of_isClosed_cover
    (fun x ↦ (hK_comp x).isClosed.preimage continuous_subtypeVal)
    (by rw [← preimage_iUnion, hK_cov, preimage_univ]) fun x ↦ ?_
  exact ((Set.subtypeInterHomeomorph F (K x)).hasCoveringDimLT m).mpr
    (hasCoveringDimLT_of_isCompact_of_interior_eq_empty ((hK_comp x).inter_left hF)
      (eq_empty_of_subset (interior_mono inter_subset_left) hint))

/-- On a second-countable Hausdorff $m$-manifold $M$, open dense $A$ satisfies `HasCoveringDimLT
Aᶜ m`. -/
theorem hasCoveringDimLT_compl_of_isOpen_dense {A : Set M} (hA : IsOpen A) (hd : Dense A) :
    HasCoveringDimLT (Aᶜ : Set M) m :=
  (hasCoveringDimLT_iff_interior_eq_empty_of_isClosed hA.isClosed_compl).mpr
    (by rw [interior_compl, hd.closure_eq, compl_univ])
end SecondCountableSubsets
end ChartedSpace
end TopologicalManifolds

