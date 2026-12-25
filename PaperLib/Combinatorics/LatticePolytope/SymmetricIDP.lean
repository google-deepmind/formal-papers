module

public import PaperLib.Combinatorics.LatticePolytope.ConeOver
public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Analysis.Convex.Hull

import Mathlib.Analysis.Convex.Combination
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Symmetric Lattice Polytopes and the Integer Decomposition Property

Reusable theory of the integer decomposition property (IDP) and coordinate-permutation
symmetry for subsets and lattice polytopes in $\mathbb{R}^\iota$, factored onto
`LatticePolytope.IsIDP` and `LatticePolytope.HasIntegerDecompAt`.

## Main declarations

- Integer decomposition property: `LatticePolytope.HasIntegerDecomposition`,
  `LatticePolytope.hasIntegerDecomposition_def`, `LatticePolytope.hasIntegerDecomposition_iff`,
  `LatticePolytope.hasIntegerDecomposition_iff_pos`,
  `LatticePolytope.hasIntegerDecomposition_iff_isIDP`,
  `LatticePolytope.HasIntegerDecomposition.isIDP`,
  `LatticePolytope.IsIDP.hasIntegerDecomposition`,
  `LatticePolytope.hasIntegerDecomposition_empty`,
  `LatticePolytope.hasIntegerDecomposition_singleton_intCast`,
  `LatticePolytope.HasIntegerDecomposition.image_affineEquiv`,
  `LatticePolytope.HasIntegerDecomposition.translate`,
  `LatticePolytope.HasIntegerDecomposition.reindexPolytope`,
  `LatticePolytope.HasIntegerDecomposition.prodPolytope`,
  `LatticePolytope.HasIntegerDecomposition.constCoordPolytope`,
  `LatticePolytope.isIDP_segment_intCast`,
  `LatticePolytope.hasIntegerDecomposition_segment_intCast`,
  `LatticePolytope.isIDP_unitCube`,
  `LatticePolytope.hasIntegerDecomposition_unitCube`,
  `LatticePolytope.isIDP_standardSimplex`,
  `LatticePolytope.hasIntegerDecomposition_standardSimplex`,
  `LatticePolytope.isIDP_unitSimplex`,
  `LatticePolytope.hasIntegerDecomposition_unitSimplex`.
- Coordinate-permutation symmetry: `LatticePolytope.IsSymmetric`,
  `LatticePolytope.isSymmetric_def`, `LatticePolytope.isSymmetric_iff`,
  `LatticePolytope.IsSymmetric.comp_perm`, `LatticePolytope.IsSymmetric.comp_perm_mem_iff`,
  `LatticePolytope.IsSymmetric.smul`, `LatticePolytope.IsSymmetric.convexHull`,
  `LatticePolytope.IsSymmetric.extremePoints`, `LatticePolytope.IsSymmetric.inter`,
  `LatticePolytope.IsSymmetric.union`, `LatticePolytope.IsSymmetric.reindexPolytope`,
  `LatticePolytope.isSymmetric_convexHull_range_comp_perm`,
  `LatticePolytope.isSymmetric_unitCube`, `LatticePolytope.isSymmetric_standardSimplex`,
  `LatticePolytope.isSymmetric_unitSimplex`,
  `LatticePolytope.isSymmetric_hyperplane_eq_sum_const`.
- Even-sum tetrahedron counterexample: `LatticePolytope.evenSumTetrahedronVertices`,
  `LatticePolytope.evenSumTetrahedronVertices_def`,
  `LatticePolytope.mem_evenSumTetrahedronVertices`, `LatticePolytope.evenSumTetrahedron`,
  `LatticePolytope.evenSumTetrahedron_def`,
  `LatticePolytope.isLatticePolytope_evenSumTetrahedron`,
  `LatticePolytope.isSymmetric_evenSumTetrahedron`,
  `LatticePolytope.nonneg_of_mem_evenSumTetrahedron`,
  `LatticePolytope.mem_evenSumTetrahedron_intCast_iff`,
  `LatticePolytope.even_sum_of_mem_evenSumTetrahedron`,
  `LatticePolytope.ones_mem_smul_evenSumTetrahedron`,
  `LatticePolytope.ones_mem_two_smul_evenSumTetrahedron`,
  `LatticePolytope.evenSumTetrahedron_not_hasIntegerDecompAt`,
  `LatticePolytope.not_isIDP_evenSumTetrahedron`,
  `LatticePolytope.not_hasIntegerDecomposition_evenSumTetrahedron`,
  `LatticePolytope.exists_symmetric_latticePolytope_not_isIDP`,
  `LatticePolytope.exists_symmetric_latticePolytope_not_hasIntegerDecomposition`.

## References

* Su Ji Hong, George D. Nasr, *IDP for 2-Partition Maximal Symmetric Polytopes*,
  arXiv:2501.04191 (2025) (source licensed under CC BY 4.0).
-/

public section

open scoped Pointwise

namespace LatticePolytope

/-! ### Private helpers -/

private lemma intCast_comp {ι κ : Type*} (z : ι → ℤ) (g : κ → ι) :
    (intCast z) ∘ g = intCast (z ∘ g) := rfl

private lemma card_fin_filter_lt {t r : ℕ} (hr : r ≤ t) :
    (Finset.univ.filter fun i : Fin t ↦ (i : ℕ) < r).card = r := by
  have hset : (Finset.univ.filter fun i : Fin t ↦ (i : ℕ) < r) =
      (Finset.univ : Finset (Fin r)).map
        ⟨Fin.castLE hr, fun _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h)⟩ := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
    exact ⟨fun hi ↦ ⟨⟨i.val, hi⟩, rfl⟩, fun ⟨j, hj⟩ ↦ hj ▸ j.isLt⟩
  rw [hset, Finset.card_map, Finset.card_fin]

private lemma exists_fin_fun_le_sum_eq {t g k : ℕ} (ht : 0 < t) (hk : k ≤ t * g) :
    ∃ q : Fin t → ℕ, (∀ i, q i ≤ g) ∧ ∑ i, q i = k := by
  let q : Fin t → ℕ := fun i ↦ if (i : ℕ) < k % t then k / t + 1 else k / t
  refine ⟨q, fun i ↦ ?_, ?_⟩
  · dsimp only [q]
    by_cases hfull : k = t * g
    · subst hfull
      have hmod : (t * g) % t = 0 := Nat.mul_mod_right t g
      have hdiv : (t * g) / t = g := Nat.mul_div_right g ht
      simp [hmod, hdiv]
    · have hlt : k / t < g := Nat.div_lt_of_lt_mul (lt_of_le_of_ne hk hfull)
      split_ifs <;> omega
  · dsimp only [q]
    have hsplit : ∀ i : Fin t,
        (if (i : ℕ) < k % t then k / t + 1 else k / t) =
          k / t + (if (i : ℕ) < k % t then 1 else 0) := fun i ↦ by
      split_ifs <;> ring
    simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, smul_eq_mul,
      Finset.sum_boole, Nat.cast_id]
    rw [card_fin_filter_lt (Nat.mod_lt k ht).le, Nat.div_add_mod]


/-! ### Integer decomposition property (IDP) -/

section IDP

/-- A subset $P \subseteq \mathbb{R}^\iota$ has the integer decomposition property (IDP) if for
every $t \in \mathbb{N}$ and every integer lattice point $z \in tP \cap \mathbb{Z}^\iota$, there
exist $t$ integer lattice points $v_0, \dots, v_{t-1} \in P \cap \mathbb{Z}^\iota$ with
$\sum_{i=0}^{t-1} v_i = z$. This is defined uniformly via `HasIntegerDecompAt` and agrees with
`LatticePolytope.IsIDP` on all convex sets. -/
def HasIntegerDecomposition {ι : Type*} (P : Set (ι → ℝ)) : Prop :=
  ∀ t : ℕ, HasIntegerDecompAt P t

/-- Definitional characterization of `LatticePolytope.HasIntegerDecomposition`. -/
theorem hasIntegerDecomposition_def {ι : Type*} (P : Set (ι → ℝ)) :
    HasIntegerDecomposition P =
      (∀ (t : ℕ) (z : ι → ℤ), intCast z ∈ (t : ℝ) • P →
        ∃ v : Fin t → (ι → ℤ), (∀ i, intCast (v i) ∈ P) ∧ ∑ i, v i = z) :=
  propext <| by
    simp [HasIntegerDecomposition, hasIntegerDecompAt_iff, mem_latticeSet, intCast_def]

/-- Equivalence characterization of `LatticePolytope.HasIntegerDecomposition`. -/
@[simp] theorem hasIntegerDecomposition_iff {ι : Type*} {P : Set (ι → ℝ)} :
    HasIntegerDecomposition P ↔
      ∀ (t : ℕ) (z : ι → ℤ), intCast z ∈ (t : ℝ) • P →
        ∃ v : Fin t → (ι → ℤ), (∀ i, intCast (v i) ∈ P) ∧ ∑ i, v i = z :=
  iff_of_eq (hasIntegerDecomposition_def P)

/-- Since the $t = 0$ dilation condition holds automatically for every subset
$P \subseteq \mathbb{R}^\iota$, `LatticePolytope.HasIntegerDecomposition` is equivalent to
quantifying over positive dilation factors $t > 0$. -/
theorem hasIntegerDecomposition_iff_pos {ι : Type*} {P : Set (ι → ℝ)} :
    HasIntegerDecomposition P ↔
      ∀ (t : ℕ), 0 < t → ∀ (z : ι → ℤ), intCast z ∈ (t : ℝ) • P →
        ∃ v : Fin t → (ι → ℤ), (∀ i, intCast (v i) ∈ P) ∧ ∑ i, v i = z := by
  refine ⟨fun h t _ z hz ↦ hasIntegerDecomposition_iff.mp h t z hz, fun h ↦ ?_⟩
  rw [hasIntegerDecomposition_iff]
  intro t z hz
  cases t with
  | zero =>
    simpa [mem_latticeSet_one_iff] using
      hasIntegerDecompAt_iff.mp (hasIntegerDecompAt_zero P) z (mem_latticeSet.mpr hz)
  | succ t => exact h (t + 1) (Nat.succ_pos t) z hz

/-- For any convex subset $P \subseteq \mathbb{R}^\iota$, `HasIntegerDecomposition P` is
equivalent to `LatticePolytope.IsIDP P`. -/
theorem hasIntegerDecomposition_iff_isIDP {ι : Type*} {P : Set (ι → ℝ)}
    (hconv : Convex ℝ P) :
    HasIntegerDecomposition P ↔ IsIDP P :=
  (isIDP_iff_forall_hasIntegerDecompAt hconv).symm

/-- For any convex subset $P \subseteq \mathbb{R}^\iota$, `HasIntegerDecomposition P` implies
`LatticePolytope.IsIDP P`. -/
theorem HasIntegerDecomposition.isIDP {ι : Type*} {P : Set (ι → ℝ)}
    (hconv : Convex ℝ P) (hP : HasIntegerDecomposition P) : IsIDP P :=
  (hasIntegerDecomposition_iff_isIDP hconv).mp hP

/-- For any convex subset $P \subseteq \mathbb{R}^\iota$, `LatticePolytope.IsIDP P` implies
`HasIntegerDecomposition P`. -/
theorem IsIDP.hasIntegerDecomposition {ι : Type*} {P : Set (ι → ℝ)}
    (hconv : Convex ℝ P) (hP : IsIDP P) : HasIntegerDecomposition P :=
  (hasIntegerDecomposition_iff_isIDP hconv).mpr hP

/-- The empty subset $\emptyset \subseteq \mathbb{R}^\iota$ satisfies
`LatticePolytope.HasIntegerDecomposition`. -/
theorem hasIntegerDecomposition_empty {ι : Type*} :
    HasIntegerDecomposition (∅ : Set (ι → ℝ)) :=
  isIDP_empty.hasIntegerDecomposition convex_empty

/-- Every integer-lattice singleton $\{\mathrm{inc}(u)\} \subseteq \mathbb{R}^\iota$ has the
integer decomposition property. -/
theorem hasIntegerDecomposition_singleton_intCast {ι : Type*} (u : ι → ℤ) :
    HasIntegerDecomposition ({intCast u} : Set (ι → ℝ)) :=
  (isIDP_singleton_intCast u).hasIntegerDecomposition (convex_singleton _)

/-- Unimodular affine equivalences preserve the integer decomposition property. -/
theorem HasIntegerDecomposition.image_affineEquiv {ι κ : Type*}
    {f : (ι → ℝ) ≃ᵃ[ℝ] (κ → ℝ)} (hf : IsUnimodularAffineEquiv f)
    {P : Set (ι → ℝ)} (hP : HasIntegerDecomposition P) :
    HasIntegerDecomposition (f '' P) :=
  fun k ↦ (hP k).image_affineEquiv hf

/-- Integer translations preserve the integer decomposition property. -/
theorem HasIntegerDecomposition.translate {ι : Type*} (a : ι → ℤ)
    {P : Set (ι → ℝ)} (hP : HasIntegerDecomposition P) :
    HasIntegerDecomposition ((fun x ↦ x + intCast a) '' P) := by
  let f : (ι → ℝ) ≃ᵃ[ℝ] (ι → ℝ) := AffineEquiv.vaddConst ℝ (intCast a)
  have hf : IsUnimodularAffineEquiv f := by
    rw [isUnimodularAffineEquiv_iff]
    refine ⟨fun z ↦ ⟨z + a, ?_⟩, fun w ↦ ⟨w - a, ?_⟩⟩
    · simp [f, intCast_add]
    · simp [f, sub_eq_neg_add]
  have himg : (fun x ↦ x + intCast a) '' P = f '' P := by
    ext y
    simp [f]
  rw [himg]
  exact hP.image_affineEquiv hf

/-- Coordinate reindexing preserves the integer decomposition property. -/
theorem HasIntegerDecomposition.reindexPolytope {ι κ : Type*} (e : ι ≃ κ)
    {P : Set (ι → ℝ)} (hP : HasIntegerDecomposition P) :
    HasIntegerDecomposition (_root_.LatticePolytope.reindexPolytope e P) :=
  fun k ↦ (hasIntegerDecompAt_reindexPolytope_iff e P k).mpr (hP k)

/-- Cartesian products preserve the integer decomposition property. -/
theorem HasIntegerDecomposition.prodPolytope {ι κ : Type*}
    {P : Set (ι → ℝ)} {Q : Set (κ → ℝ)}
    (hP : HasIntegerDecomposition P) (hQ : HasIntegerDecomposition Q) :
    HasIntegerDecomposition (_root_.LatticePolytope.prodPolytope P Q) :=
  fun k ↦ (hP k).prodPolytope (hQ k)

/-- Adjoining a constant integer coordinate preserves the integer decomposition property. -/
theorem HasIntegerDecomposition.constCoordPolytope {ι : Type*}
    {P : Set (ι → ℝ)} (hP : HasIntegerDecomposition P) (c : ℤ) :
    HasIntegerDecomposition (_root_.LatticePolytope.constCoordPolytope P c) := by
  let e : ι ⊕ Unit ≃ Option ι := (Equiv.optionEquivSumPUnit ι).symm
  have heq : _root_.LatticePolytope.constCoordPolytope P c =
      _root_.LatticePolytope.reindexPolytope e
        (_root_.LatticePolytope.prodPolytope P
          ({intCast (fun _ : Unit ↦ c)} : Set (Unit → ℝ))) := by
    ext x
    simp only [mem_constCoordPolytope, mem_reindexPolytope, mem_prodPolytope,
      Set.mem_singleton_iff]
    have hl : (x ∘ e) ∘ Sum.inl = fun i ↦ x (some i) := funext fun i ↦ by simp [e]
    rw [hl]
    constructor
    · rintro ⟨hxP, hx0⟩
      refine ⟨hxP, funext fun _ ↦ ?_⟩
      simpa [intCast_apply, e] using hx0
    · rintro ⟨hxP, hx1⟩
      refine ⟨hxP, ?_⟩
      simpa [intCast_apply, e] using congrFun hx1 ()
  rw [heq]
  exact (hP.prodPolytope (hasIntegerDecomposition_singleton_intCast _)).reindexPolytope e

/-- Every 1-dimensional closed lattice segment $\mathrm{conv}\{u, v\} \subseteq \mathbb{R}^\iota$
has the integer decomposition property. -/
theorem hasIntegerDecomposition_segment_intCast {ι : Type*} [Finite ι] (u v : ι → ℤ) :
    HasIntegerDecomposition (convexHull ℝ {intCast u, intCast v}) := by
  let _ := Fintype.ofFinite ι
  by_cases huv : u = v
  · subst huv
    simpa [convexHull_singleton] using hasIntegerDecomposition_singleton_intCast u
  · have hdiff : v - u ≠ 0 := sub_ne_zero.mpr (Ne.symm huv)
    rcases exists_primitiveVec_direction hdiff with ⟨g, w, hg_pos, _, hvu, hprim⟩
    rw [hasIntegerDecomposition_iff_pos]
    intro t ht z hz
    rw [convexHull_pair] at hz
    rcases hz with ⟨x, hx, hzx⟩
    rw [segment_eq_image'] at hx
    rcases hx with ⟨s, hs, rfl⟩
    dsimp only at hzx
    have hg_posR : (0 : ℝ) < g := Nat.cast_pos.mpr hg_pos
    have ht_posR : (0 : ℝ) < t := Nat.cast_pos.mpr ht
    have hdiff_cast : intCast (z - (t : ℤ) • u) =
        ((t : ℝ) * s * (g : ℝ)) • intCast w := by
      rw [intCast_sub, intCast_zsmul, Int.cast_natCast, ← hzx, smul_add, add_sub_cancel_left,
        smul_smul, ← intCast_sub, hvu, intCast_zsmul, Int.cast_natCast, smul_smul, mul_assoc]
    rcases hprim _ _ hdiff_cast with ⟨k, hk, hzk⟩
    have hk0 : 0 ≤ k := by
      exact_mod_cast (hk ▸ mul_nonneg (mul_nonneg ht_posR.le hs.1) hg_posR.le)
    have hktg : k ≤ ((t * g : ℕ) : ℤ) := by
      have hle : (t : ℝ) * s * (g : ℝ) ≤ (t : ℝ) * (g : ℝ) :=
        mul_le_mul_of_nonneg_right (mul_le_of_le_one_right ht_posR.le hs.2) hg_posR.le
      exact_mod_cast (hk ▸ hle)
    have hk_nat : k.toNat ≤ t * g := by omega
    obtain ⟨q, hqg, hqsum⟩ := exists_fin_fun_le_sum_eq ht hk_nat
    refine ⟨fun i ↦ u + (q i : ℤ) • w, fun i ↦ ?_, ?_⟩
    · rw [convexHull_pair, segment_eq_image']
      refine ⟨(q i : ℝ) / g,
        ⟨by positivity, (div_le_one hg_posR).mpr (by exact_mod_cast hqg i)⟩, ?_⟩
      dsimp only
      rw [intCast_add, intCast_zsmul, Int.cast_natCast, ← intCast_sub, hvu, intCast_zsmul,
        Int.cast_natCast, smul_smul, div_mul_cancel₀ _ hg_posR.ne']
    · rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, ← natCast_zsmul,
        ← Finset.sum_smul]
      have hqsumZ : (∑ i : Fin t, (q i : ℤ)) = k := by
        have h1 : (∑ i : Fin t, (q i : ℤ)) = ((∑ i : Fin t, q i : ℕ) : ℤ) := by simp
        rw [h1, hqsum, Int.toNat_of_nonneg hk0]
      rw [hqsumZ, ← hzk, add_sub_cancel]

/-- Every 1-dimensional closed lattice segment $\mathrm{conv}\{u, v\} \subseteq \mathbb{R}^\iota$
satisfies `LatticePolytope.IsIDP`. -/
theorem isIDP_segment_intCast {ι : Type*} [Finite ι] (u v : ι → ℤ) :
    IsIDP (convexHull ℝ {intCast u, intCast v}) :=
  (hasIntegerDecomposition_segment_intCast u v).isIDP (convex_convexHull ℝ _)

/-- The unit hypercube $[0, 1]^\iota \subseteq \mathbb{R}^\iota$ has the integer decomposition
property. -/
theorem hasIntegerDecomposition_unitCube {ι : Type*} :
    HasIntegerDecomposition {x : ι → ℝ | ∀ i, 0 ≤ x i ∧ x i ≤ 1} := by
  rw [hasIntegerDecomposition_iff_pos]
  intro t _ z hz
  rcases hz with ⟨x, hx, hzx⟩
  have hz_bounds : ∀ j : ι, 0 ≤ z j ∧ z j ≤ (t : ℤ) := fun j ↦ by
    have hj : (z j : ℝ) = (t : ℝ) * x j := by simpa [intCast_apply] using (congrFun hzx j).symm
    have h0 : (0 : ℝ) ≤ (z j : ℝ) := hj ▸ mul_nonneg (Nat.cast_nonneg t) (hx j).1
    have h1 : (z j : ℝ) ≤ (t : ℝ) := hj ▸ mul_le_of_le_one_right (Nat.cast_nonneg t) (hx j).2
    exact ⟨by exact_mod_cast h0, by exact_mod_cast h1⟩
  refine ⟨fun i j ↦ if (i : ℕ) < (z j).toNat then 1 else 0, fun i j ↦ ?_, ?_⟩
  · dsimp only [intCast_apply]
    split_ifs <;> norm_num
  · funext j
    have hj0 := (hz_bounds j).1
    have hjt : (z j).toNat ≤ t := Int.toNat_le.mpr (hz_bounds j).2
    have hsum : (∑ i : Fin t, (if (i : ℕ) < (z j).toNat then (1 : ℤ) else 0)) =
        ((Finset.univ.filter fun i : Fin t ↦ (i : ℕ) < (z j).toNat).card : ℤ) := by
      simp [Finset.sum_boole]
    rw [Finset.sum_apply, hsum, card_fin_filter_lt hjt, Int.toNat_of_nonneg hj0]

/-- The unit hypercube $[0, 1]^\iota \subseteq \mathbb{R}^\iota$ satisfies `LatticePolytope.IsIDP`.
-/
theorem isIDP_unitCube {ι : Type*} :
    IsIDP {x : ι → ℝ | ∀ i, 0 ≤ x i ∧ x i ≤ 1} :=
  hasIntegerDecomposition_unitCube.isIDP (by
    intro x hx y hy a b ha hb hab i
    exact ⟨add_nonneg (mul_nonneg ha (hx i).1) (mul_nonneg hb (hy i).1),
      by
        calc a * x i + b * y i ≤ a * 1 + b * 1 :=
            add_le_add (mul_le_mul_of_nonneg_left (hx i).2 ha)
              (mul_le_mul_of_nonneg_left (hy i).2 hb)
          _ = 1 := by linarith⟩)

/-- The standard probability simplex $\{x \in \mathbb{R}^\iota_{\ge 0} \mid \sum_i x_i = 1\}$ has
the integer decomposition property. -/
theorem hasIntegerDecomposition_standardSimplex {ι : Type*} [Fintype ι] :
    HasIntegerDecomposition {x : ι → ℝ | (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1} := by
  classical
  rw [hasIntegerDecomposition_iff_pos]
  intro t _ z hz
  rcases hz with ⟨x, ⟨hx0, hx1⟩, hzx⟩
  have hz0 : ∀ i, 0 ≤ z i := fun i ↦ by
    have hi : (z i : ℝ) = (t : ℝ) * x i := by simpa [intCast_apply] using (congrFun hzx i).symm
    exact_mod_cast (hi ▸ mul_nonneg (Nat.cast_nonneg t) (hx0 i))
  have hz_sum : ∑ i, z i = (t : ℤ) := by
    apply Int.cast_injective (α := ℝ)
    have hsumR : ∑ i : ι, (z i : ℝ) = (t : ℝ) * ∑ i : ι, x i := by
      simp_rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simpa [intCast_apply] using (congrFun hzx i).symm
    rw [Int.cast_sum, hsumR, hx1, mul_one, Int.cast_natCast]
  have hnat : ∑ i : ι, (z i).toNat = t := by
    have hnatZ : ((∑ i : ι, (z i).toNat : ℕ) : ℤ) = (t : ℤ) := by
      rw [Nat.cast_sum]
      simpa [Int.toNat_of_nonneg (hz0 _)] using hz_sum
    exact Nat.cast_injective hnatZ
  have hcard : Fintype.card ((i : ι) × Fin (z i).toNat) = t := by
    rw [Fintype.card_sigma]
    simp_rw [Fintype.card_fin]
    exact hnat
  let e : Fin t ≃ ((i : ι) × Fin (z i).toNat) := (Fintype.equivFinOfCardEq hcard).symm
  refine ⟨fun k ↦ Pi.single (e k).1 (1 : ℤ), fun k ↦ ⟨fun j ↦ ?_, ?_⟩, ?_⟩
  · dsimp only [intCast_apply]
    by_cases h : j = (e k).1 <;> simp [h]
  · simp [intCast_apply, Pi.single_apply]
  · dsimp only
    rw [Fintype.sum_equiv e (fun k ↦ Pi.single (e k).1 (1 : ℤ))
      (fun p : (i : ι) × Fin (z i).toNat ↦ (Pi.single p.1 (1 : ℤ) : ι → ℤ)) (fun _ ↦ rfl),
      Fintype.sum_sigma]
    simp_rw [Finset.sum_const, Finset.card_fin, ← natCast_zsmul]
    funext j
    rw [Finset.sum_apply]
    simp only [Pi.smul_apply, smul_eq_mul, Pi.single_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Int.toNat_of_nonneg (hz0 j)]

/-- The standard probability simplex $\{x \in \mathbb{R}^\iota_{\ge 0} \mid \sum_i x_i = 1\}$
satisfies `LatticePolytope.IsIDP`. -/
theorem isIDP_standardSimplex {ι : Type*} [Fintype ι] :
    IsIDP {x : ι → ℝ | (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1} :=
  hasIntegerDecomposition_standardSimplex.isIDP (by
    intro x hx y hy a b ha hb hab
    refine ⟨fun i ↦ add_nonneg (mul_nonneg ha (hx.1 i)) (mul_nonneg hb (hy.1 i)), ?_⟩
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, Finset.sum_add_distrib]
    rw [hx.2, hy.2]
    linarith)

/-- The unit corner simplex $\{x \in \mathbb{R}^\iota_{\ge 0} \mid \sum_i x_i \le 1\}$ has the
integer decomposition property. -/
theorem hasIntegerDecomposition_unitSimplex {ι : Type*} [Fintype ι] :
    HasIntegerDecomposition {x : ι → ℝ | (∀ i, 0 ≤ x i) ∧ ∑ i, x i ≤ 1} := by
  classical
  rw [hasIntegerDecomposition_iff_pos]
  intro t _ z hz
  rcases hz with ⟨x, ⟨hx0, hx1⟩, hzx⟩
  have hz0 : ∀ i, 0 ≤ z i := fun i ↦ by
    have hi : (z i : ℝ) = (t : ℝ) * x i := by simpa [intCast_apply] using (congrFun hzx i).symm
    exact_mod_cast (hi ▸ mul_nonneg (Nat.cast_nonneg t) (hx0 i))
  have hz_sum : ∑ i, z i ≤ (t : ℤ) := by
    have hleR : ((∑ i : ι, z i : ℤ) : ℝ) ≤ (t : ℝ) := by
      have hsumR : ∑ i : ι, (z i : ℝ) = (t : ℝ) * ∑ i : ι, x i := by
        simp_rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simpa [intCast_apply] using (congrFun hzx i).symm
      rw [Int.cast_sum, hsumR]
      exact mul_le_of_le_one_right (Nat.cast_nonneg t) hx1
    exact Int.cast_le.mp (by simpa using hleR)
  let s : ℕ := ∑ i : ι, (z i).toNat
  have hs : s ≤ t := by
    have hsZ : ((s : ℕ) : ℤ) ≤ (t : ℤ) := by
      dsimp only [s]
      rw [Nat.cast_sum]
      simpa [Int.toNat_of_nonneg (hz0 _)] using hz_sum
    exact Nat.cast_le.mp hsZ
  have hcard : Fintype.card (((i : ι) × Fin (z i).toNat) ⊕ Fin (t - s)) = t := by
    rw [Fintype.card_sum, Fintype.card_sigma]
    simp_rw [Fintype.card_fin]
    change s + (t - s) = t
    exact Nat.add_sub_of_le hs
  let e : Fin t ≃ (((i : ι) × Fin (z i).toNat) ⊕ Fin (t - s)) :=
    (Fintype.equivFinOfCardEq hcard).symm
  let g : (((i : ι) × Fin (z i).toNat) ⊕ Fin (t - s)) → (ι → ℤ) :=
    Sum.elim (fun p ↦ Pi.single p.1 (1 : ℤ)) (fun _ ↦ 0)
  refine ⟨fun k ↦ g (e k), fun k ↦ ?_, ?_⟩
  · dsimp only
    cases hek : e k with
    | inl p =>
      refine ⟨fun j ↦ ?_, ?_⟩
      · dsimp only [intCast_apply, g, Sum.elim_inl]
        by_cases h : j = p.1 <;> simp [h]
      · simp [intCast_apply, g, Pi.single_apply]
    | inr _ =>
      refine ⟨fun j ↦ ?_, ?_⟩
      · simp [intCast_apply, g]
      · simp [intCast_apply, g]
  · dsimp only
    rw [Fintype.sum_equiv e (fun k ↦ g (e k)) g (fun _ ↦ rfl),
      Fintype.sum_sum_type, Fintype.sum_sigma]
    have hg0 : (∑ x : Fin (t - s), g (Sum.inr x)) = 0 := by simp [g]
    have hg1 : ∀ (i : ι) (_ : Fin (z i).toNat), g (Sum.inl ⟨i, ‹_›⟩) = Pi.single i (1 : ℤ) :=
      fun _ _ ↦ rfl
    simp_rw [hg0, add_zero, hg1, Finset.sum_const, Finset.card_fin, ← natCast_zsmul]
    funext j
    rw [Finset.sum_apply]
    simp only [Pi.smul_apply, smul_eq_mul, Pi.single_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Int.toNat_of_nonneg (hz0 j)]

/-- The unit corner simplex $\{x \in \mathbb{R}^\iota_{\ge 0} \mid \sum_i x_i \le 1\}$ satisfies
`LatticePolytope.IsIDP`. -/
theorem isIDP_unitSimplex {ι : Type*} [Fintype ι] :
    IsIDP {x : ι → ℝ | (∀ i, 0 ≤ x i) ∧ ∑ i, x i ≤ 1} :=
  hasIntegerDecomposition_unitSimplex.isIDP (by
    intro x hx y hy a b ha hb hab
    refine ⟨fun i ↦ add_nonneg (mul_nonneg ha (hx.1 i)) (mul_nonneg hb (hy.1 i)), ?_⟩
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, Finset.sum_add_distrib]
    calc a * ∑ i, x i + b * ∑ i, y i ≤ a * 1 + b * 1 :=
        add_le_add (mul_le_mul_of_nonneg_left hx.2 ha) (mul_le_mul_of_nonneg_left hy.2 hb)
      _ = 1 := by linarith)

end IDP

/-! ### Coordinate-permutation symmetry -/

section Symmetry

/-- A subset $P \subseteq \mathbb{R}^\iota$ is symmetric if it is invariant under every coordinate
permutation $\sigma \in \mathfrak{S}_\iota$. -/
def IsSymmetric {ι : Type*} (P : Set (ι → ℝ)) : Prop :=
  ∀ σ : Equiv.Perm ι, ∀ x ∈ P, x ∘ σ ∈ P

/-- Definitional characterization of `LatticePolytope.IsSymmetric`. -/
theorem isSymmetric_def {ι : Type*} (P : Set (ι → ℝ)) :
    IsSymmetric P = (∀ σ : Equiv.Perm ι, ∀ x ∈ P, x ∘ σ ∈ P) := by
  rfl

/-- Characterization of `LatticePolytope.IsSymmetric`. -/
theorem isSymmetric_iff {ι : Type*} {P : Set (ι → ℝ)} :
    IsSymmetric P ↔ ∀ σ : Equiv.Perm ι, ∀ x ∈ P, x ∘ σ ∈ P := by
  exact Iff.rfl

/-- Applying a coordinate permutation preserves membership in a symmetric set. -/
theorem IsSymmetric.comp_perm {ι : Type*} {P : Set (ι → ℝ)} (hP : IsSymmetric P)
    (σ : Equiv.Perm ι) {x : ι → ℝ} (hx : x ∈ P) : x ∘ σ ∈ P :=
  hP σ x hx

/-- Coordinate permutation preserves membership in a symmetric set in both directions. -/
theorem IsSymmetric.comp_perm_mem_iff {ι : Type*} {P : Set (ι → ℝ)} (hP : IsSymmetric P)
    (σ : Equiv.Perm ι) (x : ι → ℝ) : x ∘ σ ∈ P ↔ x ∈ P :=
  ⟨fun h ↦ by
    have h' := hP σ⁻¹ (x ∘ σ) h
    have heq : (x ∘ σ) ∘ ⇑σ⁻¹ = x := funext fun i ↦ by simp
    rwa [heq] at h',
    fun h ↦ hP σ x h⟩

/-- Scalar multiplication preserves coordinate-permutation symmetry. -/
theorem IsSymmetric.smul {ι : Type*} {P : Set (ι → ℝ)} (hP : IsSymmetric P) (r : ℝ) :
    IsSymmetric (r • P) := by
  rintro σ _ ⟨x, hx, rfl⟩
  exact ⟨x ∘ σ, hP σ x hx, rfl⟩

/-- Convex hull preserves coordinate-permutation symmetry. -/
theorem IsSymmetric.convexHull {ι : Type*} {S : Set (ι → ℝ)} (hS : IsSymmetric S) :
    IsSymmetric (_root_.convexHull ℝ S) := by
  intro σ x hx
  let L : (ι → ℝ) →ₗ[ℝ] (ι → ℝ) := (LinearEquiv.funCongrLeft ℝ ℝ σ).toLinearMap
  have himg : L '' S ⊆ S := by
    rintro _ ⟨y, hy, rfl⟩
    exact hS σ y hy
  have hconv : L x ∈ L '' _root_.convexHull ℝ S := ⟨x, hx, rfl⟩
  rw [L.image_convexHull] at hconv
  exact convexHull_mono himg hconv

/-- Extreme points of a symmetric set form a symmetric set. -/
theorem IsSymmetric.extremePoints {ι : Type*} {P : Set (ι → ℝ)} (hP : IsSymmetric P) :
    IsSymmetric (P.extremePoints ℝ) := by
  intro σ x hx
  let f : (ι → ℝ) ≃ᵃ[ℝ] (ι → ℝ) := (LinearEquiv.funCongrLeft ℝ ℝ σ).toAffineEquiv
  have himg : f '' P = P := by
    ext y
    simp only [Set.mem_image, f, LinearEquiv.coe_toAffineEquiv, LinearEquiv.funCongrLeft_apply]
    exact ⟨fun ⟨z, hz, hzy⟩ ↦ hzy ▸ hP σ z hz,
      fun hy ↦ ⟨y ∘ ⇑σ⁻¹, hP σ⁻¹ y hy, funext fun i ↦ by simp⟩⟩
  have hmem : f x ∈ f '' P.extremePoints ℝ := ⟨x, hx, rfl⟩
  rw [affineEquiv_image_extremePoints, himg] at hmem
  exact hmem

/-- Intersection preserves coordinate-permutation symmetry. -/
theorem IsSymmetric.inter {ι : Type*} {P Q : Set (ι → ℝ)}
    (hP : IsSymmetric P) (hQ : IsSymmetric Q) : IsSymmetric (P ∩ Q) :=
  fun σ _ hx ↦ ⟨hP σ _ hx.1, hQ σ _ hx.2⟩

/-- Union preserves coordinate-permutation symmetry. -/
theorem IsSymmetric.union {ι : Type*} {P Q : Set (ι → ℝ)}
    (hP : IsSymmetric P) (hQ : IsSymmetric Q) : IsSymmetric (P ∪ Q) :=
  fun σ _ hx ↦ hx.elim (fun h ↦ Or.inl (hP σ _ h)) (fun h ↦ Or.inr (hQ σ _ h))

/-- Coordinate reindexing along a bijection preserves coordinate-permutation symmetry. -/
theorem IsSymmetric.reindexPolytope {ι κ : Type*} (e : ι ≃ κ) {P : Set (ι → ℝ)}
    (hP : IsSymmetric P) : IsSymmetric (_root_.LatticePolytope.reindexPolytope e P) := by
  intro σ y hy
  rw [mem_reindexPolytope] at hy ⊢
  let τ : Equiv.Perm ι := e.trans (σ.trans e.symm)
  have hcomp : (y ∘ σ) ∘ e = (y ∘ e) ∘ τ := funext fun i ↦ by simp [τ]
  rw [hcomp]
  exact hP τ (y ∘ e) hy

/-- The permutohedron $\mathrm{conv}\{w \circ \sigma \mid \sigma \in \mathfrak{S}_\iota\}$ of
any vector $w \in \mathbb{R}^\iota$ is symmetric. -/
theorem isSymmetric_convexHull_range_comp_perm {ι : Type*} (w : ι → ℝ) :
    IsSymmetric (convexHull ℝ (Set.range fun σ : Equiv.Perm ι ↦ w ∘ σ)) := by
  refine IsSymmetric.convexHull ?_
  rintro σ _ ⟨τ, rfl⟩
  exact ⟨τ * σ, rfl⟩

/-- The unit hypercube $[0, 1]^\iota \subseteq \mathbb{R}^\iota$ is symmetric. -/
theorem isSymmetric_unitCube {ι : Type*} :
    IsSymmetric {x : ι → ℝ | ∀ i, 0 ≤ x i ∧ x i ≤ 1} :=
  fun σ _ hx i ↦ hx (σ i)

/-- The standard probability simplex $\{x \in \mathbb{R}^\iota_{\ge 0} \mid \sum_i x_i = 1\}$ is
symmetric. -/
theorem isSymmetric_standardSimplex {ι : Type*} [Fintype ι] :
    IsSymmetric {x : ι → ℝ | (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1} := by
  intro σ x ⟨hx0, hx1⟩
  refine ⟨fun i ↦ hx0 (σ i), ?_⟩
  simpa [Equiv.sum_comp σ] using hx1

/-- The unit corner simplex $\{x \in \mathbb{R}^\iota_{\ge 0} \mid \sum_i x_i \le 1\}$ is
symmetric. -/
theorem isSymmetric_unitSimplex {ι : Type*} [Fintype ι] :
    IsSymmetric {x : ι → ℝ | (∀ i, 0 ≤ x i) ∧ ∑ i, x i ≤ 1} := by
  intro σ x ⟨hx0, hx1⟩
  refine ⟨fun i ↦ hx0 (σ i), ?_⟩
  simpa [Equiv.sum_comp σ] using hx1

/-- If a symmetric subset $P \subseteq \mathbb{R}^\iota$ ($\iota$ finite) lies in a hyperplane
$\sum_i a_i y_i = d$ with $a \neq 0$ and contains a non-constant vector $x \in P$, then $a$ is
constant across coordinates and consequently $\sum_i y_i = \sum_i x_i$ for every $y \in P$. -/
theorem isSymmetric_hyperplane_eq_sum_const {ι : Type*} [Fintype ι] {P : Set (ι → ℝ)}
    (hP : IsSymmetric P) {a : ι → ℝ} (ha : a ≠ 0) {d : ℝ}
    (hsub : ∀ y ∈ P, ∑ i, a i * y i = d) {x : ι → ℝ} (hx : x ∈ P)
    (hnc : ∃ i j, x i ≠ x j) :
    (∀ i j, a i = a j) ∧ ∀ y ∈ P, ∑ i, y i = ∑ i, x i := by
  classical
  rcases hnc with ⟨i₀, j₀, hne₀⟩
  have hconst : ∀ i j : ι, a i = a j := by
    intro i j
    by_cases hij : i = j
    · rw [hij]
    · let τ₁ : Equiv.Perm ι := Equiv.swap i i₀
      let τ₂ : Equiv.Perm ι := Equiv.swap (τ₁ j) j₀
      let τ : Equiv.Perm ι := τ₂ * τ₁
      have hτi : τ i = i₀ := by
        have h1 : τ₁ i = i₀ := Equiv.swap_apply_left i i₀
        have h2 : τ₁ j ≠ i₀ := h1 ▸ τ₁.injective.ne (Ne.symm hij)
        have h3 : i₀ ≠ j₀ := fun h ↦ hne₀ (h ▸ rfl)
        simp only [τ, Equiv.Perm.mul_apply, h1, τ₂, Equiv.swap_apply_of_ne_of_ne h2.symm h3]
      have hτj : τ j = j₀ := by
        simp only [τ, Equiv.Perm.mul_apply, τ₂, Equiv.swap_apply_left]
      let x' : ι → ℝ := x ∘ τ
      have hx'P : x' ∈ P := hP τ x hx
      have hx'ne : x' i ≠ x' j := by
        simp only [x', Function.comp_apply, hτi, hτj]
        exact hne₀
      let x'' : ι → ℝ := x' ∘ Equiv.swap i j
      have hx''P : x'' ∈ P := hP (Equiv.swap i j) x' hx'P
      have hsum1 : ∑ k, a k * x' k = d := hsub x' hx'P
      have hsum2 : ∑ k, a (Equiv.swap i j k) * x' k = d := by
        have hswap := Equiv.sum_comp (Equiv.swap i j) (fun k ↦ a (Equiv.swap i j k) * x' k)
        have h2 : (∑ k, a (Equiv.swap i j k) * x' k) = ∑ k, a k * x'' k := by
          rw [← hswap]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          simp [x'']
        rw [h2]
        exact hsub x'' hx''P
      have hdiff : ∑ k, (a k - a (Equiv.swap i j k)) * x' k = 0 := by
        simp_rw [sub_mul, Finset.sum_sub_distrib, hsum1, hsum2, sub_self]
      have hterm : ∀ k ∈ Finset.univ, k ∉ ({i, j} : Finset ι) →
          (a k - a (Equiv.swap i j k)) * x' k = 0 := by
        intro k _ hk
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
        rw [Equiv.swap_apply_of_ne_of_ne hk.1 hk.2, sub_self, zero_mul]
      have h2sum : ∑ k : ι, (a k - a (Equiv.swap i j k)) * x' k =
          (a i - a j) * (x' i - x' j) := by
        rw [← Finset.sum_subset (Finset.subset_univ ({i, j} : Finset ι)) hterm]
        rw [Finset.sum_pair hij]
        simp only [Equiv.swap_apply_left, Equiv.swap_apply_right]
        ring
      rw [h2sum] at hdiff
      rcases mul_eq_zero.mp hdiff with ha0 | hx0
      · exact sub_eq_zero.mp ha0
      · exact False.elim (hx'ne (sub_eq_zero.mp hx0))
  refine ⟨hconst, fun y hy ↦ ?_⟩
  have hne_c : ∃ k₀ : ι, a k₀ ≠ 0 := by
    by_contra h0
    push Not at h0
    exact ha (funext h0)
  rcases hne_c with ⟨k₀, hk₀⟩
  have hmul : a k₀ * ∑ k, y k = a k₀ * ∑ k, x k := by
    calc a k₀ * ∑ k, y k = ∑ k, a k₀ * y k := by rw [Finset.mul_sum]
      _ = ∑ k, a k * y k := Finset.sum_congr rfl fun k _ ↦ by rw [hconst k₀ k]
      _ = d := hsub y hy
      _ = ∑ k, a k * x k := (hsub x hx).symm
      _ = ∑ k, a k₀ * x k := Finset.sum_congr rfl fun k _ ↦ by rw [hconst k k₀]
      _ = a k₀ * ∑ k, x k := by rw [Finset.mul_sum]
  exact mul_left_cancel₀ hk₀ hmul

end Symmetry

/-! ### Even-sum tetrahedron counterexample -/

section EvenSumTetrahedron

/-- The four integer vertices $(0,0,0), (1,1,0), (1,0,1), (0,1,1) \in \mathbb{Z}^3$ of the
even-sum tetrahedron. -/
def evenSumTetrahedronVertices : Finset (Fin 3 → ℤ) :=
  {![0, 0, 0], ![1, 1, 0], ![1, 0, 1], ![0, 1, 1]}

/-- Definitional characterization of `LatticePolytope.evenSumTetrahedronVertices`. -/
theorem evenSumTetrahedronVertices_def :
    evenSumTetrahedronVertices = {![0, 0, 0], ![1, 1, 0], ![1, 0, 1], ![0, 1, 1]} := by
  rfl

/-- Membership characterization for `LatticePolytope.evenSumTetrahedronVertices`. -/
@[simp] theorem mem_evenSumTetrahedronVertices {z : Fin 3 → ℤ} :
    z ∈ evenSumTetrahedronVertices ↔
      z = ![0, 0, 0] ∨ z = ![1, 1, 0] ∨ z = ![1, 0, 1] ∨ z = ![0, 1, 1] := by
  simp [evenSumTetrahedronVertices_def]

/-- The symmetric even-sum tetrahedron
$\mathrm{conv}\{(0,0,0), (1,1,0), (1,0,1), (0,1,1)\} \subseteq \mathbb{R}^3$. -/
def evenSumTetrahedron : Set (Fin 3 → ℝ) :=
  convexHull ℝ (intCast '' (evenSumTetrahedronVertices : Set (Fin 3 → ℤ)))

/-- Definitional characterization of `LatticePolytope.evenSumTetrahedron`. -/
theorem evenSumTetrahedron_def :
    evenSumTetrahedron =
      convexHull ℝ (intCast '' (evenSumTetrahedronVertices : Set (Fin 3 → ℤ))) := by
  rfl

private lemma mem_evenSumTetrahedronVertices_iff_binary_even (z : Fin 3 → ℤ) :
    z ∈ evenSumTetrahedronVertices ↔
      (∀ i, z i = 0 ∨ z i = 1) ∧ Even (∑ i, z i) := by
  rw [mem_evenSumTetrahedronVertices]
  constructor
  · rintro (rfl | rfl | rfl | rfl)
    · refine ⟨fun i ↦ by fin_cases i <;> simp, ⟨0, by simp [Fin.sum_univ_three]⟩⟩
    · refine ⟨fun i ↦ by fin_cases i <;> simp, ⟨1, by simp [Fin.sum_univ_three]⟩⟩
    · refine ⟨fun i ↦ by fin_cases i <;> simp, ⟨1, by simp [Fin.sum_univ_three]⟩⟩
    · refine ⟨fun i ↦ by fin_cases i <;> simp, ⟨1, by simp [Fin.sum_univ_three]⟩⟩
  · rintro ⟨hz01, k, hk⟩
    rw [Fin.sum_univ_three] at hk
    have h0 := hz01 0
    have h1 := hz01 1
    have h2 := hz01 2
    rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    · left; ext i; fin_cases i <;> assumption
    · omega
    · omega
    · right; right; right; ext i; fin_cases i <;> assumption
    · omega
    · right; right; left; ext i; fin_cases i <;> assumption
    · right; left; ext i; fin_cases i <;> assumption
    · omega

private lemma linear_le_of_mem_evenSumTetrahedron (c : Fin 3 → ℝ) (b : ℝ)
    (hvert : ∀ z ∈ evenSumTetrahedronVertices, ∑ i, c i * (z i : ℝ) ≤ b)
    {x : Fin 3 → ℝ} (hx : x ∈ evenSumTetrahedron) :
    ∑ i, c i * x i ≤ b := by
  have hconv : Convex ℝ {y : Fin 3 → ℝ | ∑ i, c i * y i ≤ b} := by
    intro u hu v hv s t hs ht hst
    have hu' : ∑ i, c i * u i ≤ b := hu
    have hv' : ∑ i, c i * v i ≤ b := hv
    change ∑ i, c i * (s • u + t • v) i ≤ b
    have hlin : ∑ i, c i * (s • u + t • v) i =
        s * (∑ i, c i * u i) + t * (∑ i, c i * v i) := by
      simp_rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
        ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hlin]
    calc s * (∑ i, c i * u i) + t * (∑ i, c i * v i)
        ≤ s * b + t * b :=
          add_le_add (mul_le_mul_of_nonneg_left hu' hs) (mul_le_mul_of_nonneg_left hv' ht)
      _ = (s + t) * b := by ring
      _ = b := by rw [hst, one_mul]
  rw [evenSumTetrahedron_def] at hx
  refine convexHull_min ?_ hconv hx
  rintro _ ⟨z, hz, rfl⟩
  simpa [intCast_apply] using hvert z hz

/-- `LatticePolytope.evenSumTetrahedron` is a lattice polytope in $\mathbb{R}^3$. -/
theorem isLatticePolytope_evenSumTetrahedron : IsLatticePolytope evenSumTetrahedron := by
  rw [evenSumTetrahedron_def]
  exact isLatticePolytope_convexHull evenSumTetrahedronVertices

/-- `LatticePolytope.evenSumTetrahedron` is coordinate-permutation symmetric. -/
theorem isSymmetric_evenSumTetrahedron : IsSymmetric evenSumTetrahedron := by
  rw [evenSumTetrahedron_def]
  refine IsSymmetric.convexHull ?_
  rintro σ _ ⟨z, hz, rfl⟩
  refine ⟨z ∘ σ, ?_, intCast_comp z σ⟩
  simp only [Finset.mem_coe] at hz ⊢
  rw [mem_evenSumTetrahedronVertices_iff_binary_even] at hz ⊢
  refine ⟨fun i ↦ hz.1 (σ i), ?_⟩
  simpa [Equiv.sum_comp σ] using hz.2

/-- Every point of `LatticePolytope.evenSumTetrahedron` has nonnegative coordinates. -/
theorem nonneg_of_mem_evenSumTetrahedron {x : Fin 3 → ℝ} (hx : x ∈ evenSumTetrahedron)
    (i : Fin 3) : 0 ≤ x i := by
  have hneg : ∑ j, (if j = i then (-1 : ℝ) else 0) * x j ≤ 0 := by
    refine linear_le_of_mem_evenSumTetrahedron (fun j ↦ if j = i then -1 else 0) 0 ?_ hx
    intro z hz
    rw [mem_evenSumTetrahedronVertices_iff_binary_even] at hz
    have hsum : ∑ j : Fin 3, (if j = i then (-1 : ℝ) else 0) * (z j : ℝ) = -(z i : ℝ) := by
      simp
    rw [hsum]
    rcases hz.1 i with hzi | hzi <;> simp [hzi]
  simpa using hneg

/-- The only integer lattice points inside `LatticePolytope.evenSumTetrahedron` are its four
generating vertices. -/
theorem mem_evenSumTetrahedron_intCast_iff {z : Fin 3 → ℤ} :
    intCast z ∈ evenSumTetrahedron ↔ z ∈ evenSumTetrahedronVertices := by
  constructor
  · intro hz
    have h0 : 0 ≤ z 0 := by
      have h0R : (0 : ℝ) ≤ (z 0 : ℝ) := by
        simpa [intCast_apply] using nonneg_of_mem_evenSumTetrahedron hz 0
      exact_mod_cast h0R
    have h1 : 0 ≤ z 1 := by
      have h1R : (0 : ℝ) ≤ (z 1 : ℝ) := by
        simpa [intCast_apply] using nonneg_of_mem_evenSumTetrahedron hz 1
      exact_mod_cast h1R
    have h2 : 0 ≤ z 2 := by
      have h2R : (0 : ℝ) ≤ (z 2 : ℝ) := by
        simpa [intCast_apply] using nonneg_of_mem_evenSumTetrahedron hz 2
      exact_mod_cast h2R
    have hsum_le : z 0 + z 1 + z 2 ≤ 2 := by
      have hr : ∑ i, (1 : ℝ) * intCast z i ≤ 2 := by
        refine linear_le_of_mem_evenSumTetrahedron (fun _ ↦ 1) 2 (fun w hw ↦ ?_) hz
        rw [mem_evenSumTetrahedronVertices] at hw
        rcases hw with rfl | rfl | rfl | rfl <;> norm_num [Fin.sum_univ_three]
      rw [Fin.sum_univ_three] at hr
      have hr' : ((z 0 + z 1 + z 2 : ℤ) : ℝ) ≤ ((2 : ℤ) : ℝ) := by
        push_cast
        simpa [intCast_apply] using hr
      exact Int.cast_le.mp hr'
    have hle0 : z 0 ≤ z 1 + z 2 := by
      have hr : ∑ i, (![1, -1, -1] : Fin 3 → ℝ) i * intCast z i ≤ 0 := by
        refine linear_le_of_mem_evenSumTetrahedron ![1, -1, -1] 0 (fun w hw ↦ ?_) hz
        rw [mem_evenSumTetrahedronVertices] at hw
        rcases hw with rfl | rfl | rfl | rfl <;> norm_num [Fin.sum_univ_three]
      rw [Fin.sum_univ_three] at hr
      have hr' : (z 0 : ℝ) ≤ ((z 1 + z 2 : ℤ) : ℝ) := by
        push_cast
        simp only [intCast_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val] at hr
        linarith
      exact Int.cast_le.mp hr'
    have hle1 : z 1 ≤ z 0 + z 2 := by
      have hr : ∑ i, (![-1, 1, -1] : Fin 3 → ℝ) i * intCast z i ≤ 0 := by
        refine linear_le_of_mem_evenSumTetrahedron ![-1, 1, -1] 0 (fun w hw ↦ ?_) hz
        rw [mem_evenSumTetrahedronVertices] at hw
        rcases hw with rfl | rfl | rfl | rfl <;> norm_num [Fin.sum_univ_three]
      rw [Fin.sum_univ_three] at hr
      have hr' : (z 1 : ℝ) ≤ ((z 0 + z 2 : ℤ) : ℝ) := by
        push_cast
        simp only [intCast_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val] at hr
        linarith
      exact Int.cast_le.mp hr'
    have hle2 : z 2 ≤ z 0 + z 1 := by
      have hr : ∑ i, (![-1, -1, 1] : Fin 3 → ℝ) i * intCast z i ≤ 0 := by
        refine linear_le_of_mem_evenSumTetrahedron ![-1, -1, 1] 0 (fun w hw ↦ ?_) hz
        rw [mem_evenSumTetrahedronVertices] at hw
        rcases hw with rfl | rfl | rfl | rfl <;> norm_num [Fin.sum_univ_three]
      rw [Fin.sum_univ_three] at hr
      have hr' : (z 2 : ℝ) ≤ ((z 0 + z 1 : ℤ) : ℝ) := by
        push_cast
        simp only [intCast_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val] at hr
        linarith
      exact Int.cast_le.mp hr'
    rw [mem_evenSumTetrahedronVertices]
    by_cases ha : z 0 = 0
    · by_cases hb : z 1 = 0
      · have hc : z 2 = 0 := by omega
        left; ext i; fin_cases i <;> assumption
      · have hb1 : z 1 = 1 := by omega
        have hc1 : z 2 = 1 := by omega
        right; right; right; ext i; fin_cases i <;> assumption
    · have ha1 : z 0 = 1 := by omega
      by_cases hb : z 1 = 0
      · have hc1 : z 2 = 1 := by omega
        right; right; left; ext i; fin_cases i <;> assumption
      · have hb1 : z 1 = 1 := by omega
        have hc0 : z 2 = 0 := by omega
        right; left; ext i; fin_cases i <;> assumption
  · intro hz
    rw [evenSumTetrahedron_def]
    exact subset_convexHull ℝ _ ⟨z, hz, rfl⟩

/-- Every integer lattice point inside `LatticePolytope.evenSumTetrahedron` has even coordinate
sum. -/
theorem even_sum_of_mem_evenSumTetrahedron {z : Fin 3 → ℤ}
    (hz : intCast z ∈ evenSumTetrahedron) : Even (∑ i, z i) :=
  ((mem_evenSumTetrahedronVertices_iff_binary_even z).mp
    (mem_evenSumTetrahedron_intCast_iff.mp hz)).2

/-- For every integer $k \ge 2$, the vector $(1, 1, 1) \in \mathbb{Z}^3$ lies in the dilation
$k \cdot T$ of the even-sum tetrahedron, since $(1/k, 1/k, 1/k)$ is a convex combination of its
four vertices with weights $1 - 3/(2k), 1/(2k), 1/(2k), 1/(2k)$. -/
theorem ones_mem_smul_evenSumTetrahedron {k : ℕ} (hk : 2 ≤ k) :
    intCast (![1, 1, 1] : Fin 3 → ℤ) ∈ (k : ℝ) • evenSumTetrahedron := by
  let p : Fin 4 → (Fin 3 → ℝ) := fun j ↦
    match j with
    | 0 => intCast ![0, 0, 0]
    | 1 => intCast ![1, 1, 0]
    | 2 => intCast ![1, 0, 1]
    | 3 => intCast ![0, 1, 1]
  let w : Fin 4 → ℝ := fun j ↦
    if j = 0 then 1 - 3 / (2 * (k : ℝ)) else 1 / (2 * (k : ℝ))
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hp : ∀ j ∈ (Finset.univ : Finset (Fin 4)), p j ∈ evenSumTetrahedron := by
    intro j _
    rw [evenSumTetrahedron_def]
    refine subset_convexHull ℝ _ ?_
    fin_cases j
    · exact ⟨![0, 0, 0], by simp, rfl⟩
    · exact ⟨![1, 1, 0], by simp, rfl⟩
    · exact ⟨![1, 0, 1], by simp, rfl⟩
    · exact ⟨![0, 1, 1], by simp, rfl⟩
  have hw0 : ∀ j ∈ (Finset.univ : Finset (Fin 4)), 0 ≤ w j := by
    intro j _
    dsimp only [w]
    split_ifs
    · rw [sub_nonneg, div_le_one (by positivity)]; linarith
    · positivity
  have hw1 : ∑ j : Fin 4, w j = 1 := by
    rw [Fin.sum_univ_four]
    simp only [w, Fin.isValue, ↓reduceIte, Fin.reduceEq]
    ring
  have hconv : Convex ℝ evenSumTetrahedron := by
    rw [evenSumTetrahedron_def]
    exact convex_convexHull ℝ _
  have hmem : (∑ j : Fin 4, w j • p j) ∈ evenSumTetrahedron :=
    hconv.sum_mem hw0 hw1 hp
  refine ⟨∑ j : Fin 4, w j • p j, hmem, ?_⟩
  funext i
  fin_cases i <;> simp [p, w, Fin.sum_univ_four, intCast_apply] <;> field_simp [hkpos.ne'] <;> ring

/-- The vector $(1, 1, 1) \in \mathbb{Z}^3$ lies in the second dilation $2 \cdot T$ of the
even-sum tetrahedron, since $(1/2, 1/2, 1/2)$ is the barycenter of its four vertices. -/
theorem ones_mem_two_smul_evenSumTetrahedron :
    intCast (![1, 1, 1] : Fin 3 → ℤ) ∈ (2 : ℝ) • evenSumTetrahedron := by
  simpa using ones_mem_smul_evenSumTetrahedron (k := 2) le_rfl

/-- `LatticePolytope.evenSumTetrahedron` fails `HasIntegerDecompAt` at every dilation $k \ge 2$,
because $(1, 1, 1) \in k T \cap \mathbb{Z}^3$ has odd coordinate sum while every lattice point in
$T$ has even coordinate sum. -/
theorem evenSumTetrahedron_not_hasIntegerDecompAt {k : ℕ} (hk : 2 ≤ k) :
    ¬ HasIntegerDecompAt evenSumTetrahedron k := by
  intro hidp
  obtain ⟨v, hvP, hvsum⟩ := hasIntegerDecompAt_iff.mp hidp ![1, 1, 1]
    (mem_latticeSet.mpr (ones_mem_smul_evenSumTetrahedron hk))
  have hsum_even : Even (∑ i : Fin 3, (![1, 1, 1] : Fin 3 → ℤ) i) := by
    rw [← hvsum]
    simp_rw [Finset.sum_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_induction (fun j ↦ ∑ i : Fin 3, v j i) Even
      (fun _ _ ha hb ↦ ha.add hb) ⟨0, rfl⟩ fun j _ ↦ ?_
    exact even_sum_of_mem_evenSumTetrahedron (mem_latticeSet_one_iff.mp (hvP j))
  rw [Fin.sum_univ_three] at hsum_even
  rcases hsum_even with ⟨r, hr⟩
  norm_num at hr
  omega

/-- `LatticePolytope.evenSumTetrahedron` does not satisfy `LatticePolytope.IsIDP`. -/
theorem not_isIDP_evenSumTetrahedron : ¬ IsIDP evenSumTetrahedron :=
  fun hidp ↦ evenSumTetrahedron_not_hasIntegerDecompAt (k := 2) le_rfl
    (hidp.hasIntegerDecompAt isLatticePolytope_evenSumTetrahedron.convex 2)

/-- `LatticePolytope.evenSumTetrahedron` does not have the integer decomposition property. -/
theorem not_hasIntegerDecomposition_evenSumTetrahedron :
    ¬ HasIntegerDecomposition evenSumTetrahedron :=
  fun hidp ↦ evenSumTetrahedron_not_hasIntegerDecompAt (k := 2) le_rfl (hidp 2)

/-- There exists a symmetric lattice polytope in $\mathbb{R}^3$ lying in the nonnegative orthant
that fails `LatticePolytope.IsIDP`. -/
theorem exists_symmetric_latticePolytope_not_isIDP :
    ∃ P : Set (Fin 3 → ℝ),
      IsLatticePolytope P ∧ IsSymmetric P ∧ (∀ x ∈ P, ∀ i, 0 ≤ x i) ∧ ¬ IsIDP P :=
  ⟨evenSumTetrahedron, isLatticePolytope_evenSumTetrahedron, isSymmetric_evenSumTetrahedron,
    fun _ hx i ↦ nonneg_of_mem_evenSumTetrahedron hx i, not_isIDP_evenSumTetrahedron⟩

/-- There exists a symmetric lattice polytope in $\mathbb{R}^3$ lying in the nonnegative orthant
that fails the integer decomposition property. -/
theorem exists_symmetric_latticePolytope_not_hasIntegerDecomposition :
    ∃ P : Set (Fin 3 → ℝ),
      IsLatticePolytope P ∧ IsSymmetric P ∧ (∀ x ∈ P, ∀ i, 0 ≤ x i) ∧
        ¬ HasIntegerDecomposition P :=
  ⟨evenSumTetrahedron, isLatticePolytope_evenSumTetrahedron, isSymmetric_evenSumTetrahedron,
    fun _ hx i ↦ nonneg_of_mem_evenSumTetrahedron hx i,
    not_hasIntegerDecomposition_evenSumTetrahedron⟩

end EvenSumTetrahedron

end LatticePolytope
