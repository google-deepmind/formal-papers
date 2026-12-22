module

public import PaperLib.Geometry.SpherePacking.ClosePackingLattice
public import PaperLib.Geometry.SpherePacking.HarborthBound

/-!
# Hexagonal-Ball Penny Graphs and Exact Attainment of Harborth's Bound

Constructs the radius-`k` hexagonal-ball penny graph `hexBallGraph k` on the planar hexagonal
close-packing lattice `planarHexLattice`, proves that it is a planar penny graph with
`3k² + 3k + 1` vertices and `9k² + 3k` edges, and verifies exact equality in Harborth's bound
together with strict-inequality and equality witnesses.

## Main declarations

- **Hexagonal ball penny graphs**: `EuclideanGeometry.hexBallCoords`,
  `EuclideanGeometry.mem_hexBallCoords_iff`, `EuclideanGeometry.hexBallGraph`,
  `EuclideanGeometry.isPlanarPennyGraph_hexBallGraph`,
  `EuclideanGeometry.card_hexBallCoords`, `EuclideanGeometry.ncard_edgeSet_hexBallGraph`,
  `EuclideanGeometry.harborth_attained_hexBallGraph`.
- **Witnesses**: `EuclideanGeometry.exists_harborth_strict_lt`,
  `EuclideanGeometry.exists_harborth_equality`.

## References

* Cédric Lorand, *K5 and K3,3 are Toroidal Penny Graphs*, arXiv:2410.10673 (2024) (source
  licensed under CC0 1.0).
-/

@[expose] public section

namespace EuclideanGeometry

open Function Metric Set SimpleGraph
open scoped Real

/-! ### 1. Hexagonal-ball coordinates and penny graph realization -/

section HexagonalBall

/-- Integer lattice coordinates of the radius-`k` hexagonal ball in the planar hexagonal lattice
`planarHexLattice`, defined by `|z 0| ≤ k`, `|z 1| ≤ k`, and `|z 0 + z 1| ≤ k`. -/
def hexBallCoords (k : ℕ) : Finset (Fin 2 → ℤ) :=
  (((Finset.Icc (-(k : ℤ)) k) ×ˢ (Finset.Icc (-(k : ℤ)) k)).image (fun p ↦ ![p.1, p.2])).filter
    fun z ↦ |z 0 + z 1| ≤ (k : ℤ)

/-- Definitional unfolding of `EuclideanGeometry.hexBallCoords`. -/
theorem hexBallCoords_def (k : ℕ) :
    hexBallCoords k =
      (((Finset.Icc (-(k : ℤ)) k) ×ˢ (Finset.Icc (-(k : ℤ)) k)).image
          (fun p ↦ ![p.1, p.2])).filter
        fun z ↦ |z 0 + z 1| ≤ (k : ℤ) := rfl

/-- Membership characterization for `EuclideanGeometry.hexBallCoords`. -/
@[simp, grind =]
theorem mem_hexBallCoords_iff {k : ℕ} {z : Fin 2 → ℤ} :
    z ∈ hexBallCoords k ↔ |z 0| ≤ k ∧ |z 1| ≤ k ∧ |z 0 + z 1| ≤ k := by
  simp only [hexBallCoords_def, Finset.mem_filter, Finset.mem_image, Finset.mem_product,
    Finset.mem_Icc, Prod.exists]
  constructor
  · rintro ⟨⟨a, b, ⟨ha, hb⟩, rfl⟩, hab⟩
    exact ⟨abs_le.mpr ha, abs_le.mpr hb, hab⟩
  · rintro ⟨h0, h1, h01⟩
    refine ⟨⟨z 0, z 1, ⟨abs_le.mp h0, abs_le.mp h1⟩, ?_⟩, h01⟩
    ext i; fin_cases i <;> rfl

/-- The radius-`k` hexagonal-ball penny graph on `hexBallCoords k`. -/
def hexBallGraph (k : ℕ) : SimpleGraph (hexBallCoords k) where
  Adj u v := (u.val - v.val) 0 ^ 2 + (u.val - v.val) 0 * (u.val - v.val) 1 +
      (u.val - v.val) 1 ^ 2 = 1
  symm.symm u v h := by
    have h0 : (v.val - u.val) 0 = -(u.val - v.val) 0 := by simp
    have h1 : (v.val - u.val) 1 = -(u.val - v.val) 1 := by simp
    rw [h0, h1]; linarith
  loopless.irrefl u h := by simp at h

/-- Adjacency characterization for `EuclideanGeometry.hexBallGraph`. -/
@[simp, grind =]
theorem hexBallGraph_adj {k : ℕ} {u v : hexBallCoords k} :
    (hexBallGraph k).Adj u v ↔
      (u.val - v.val) 0 ^ 2 + (u.val - v.val) 0 * (u.val - v.val) 1 + (u.val - v.val) 1 ^ 2 =
          1 := Iff.rfl

private theorem norm_sq_planarHexMatrix_ball (z : Fin 2 → ℤ) :
    ‖euclideanLatticePoint planarHexMatrix z‖ ^ 2 =
      4 * (((z 0) ^ 2 + z 0 * z 1 + (z 1) ^ 2 : ℤ) : ℝ) := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, planarHexMatrix_def]
  simp only [euclideanLatticePoint_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
    Matrix.of_apply, Real.norm_eq_abs, sq_abs]
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  push_cast; nlinarith

/-- Every `hexBallGraph k` is a planar penny graph realized on `planarHexLattice`. -/
theorem isPlanarPennyGraph_hexBallGraph (k : ℕ) : IsPlanarPennyGraph (hexBallGraph k) := by
  let f : hexBallCoords k → EuclideanSpace ℝ (Fin 2) := fun u ↦
    euclideanLatticePoint planarHexMatrix u.val
  have hinj : Function.Injective f :=
    (euclideanLatticePoint_injective det_planarHexMatrix_ne_zero).comp Subtype.val_injective
  have hpack := isSpherePacking_planarHexLattice
  refine ⟨1, f, zero_lt_one, hinj, ?_, ?_⟩
  · intro u v huv
    exact hpack.dist_le ⟨u.val, rfl⟩ ⟨v.val, rfl⟩ (hinj.ne huv)
  · intro u v
    constructor
    · intro hadj
      refine ⟨(hexBallGraph k).ne_of_adj hadj, ?_⟩
      have hsq : dist (f u) (f v) ^ 2 = 4 := by
        rw [dist_eq_norm, ← euclideanLatticePoint_sub, norm_sq_planarHexMatrix_ball]
        have hadj' :
            ((u.val - v.val) 0 ^ 2 + (u.val - v.val) 0 * (u.val - v.val) 1 +
                (u.val - v.val) 1 ^ 2 : ℤ) = 1 :=
          hadj
        rw [hadj']; norm_num
      nlinarith [dist_nonneg (x := f u) (y := f v)]
    · rintro ⟨_, hd⟩
      have hsq : dist (f u) (f v) ^ 2 = 4 := by rw [hd]; norm_num
      rw [dist_eq_norm, ← euclideanLatticePoint_sub, norm_sq_planarHexMatrix_ball] at hsq
      have h1 :
          (((u.val - v.val) 0 ^ 2 + (u.val - v.val) 0 * (u.val - v.val) 1 +
            (u.val - v.val) 1 ^ 2 : ℤ) : ℝ) = 1 := by
        linarith
      rw [hexBallGraph_adj]
      exact_mod_cast h1

/-! ### 2. Exact vertex/edge counts and attainment of Harborth's bound -/

private lemma hexBallCoords_eq_biUnion (k : ℕ) :
    hexBallCoords k = (Finset.Icc (-(k : ℤ)) k).biUnion fun b ↦
      (Finset.Icc (max (-(k : ℤ)) (-k - b)) (min (k : ℤ) (k - b))).image fun a ↦ ![a, b] := by
  ext z
  simp only [mem_hexBallCoords_iff, Finset.mem_biUnion, Finset.mem_image, Finset.mem_Icc,
    abs_le]
  constructor
  · rintro ⟨⟨h0l, h0u⟩, ⟨h1l, h1u⟩, ⟨h01l, h01u⟩⟩
    refine ⟨z 1, ⟨h1l, h1u⟩, z 0, ⟨max_le h0l (by linarith), le_min h0u (by linarith)⟩, ?_⟩
    ext i; fin_cases i <;> rfl
  · rintro ⟨b, ⟨hb1, hb2⟩, a, ⟨ha1, ha2⟩, rfl⟩
    refine ⟨⟨(le_max_left _ _).trans ha1, ha2.trans (min_le_left _ _)⟩, ⟨hb1, hb2⟩,
      ⟨?_, ?_⟩⟩ <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    · linarith [(le_max_right (-(k : ℤ)) (-k - b)).trans ha1]
    · linarith [ha2.trans (min_le_right (k : ℤ) (k - b))]

private lemma hexBallCoords_card_sum (k : ℕ) :
    (hexBallCoords k).card = ∑ b ∈ Finset.Icc (-(k : ℤ)) k, (2 * k + 1 - b.natAbs) := by
  rw [hexBallCoords_eq_biUnion, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun b hb ↦ ?_
    rw [Finset.card_image_of_injective _ fun a₁ a₂ hEq ↦ by
      simpa using congrFun hEq 0]
    rw [Finset.mem_Icc] at hb
    rw [Int.card_Icc]
    omega
  · intro b₁ _ b₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    rintro z hz1 hz2
    obtain ⟨a₁, _, rfl⟩ := Finset.mem_image.mp hz1
    obtain ⟨a₂, _, hEq⟩ := Finset.mem_image.mp hz2
    exact hne (by simpa using (congrFun hEq 1).symm)

/-- Exact vertex count of `EuclideanGeometry.hexBallCoords k`: `3k² + 3k + 1`. -/
theorem card_hexBallCoords (k : ℕ) : (hexBallCoords k).card = 3 * k ^ 2 + 3 * k + 1 := by
  rw [hexBallCoords_card_sum]
  induction k with
  | zero => simp
  | succ m ih =>
    have hsplit : Finset.Icc (-((m + 1 : ℕ) : ℤ)) ((m + 1 : ℕ) : ℤ) =
        insert (-((m + 1 : ℕ) : ℤ))
          (insert ((m + 1 : ℕ) : ℤ) (Finset.Icc (-(m : ℤ)) m)) := by
      ext b; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
    rw [hsplit, Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp)]
    have hcongr : ∑ b ∈ Finset.Icc (-(m : ℤ)) m, (2 * (m + 1) + 1 - b.natAbs) =
        ∑ b ∈ Finset.Icc (-(m : ℤ)) m, ((2 * m + 1 - b.natAbs) + 2) := by
      refine Finset.sum_congr rfl fun b hb ↦ ?_
      rw [Finset.mem_Icc] at hb
      omega
    have hcard_Icc : (Finset.Icc (-(m : ℤ)) m).card = 2 * m + 1 := by
      rw [Int.card_Icc]; omega
    rw [hcongr, Finset.sum_add_distrib, ih, Finset.sum_const, hcard_Icc, smul_eq_mul]
    have hnat1 : ((-((m + 1 : ℕ) : ℤ)).natAbs) = m + 1 := by omega
    have hnat2 : (((m + 1 : ℕ) : ℤ).natAbs) = m + 1 := by omega
    rw [hnat1, hnat2]
    have hsub : 2 * (m + 1) + 1 - (m + 1) = m + 2 := by omega
    rw [hsub]
    ring

private lemma hex_quad_eq_one_iff (z : Fin 2 → ℤ) :
    z 0 ^ 2 + z 0 * z 1 + z 1 ^ 2 = 1 ↔
      z ∈ ({![1, 0], ![-1, 0], ![0, 1], ![0, -1], ![1, -1], ![-1, 1]} : Finset (Fin 2 → ℤ)) := by
  constructor
  · intro h
    have h2 : (z 0 + z 1) ^ 2 + z 0 ^ 2 + z 1 ^ 2 = 2 := by linarith
    have hz0_sq : z 0 ^ 2 ≤ 2 := by nlinarith [sq_nonneg (z 0 + z 1), sq_nonneg (z 1)]
    have hz1_sq : z 1 ^ 2 ≤ 2 := by nlinarith [sq_nonneg (z 0 + z 1), sq_nonneg (z 0)]
    have hz0 : z 0 = -1 ∨ z 0 = 0 ∨ z 0 = 1 := by
      have : -1 ≤ z 0 ∧ z 0 ≤ 1 := ⟨by nlinarith, by nlinarith⟩
      omega
    have hz1 : z 1 = -1 ∨ z 1 = 0 ∨ z 1 = 1 := by
      have : -1 ≤ z 1 ∧ z 1 ≤ 1 := ⟨by nlinarith, by nlinarith⟩
      omega
    have hz_pair : z = ![z 0, z 1] := by ext i; fin_cases i <;> rfl
    rw [hz_pair]
    rcases hz0 with h0 | h0 | h0 <;> rcases hz1 with h1 | h1 | h1 <;>
      rw [h0, h1] at h ⊢ <;> norm_num at h <;> decide
  · intro h
    fin_cases h <;> decide

private lemma card_hexBallCoords_shift_dir1 (k : ℕ) :
    ((hexBallCoords k).filter fun z ↦ z + ![1, 0] ∈ hexBallCoords k).card = 3 * k ^ 2 + k := by
  have hfilt : (hexBallCoords k).filter (fun z ↦ z + ![1, 0] ∈ hexBallCoords k) =
      (Finset.Icc (-(k : ℤ)) k).biUnion fun b ↦
        (Finset.Icc (max (-(k : ℤ)) (-k - b)) (min (k : ℤ) (k - b) - 1)).image
          fun a ↦ ![a, b] := by
    ext z
    simp only [Finset.mem_filter, mem_hexBallCoords_iff, Finset.mem_biUnion, Finset.mem_image,
      Finset.mem_Icc, abs_le]
    constructor
    · rintro ⟨⟨⟨h0l, h0u⟩, ⟨h1l, h1u⟩, ⟨h01l, h01u⟩⟩,
        ⟨⟨_, h0u'⟩, _, ⟨_, h01u'⟩⟩⟩
      simp only [Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at h0u' h01u'
      refine ⟨z 1, ⟨h1l, h1u⟩, z 0, ⟨max_le h0l (by linarith), le_sub_iff_add_le.mpr
        (le_min h0u' (by linarith))⟩, ?_⟩
      ext i; fin_cases i <;> rfl
    · rintro ⟨b, ⟨hb1, hb2⟩, a, ⟨ha1, ha2⟩, rfl⟩
      have ha_min : a + 1 ≤ min (k : ℤ) (k - b) := le_sub_iff_add_le.mp ha2
      simp only [Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      refine ⟨⟨⟨(le_max_left _ _).trans ha1, ha2.trans (by linarith [min_le_left (k : ℤ) (k - b)])⟩,
        ⟨hb1, hb2⟩, ⟨by linarith [(le_max_right (-(k : ℤ)) (-k - b)).trans ha1],
          by linarith [ha_min.trans (min_le_right (k : ℤ) (k - b))]⟩⟩,
        ⟨⟨by linarith [(le_max_left (-(k : ℤ)) (-k - b)).trans ha1],
          ha_min.trans (min_le_left _ _)⟩, ⟨by simpa using hb1, by simpa using hb2⟩,
          ⟨by linarith [(le_max_right (-(k : ℤ)) (-k - b)).trans ha1],
            by linarith [ha_min.trans (min_le_right (k : ℤ) (k - b))]⟩⟩⟩
  rw [hfilt, Finset.card_biUnion]
  · have hslice : ∀ b ∈ Finset.Icc (-(k : ℤ)) k,
        ((Finset.Icc (max (-(k : ℤ)) (-k - b)) (min (k : ℤ) (k - b) - 1)).image
          fun a ↦ ![a, b]).card = 2 * k - b.natAbs := fun b hb ↦ by
      rw [Finset.card_image_of_injective _ fun a₁ a₂ hEq ↦ by simpa using congrFun hEq 0,
        Int.card_Icc]
      rw [Finset.mem_Icc] at hb
      omega
    rw [Finset.sum_congr rfl hslice]
    have hsum_full := (card_hexBallCoords k).symm.trans (hexBallCoords_card_sum k)
    have hcongr : ∑ b ∈ Finset.Icc (-(k : ℤ)) k, (2 * k + 1 - b.natAbs) =
        ∑ b ∈ Finset.Icc (-(k : ℤ)) k, ((2 * k - b.natAbs) + 1) :=
      Finset.sum_congr rfl fun b hb ↦ by rw [Finset.mem_Icc] at hb; omega
    have hcard_Icc : (Finset.Icc (-(k : ℤ)) k).card = 2 * k + 1 := by
      rw [Int.card_Icc]; omega
    rw [hcongr, Finset.sum_add_distrib, Finset.sum_const, hcard_Icc, smul_eq_mul, mul_one]
      at hsum_full
    omega
  · intro b₁ _ b₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    rintro z hz1 hz2
    obtain ⟨a₁, _, rfl⟩ := Finset.mem_image.mp hz1
    obtain ⟨a₂, _, hEq⟩ := Finset.mem_image.mp hz2
    exact hne (by simpa using (congrFun hEq 1).symm)

/-- Exact edge count of `EuclideanGeometry.hexBallGraph k`: `9k² + 3k`. -/
theorem ncard_edgeSet_hexBallGraph (k : ℕ) :
    (hexBallGraph k).edgeSet.ncard = 9 * k ^ 2 + 3 * k := by
  classical
  rw [← coe_edgeFinset, Set.ncard_coe_finset]
  let dir1 : Fin 2 → ℤ := ![1, 0]
  let dir2 : Fin 2 → ℤ := ![0, 1]
  let dir3 : Fin 2 → ℤ := ![1, -1]
  let dirs : Finset (Fin 2 → ℤ) := {dir1, dir2, dir3}
  let shiftSet (d : Fin 2 → ℤ) : Finset (Fin 2 → ℤ) :=
    (hexBallCoords k).filter fun z ↦ z + d ∈ hexBallCoords k
  let edgePairs : Finset ((Fin 2 → ℤ) × (Fin 2 → ℤ)) :=
    dirs.biUnion fun d ↦ (shiftSet d).image fun z ↦ (z, d)
  have hneg_not : ∀ d ∈ dirs, -d ∉ dirs := by decide
  have hbij : edgePairs.card = (hexBallGraph k).edgeFinset.card := by
    refine Finset.card_bij (fun p hp ↦ ?_) ?_ ?_ ?_
    · have hp_mem := Finset.mem_biUnion.mp hp
      let z := p.1
      let d := p.2
      have hzd : z ∈ hexBallCoords k ∧ z + d ∈ hexBallCoords k := by
        obtain ⟨d', _, hp'⟩ := hp_mem
        obtain ⟨z', hz', rfl⟩ := Finset.mem_image.mp hp'
        exact ⟨(Finset.mem_filter.mp hz').1, (Finset.mem_filter.mp hz').2⟩
      exact s(⟨z + d, hzd.2⟩, ⟨z, hzd.1⟩)
    · intro p hp
      obtain ⟨d, hd, hp'⟩ := Finset.mem_biUnion.mp hp
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hp'
      rw [mem_edgeFinset, mem_edgeSet, hexBallGraph_adj, hex_quad_eq_one_iff]
      simp only [add_sub_cancel_left]
      exact (by decide : dirs ⊆ {![1, 0], ![-1, 0], ![0, 1], ![0, -1], ![1, -1], ![-1, 1]}) hd
    · intro p₁ hp₁ p₂ hp₂ hEq
      obtain ⟨d₁, hd₁, hp₁'⟩ := Finset.mem_biUnion.mp hp₁
      obtain ⟨z₁, hz₁, rfl⟩ := Finset.mem_image.mp hp₁'
      obtain ⟨d₂, hd₂, hp₂'⟩ := Finset.mem_biUnion.mp hp₂
      obtain ⟨z₂, hz₂, rfl⟩ := Finset.mem_image.mp hp₂'
      rcases Sym2.eq_iff.mp hEq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have hz : z₁ = z₂ := congrArg Subtype.val h2
        have hd : d₁ = d₂ := by
          have := congrArg Subtype.val h1
          dsimp only at this
          rw [hz] at this
          exact add_left_cancel this
        exact Prod.ext hz hd
      · exfalso
        have h1' := congrArg Subtype.val h1
        have h2' := congrArg Subtype.val h2
        dsimp only at h1' h2'
        have hneg : d₁ = -d₂ := by
          calc d₁ = (z₁ + d₁) - z₁ := by abel
            _ = z₂ - (z₂ + d₂) := by rw [h1', h2']
            _ = -d₂ := by abel
        exact hneg_not _ hd₂ (hneg ▸ hd₁)
    · intro e he
      induction e using Sym2.ind with | _ u v =>
      rw [mem_edgeFinset, mem_edgeSet, hexBallGraph_adj, hex_quad_eq_one_iff] at he
      have hsub : ∀ z ∈ ({![1, 0], ![-1, 0], ![0, 1], ![0, -1], ![1, -1], ![-1, 1]} :
          Finset (Fin 2 → ℤ)), z ∈ dirs ∨ -z ∈ dirs := by decide
      rcases (by simpa [neg_sub] using hsub (u.val - v.val) he) with huv | hvu
      · refine ⟨(v.val, u.val - v.val), Finset.mem_biUnion.mpr ⟨_, huv,
          Finset.mem_image.mpr ⟨v.val, Finset.mem_filter.mpr ⟨v.property, by simp⟩, rfl⟩⟩, ?_⟩
        simp only [add_sub_cancel, Subtype.coe_eta]
      · refine ⟨(u.val, v.val - u.val), Finset.mem_biUnion.mpr ⟨_, hvu,
          Finset.mem_image.mpr ⟨u.val, Finset.mem_filter.mpr ⟨u.property, by simp⟩, rfl⟩⟩, ?_⟩
        simp only [add_sub_cancel, Subtype.coe_eta, Sym2.eq_swap]
  rw [← hbij, Finset.card_biUnion]
  · have hcard_img : ∀ d ∈ dirs,
        ((shiftSet d).image fun z ↦ (z, d)).card = (shiftSet d).card := fun d _ ↦
      Finset.card_image_of_injective _ fun x y h ↦ (Prod.ext_iff.mp h).1
    have hdirs_card : (∑ d ∈ dirs, ((shiftSet d).image fun z ↦ (z, d)).card) =
        (shiftSet dir1).card + (shiftSet dir2).card + (shiftSet dir3).card := by
      rw [Finset.sum_congr rfl hcard_img]
      have h12 : dir1 ≠ dir2 := by decide
      have h13 : dir1 ≠ dir3 := by decide
      have h23 : dir2 ≠ dir3 := by decide
      rw [show dirs = insert dir1 (insert dir2 {dir3}) from rfl,
        Finset.sum_insert (by simp [h12, h13]), Finset.sum_insert (by simp [h23]),
        Finset.sum_singleton]
      ring
    have hcard12 : (shiftSet dir2).card = (shiftSet dir1).card := by
      let sw : (Fin 2 → ℤ) → (Fin 2 → ℤ) := fun z ↦ ![z 1, z 0]
      have hsw : ∀ z ∈ hexBallCoords k, sw z ∈ hexBallCoords k := fun z hz ↦ by
        rw [mem_hexBallCoords_iff] at hz ⊢
        exact ⟨by simpa [sw] using hz.2.1, by simpa [sw] using hz.1,
          by simpa [sw, add_comm] using hz.2.2⟩
      have hsw_inv : ∀ z, sw (sw z) = z := fun z ↦ by ext i; fin_cases i <;> rfl
      refine Finset.card_bij (fun z _ ↦ sw z)
        (fun z hz ↦ by
          rw [Finset.mem_filter] at hz ⊢
          refine ⟨hsw z hz.1, ?_⟩
          have hadd : sw (z + dir2) = sw z + dir1 := by
            ext i; fin_cases i <;> rfl
          rw [← hadd]
          exact hsw _ hz.2)
        (fun z₁ _ z₂ _ hEq ↦ by rw [← hsw_inv z₁, hEq, hsw_inv])
        (fun z hz ↦ ⟨sw z, Finset.mem_filter.mpr ⟨hsw z (Finset.mem_filter.mp hz).1, by
          have hadd : sw z + dir2 = sw (z + dir1) := by
            ext i; fin_cases i <;> rfl
          rw [hadd]
          exact hsw _ (Finset.mem_filter.mp hz).2⟩, hsw_inv z⟩)
    have hcard13 : (shiftSet dir3).card = (shiftSet dir1).card := by
      let sh : (Fin 2 → ℤ) → (Fin 2 → ℤ) := fun z ↦ ![z 0, -(z 0 + z 1)]
      have hsh : ∀ z ∈ hexBallCoords k, sh z ∈ hexBallCoords k := fun z hz ↦ by
        rw [mem_hexBallCoords_iff] at hz ⊢
        refine ⟨by simpa [sh] using hz.1, ?_, ?_⟩
        · have h01 : |-(z 0 + z 1)| ≤ k := by rw [abs_neg]; exact hz.2.2
          simpa [sh] using h01
        · have hsum : sh z 0 + sh z 1 = -z 1 := by simp [sh]
          rw [hsum, abs_neg]; exact hz.2.1
      have hsh_inv : ∀ z, sh (sh z) = z := fun z ↦ by ext i; fin_cases i <;> simp [sh]
      refine Finset.card_bij (fun z _ ↦ sh z)
        (fun z hz ↦ by
          rw [Finset.mem_filter] at hz ⊢
          refine ⟨hsh z hz.1, ?_⟩
          have hadd : sh (z + dir3) = sh z + dir1 := by
            funext i
            match i with
            | 0 => rfl
            | 1 => change -((z 0 + 1) + (z 1 + -1)) = -(z 0 + z 1) + 0; ring
          rw [← hadd]
          exact hsh _ hz.2)
        (fun z₁ _ z₂ _ hEq ↦ by rw [← hsh_inv z₁, hEq, hsh_inv])
        (fun z hz ↦ ⟨sh z, Finset.mem_filter.mpr ⟨hsh z (Finset.mem_filter.mp hz).1, by
          have hadd : sh z + dir3 = sh (z + dir1) := by
            funext i
            match i with
            | 0 => rfl
            | 1 => change -(z 0 + z 1) + -1 = -((z 0 + 1) + (z 1 + 0)); ring
          rw [hadd]
          exact hsh _ (Finset.mem_filter.mp hz).2⟩, hsh_inv z⟩)
    rw [hdirs_card, hcard12, hcard13, card_hexBallCoords_shift_dir1]
    ring
  · intro d₁ _ d₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    rintro p hp1 hp2
    obtain ⟨_, _, hEq1⟩ := Finset.mem_image.mp hp1
    obtain ⟨_, _, hEq2⟩ := Finset.mem_image.mp hp2
    exact hne (congrArg Prod.snd (hEq1.trans hEq2.symm))

/-- Exact attainment of Harborth's bound (real and floor forms) on every `hexBallGraph k`. -/
theorem harborth_attained_hexBallGraph (k : ℕ) :
    ((hexBallGraph k).edgeSet.ncard : ℝ) =
        3 * (Nat.card (hexBallCoords k) : ℝ) -
          Real.sqrt (12 * (Nat.card (hexBallCoords k) : ℝ) - 3) ∧
      (hexBallGraph k).edgeSet.ncard =
        ⌊3 * (Nat.card (hexBallCoords k) : ℝ) -
          Real.sqrt (12 * (Nat.card (hexBallCoords k) : ℝ) - 3)⌋₊ := by
  have hV : Nat.card (hexBallCoords k) = 3 * k ^ 2 + 3 * k + 1 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_coe, card_hexBallCoords]
  have hE : (hexBallGraph k).edgeSet.ncard = 9 * k ^ 2 + 3 * k := ncard_edgeSet_hexBallGraph k
  have hrad : 12 * (Nat.card (hexBallCoords k) : ℝ) - 3 = ((6 * (k : ℝ) + 3) ^ 2) := by
    rw [hV]; push_cast; ring
  have hsqrt : Real.sqrt (12 * (Nat.card (hexBallCoords k) : ℝ) - 3) = 6 * (k : ℝ) + 3 := by
    rw [hrad, Real.sqrt_sq (by positivity)]
  have hreal : ((hexBallGraph k).edgeSet.ncard : ℝ) =
      3 * (Nat.card (hexBallCoords k) : ℝ) -
        Real.sqrt (12 * (Nat.card (hexBallCoords k) : ℝ) - 3) := by
    rw [hsqrt, hV, hE]; push_cast; ring
  refine ⟨hreal, ?_⟩
  rw [← hreal, Nat.floor_natCast]

/-- Witness of strict inequality in Harborth's bound (`C₄` has `4` vertices and `4 < 12 - √45`). -/
theorem exists_harborth_strict_lt :
    ∃ (V : Type) (_ : Finite V) (_ : Nonempty V) (G : SimpleGraph V),
      IsPlanarPennyGraph G ∧
        (G.edgeSet.ncard : ℝ) <
          3 * (Nat.card V : ℝ) - Real.sqrt (12 * (Nat.card V : ℝ) - 3) := by
  let f : Fin 4 → EuclideanSpace ℝ (Fin 2)
    | 0 => WithLp.toLp 2 ![0, 0]
    | 1 => WithLp.toLp 2 ![2, 0]
    | 2 => WithLp.toLp 2 ![2, 2]
    | 3 => WithLp.toLp 2 ![0, 2]
  let G : SimpleGraph (Fin 4) := SimpleGraph.fromRel fun i j ↦
    (i.val + 1) % 4 = j.val
  have hpenny : IsPlanarPennyGraph G := by
    refine ⟨1, f, zero_lt_one, ?_, ?_, ?_⟩
    · intro i j hEq
      fin_cases i <;> fin_cases j
      all_goals
        first
        | rfl
        | (exfalso
           have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) hEq
           have h1 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) hEq
           simp [f] at h0 h1)
    · intro i j hij
      have hsq : (2 : ℝ) ^ 2 ≤ dist (f i) (f j) ^ 2 := by
        rw [dist_eq_norm, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        fin_cases i <;> fin_cases j
        all_goals
          first
          | exact absurd rfl hij
          | simp [f]
      nlinarith [dist_nonneg (x := f i) (y := f j)]
    · intro i j
      have hsq : ∀ a b : Fin 4, dist (f a) (f b) = 2 ↔ dist (f a) (f b) ^ 2 = 4 := fun a b ↦
        ⟨fun h ↦ by rw [h]; norm_num, fun h ↦ by nlinarith [dist_nonneg (x := f a) (y := f b)]⟩
      rw [mul_one, hsq i j, dist_eq_norm, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      fin_cases i <;> fin_cases j <;> simp [G, f] <;> norm_num
  have h4 : G.edgeSet.ncard = 4 := by
    rw [← coe_edgeFinset, Set.ncard_coe_finset]
    decide
  refine ⟨Fin 4, inferInstance, inferInstance, G, hpenny, ?_⟩
  rw [h4, Nat.card_fin]
  have hsqrt : Real.sqrt (12 * (4 : ℝ) - 3) < 7 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  norm_num at hsqrt ⊢
  linarith

/-- Positive witness of exact equality in Harborth's bound (`hexBallGraph 1`: `7` vertices,
`12` edges). -/
theorem exists_harborth_equality :
    ∃ (V : Type) (_ : Finite V) (_ : Nonempty V) (G : SimpleGraph V),
      IsPlanarPennyGraph G ∧
        (G.edgeSet.ncard : ℝ) =
          3 * (Nat.card V : ℝ) - Real.sqrt (12 * (Nat.card V : ℝ) - 3) :=
  ⟨hexBallCoords 1, inferInstance, ⟨⟨0, by simp⟩⟩, hexBallGraph 1,
    isPlanarPennyGraph_hexBallGraph 1, (harborth_attained_hexBallGraph 1).1⟩

end HexagonalBall

end EuclideanGeometry
