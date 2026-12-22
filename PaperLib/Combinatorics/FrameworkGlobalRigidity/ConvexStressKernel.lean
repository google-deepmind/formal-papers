module

public import PaperLib.Combinatorics.FrameworkGlobalRigidity.StressMatrix
public import PaperLib.Geometry.Polygon.Convex.WeylMinkowski

/-!
# Stress Kernel Identification for Strictly Positively Convex Polygons

Supporting module for `PaperLib.Combinatorics.FrameworkGlobalRigidity.ConvexPolygonStress`
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

* **Cyclic ray order**: affine span $\mathbb{R}^2$ and positive signed-area ordering around every
  vertex of a strictly positively convex planar $n$-gon.
* **Kernel identification and maximal rank**: for a strictly positively convex $n$-gon ($4 \le n$)
  and any complete-graph equilibrium stress $\omega$ strictly positive on consecutive boundary edges
  and non-positive on non-boundary pairs, $\ker(\Omega(\omega)) = \mathrm{im}(A_{\mathrm{poly}})$
  and $\mathrm{rank}(\Omega(\omega)) = n - 3$.

## Main declarations

* `EuclideanGeometry.affineSpan_range_eq_top_of_isStrictlyPosConvex`,
  `EuclideanGeometry.areaForm_sub_pos_of_cyclic_lt`, `EuclideanGeometry.areaForm_sub_pos_of_lt`.
* `EuclideanGeometry.ker_stressMatrix_eq_range_stressAffineEvalMap_of_isStrictlyPosConvex`,
  `EuclideanGeometry.rank_stressMatrix_eq_of_isStrictlyPosConvex`.

*
, Step 1 of Connelly (1982), *Invent. Math.* 66,
  Theorem 5:
  * `exists_smul_eq_of_areaForm_eq_zero`,
    `grassmann_plucker_areaForm`, `affineSpan_range_eq_top_of_isStrictlyPosConvex`,
    `areaForm_sub_pos_of_cyclic_lt`, `areaForm_sub_pos_of_lt`.
  *
    `ker_stressMatrix_eq_range_stressAffineEvalMap_of_isStrictlyPosConvex`,
    `rank_stressMatrix_eq_of_isStrictlyPosConvex`.

## References

* Bryan Chen, Robert Connelly, Anthony Nixon, Louis Theran, *Universal rigidity on the line,
  point order*, arXiv:2104.01892 (2021) (source licensed under CC0 1.0).
-/

@[expose] public section

open scoped EuclideanGeometry InnerProductSpace Matrix RealInnerProductSpace

namespace EuclideanGeometry

/-! ### Section 1: Cyclic Ray Order and Planar Area Identities -/

section AreaHelpers

/-- If $v \ne 0$ and the planar area form $\omega(v, w) = 0$, then $w$ is a scalar multiple
of $v$. -/
theorem exists_smul_eq_of_areaForm_eq_zero {v w : EuclideanSpace ℝ (Fin 2)} (hv : v ≠ 0)
    (harea : stdPlaneOrientation.areaForm v w = 0) : ∃ c : ℝ, w = c • v := by
  have hdecomp : ‖v‖ ^ 2 • w =
      ⟪v, w⟫ • v +
        stdPlaneOrientation.areaForm v w • stdPlaneOrientation.rightAngleRotation v := by
    apply ext_inner_left ℝ
    intro y
    rw [real_inner_smul_right, inner_add_right, real_inner_smul_right, real_inner_smul_right,
      stdPlaneOrientation.inner_rightAngleRotation_right, stdPlaneOrientation.areaForm_swap y v,
      neg_neg, real_inner_comm w y, real_inner_comm v y]
    linarith [stdPlaneOrientation.inner_mul_inner_add_areaForm_mul_areaForm v w y]
  have hnorm : ‖v‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hv)
  refine ⟨⟪v, w⟫ / ‖v‖ ^ 2, ?_⟩
  rw [harea, zero_smul, add_zero] at hdecomp
  have h1 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ (‖v‖ ^ 2)⁻¹ • z) hdecomp
  simpa [smul_smul, hnorm, div_eq_inv_mul] using h1

/-- Two-dimensional Grassmann--Plücker (Lagrange) determinant identity for
`stdPlaneOrientation.areaForm`. -/
theorem grassmann_plucker_areaForm (u v x y : EuclideanSpace ℝ (Fin 2)) :
    stdPlaneOrientation.areaForm u x * stdPlaneOrientation.areaForm v y -
      stdPlaneOrientation.areaForm u y * stdPlaneOrientation.areaForm v x =
    stdPlaneOrientation.areaForm u v * stdPlaneOrientation.areaForm x y := by
  simp only [stdPlaneOrientation_areaForm_apply]
  ring

private lemma areaForm_sub_sub_eq (x a b : EuclideanSpace ℝ (Fin 2)) :
    stdPlaneOrientation.areaForm (x - a) (x - b) =
      stdPlaneOrientation.areaForm (b - a) (x - b) := by
  have hx : x - a = (x - b) + (b - a) := by abel
  rw [hx, map_add, LinearMap.add_apply, stdPlaneOrientation.areaForm_apply_self, zero_add]

end AreaHelpers

section CyclicOrder

private lemma isStrictlyPosConvex_iterate_rotate {n : ℕ}
    {poly : Polygon (EuclideanSpace ℝ (Fin 2)) n}
    (h : poly.IsStrictlyPosConvex stdPlaneOrientation) (k : ℕ) :
    (Polygon.rotate^[k] poly).IsStrictlyPosConvex stdPlaneOrientation := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact (Polygon.isStrictlyPosConvex_rotate_iff stdPlaneOrientation _).mpr ih

open Fin.NatCast in
private lemma rotate_iterate_apply {n : ℕ} [NeZero n]
    (poly : Polygon (EuclideanSpace ℝ (Fin 2)) n) (k : ℕ) (r : Fin n) :
    (Polygon.rotate^[k] poly) r = poly (r + (Nat.cast k : Fin n)) := by
  induction k generalizing r with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', Polygon.rotate_apply, ih, finRotate_apply, Nat.cast_add,
      Nat.cast_one]
    congr 1
    abel

/-- The vertices of any strictly positively convex polygon in $\mathbb{R}^2$ affinely span
$\mathbb{R}^2$. -/
theorem affineSpan_range_eq_top_of_isStrictlyPosConvex {n : ℕ}
    {poly : Polygon (EuclideanSpace ℝ (Fin 2)) n}
    (h : poly.IsStrictlyPosConvex stdPlaneOrientation) :
    affineSpan ℝ (Set.range (fun i : Fin n ↦ poly i)) = ⊤ := by
  have hn3 : 3 ≤ n := h.three_le
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  let i₂ : Fin n := ⟨2, by omega⟩
  let p₃ : Fin 3 → EuclideanSpace ℝ (Fin 2) := ![poly i₀, poly i₁, poly i₂]
  have hrot0 : finRotate n i₀ = i₁ :=
    Fin.ext (Fin.coe_finRotate_of_add_one_lt (by simp [i₀]; omega))
  have hpos : 0 < stdPlaneOrientation.areaForm (p₃ 1 -ᵥ p₃ 0) (p₃ 2 -ᵥ p₃ 0) := by
    simpa [Polygon.mem_openEdgeHalfPlane_iff, Polygon.edgeVec_def, hrot0, p₃] using
      h.vertex_mem_openEdgeHalfPlane i₀ i₂ (by simp [i₂, i₀, Fin.ext_iff])
        (by rw [hrot0]; simp [i₂, i₁, Fin.ext_iff])
  have haff : AffineIndependent ℝ p₃ :=
    (stdPlaneOrientation.areaForm_ne_zero_iff_affineIndependent _ _ _).mp hpos.ne'
  have hspan3 : affineSpan ℝ (Set.range p₃) = ⊤ := by
    rw [← AffineSubspace.direction_eq_top_iff_of_nonempty
      ⟨p₃ 0, subset_affineSpan ℝ _ (Set.mem_range_self 0)⟩, direction_affineSpan]
    exact haff.vectorSpan_eq_top_of_card_eq_finrank_add_one
      (by rw [Fintype.card_fin, (Fact.out : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2)])
  have hle : affineSpan ℝ (Set.range p₃) ≤ affineSpan ℝ (Set.range (fun i : Fin n ↦ poly i)) := by
    refine affineSpan_mono ℝ ?_
    rintro _ ⟨j, rfl⟩
    fin_cases j <;> exact Set.mem_range_self _
  exact top_le_iff.mp (hspan3 ▸ hle)

private lemma areaForm_vsub_zero_pos_of_isStrictlyPosConvex {m : ℕ}
    {poly : Polygon (EuclideanSpace ℝ (Fin 2)) (m + 3)}
    (h : poly.IsStrictlyPosConvex stdPlaneOrientation)
    {a b : Fin (m + 3)} (ha : 0 < a.val) (hab : a < b) :
    0 < stdPlaneOrientation.areaForm (poly a - poly 0) (poly b - poly 0) := by
  let u : Fin (m + 3) → EuclideanSpace ℝ (Fin 2) := fun r ↦ poly r - poly 0
  let i₁ : Fin (m + 3) := ⟨1, by omega⟩
  have hrot0 : finRotate (m + 3) 0 = i₁ := Fin.ext (Fin.coe_finRotate_of_add_one_lt (by simp))
  have hu1_pos : ∀ r : Fin (m + 3), 2 ≤ r.val →
      0 < stdPlaneOrientation.areaForm (u i₁) (u r) := fun r hr ↦ by
    have hr0 : r ≠ 0 := fun h0 ↦ by simp [h0] at hr
    have hr1 : r ≠ finRotate (m + 3) 0 := by
      rw [hrot0]; intro h1; have hv : r.val = 1 := congrArg Fin.val h1; omega
    simpa [Polygon.mem_openEdgeHalfPlane_iff, Polygon.edgeVec_def, hrot0, u] using
      h.vertex_mem_openEdgeHalfPlane 0 r hr0 hr1
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt ha) with ha1 | ha2
  · have ha_eq : a = i₁ := Fin.ext ha1.symm
    exact ha_eq ▸ hu1_pos b (by rw [Fin.lt_def, ← ha1] at hab; omega)
  · have hstep : ∀ (k : ℕ) (hk : k + 1 < m + 3), 1 ≤ k →
        0 < stdPlaneOrientation.areaForm (u ⟨k, by omega⟩) (u ⟨k + 1, hk⟩) :=
      fun k hk hk1 ↦ by
        let r : Fin (m + 3) := ⟨k, by omega⟩
        let r' : Fin (m + 3) := ⟨k + 1, hk⟩
        have hrot : finRotate (m + 3) r = r' := Fin.ext (Fin.coe_finRotate_of_add_one_lt hk)
        have hmem := h.vertex_mem_openEdgeHalfPlane r 0
          (fun h0 ↦ by simp [Fin.ext_iff, r] at h0; omega)
          (by rw [hrot]; intro h0; simp [Fin.ext_iff, r'] at h0)
        simp only [Polygon.mem_openEdgeHalfPlane_iff, Polygon.edgeVec_def, hrot, vsub_eq_sub]
          at hmem
        rwa [← sub_sub_sub_cancel_right (poly r') (poly r) (poly 0),
          ← neg_sub (poly r) (poly 0), map_sub, LinearMap.sub_apply, map_neg, map_neg,
          stdPlaneOrientation.areaForm_apply_self, neg_zero, sub_zero,
          stdPlaneOrientation.areaForm_swap (u r') (u r), neg_neg] at hmem
    let q : Fin (m + 3) → ℝ := fun r ↦ ⟪u i₁, u r⟫ / stdPlaneOrientation.areaForm (u i₁) (u r)
    have hu1_sq : 0 < ‖u i₁‖ ^ 2 := by
      have hb2 := hu1_pos b (by rw [Fin.lt_def] at hab; omega)
      have : u i₁ ≠ 0 := fun h0 ↦ by simp [h0] at hb2
      positivity
    have hq_diff : ∀ r s : Fin (m + 3), 2 ≤ r.val → 2 ≤ s.val →
        q r - q s = ‖u i₁‖ ^ 2 * stdPlaneOrientation.areaForm (u r) (u s) /
          (stdPlaneOrientation.areaForm (u i₁) (u r) *
            stdPlaneOrientation.areaForm (u i₁) (u s)) := fun r s hr hs ↦ by
      have hpr := (hu1_pos r hr).ne'
      have hps := (hu1_pos s hs).ne'
      dsimp [q]
      rw [div_sub_div _ _ hpr hps, div_eq_div_iff (mul_ne_zero hpr hps) (mul_ne_zero hpr hps)]
      exact congrArg (· * _) (stdPlaneOrientation.inner_mul_areaForm_sub (u i₁) (u r) (u s))
    have hq_step : ∀ (k : ℕ) (hk : k + 1 < m + 3), 2 ≤ k →
        q ⟨k + 1, hk⟩ < q ⟨k, by omega⟩ := fun k hk hk2 ↦ by
      have hk1_ge : 2 ≤ (⟨k + 1, hk⟩ : Fin (m + 3)).val := by dsimp; omega
      rw [← sub_pos, hq_diff ⟨k, by omega⟩ ⟨k + 1, hk⟩ hk2 hk1_ge]
      exact div_pos (mul_pos hu1_sq (hstep k hk (by omega)))
        (mul_pos (hu1_pos _ hk2) (hu1_pos _ hk1_ge))
    have hq_lt : ∀ (d : ℕ) (hd : a.val + d + 1 < m + 3), q ⟨a.val + d + 1, hd⟩ < q a :=
      fun d ↦ by
        induction d with
        | zero => intro hd; simpa using hq_step a.val hd ha2
        | succ d ih => intro hd; exact (hq_step (a.val + d + 1) hd (by omega)).trans (ih (by omega))
    have hab_val : a.val < b.val := hab
    have hb_lt : a.val + (b.val - a.val - 1) + 1 < m + 3 := by have := b.isLt; omega
    have hb_eq : b = ⟨a.val + (b.val - a.val - 1) + 1, hb_lt⟩ := by ext; dsimp; omega
    have hsub_pos : 0 < q a - q b := sub_pos.mpr (hb_eq ▸ hq_lt (b.val - a.val - 1) hb_lt)
    have hb2 : 2 ≤ b.val := by omega
    rw [hq_diff a b ha2 hb2] at hsub_pos
    exact pos_of_mul_pos_right ((div_pos_iff_of_pos_right
      (mul_pos (hu1_pos a ha2) (hu1_pos b hb2))).mp hsub_pos) hu1_sq.le

/-- Around any vertex `i` of a strictly positively convex polygon in $\mathbb{R}^2$, cyclic
ray ordering `0 < (a - i).val < (b - i).val` yields positive signed area. -/
theorem areaForm_sub_pos_of_cyclic_lt {n : ℕ}
    {poly : Polygon (EuclideanSpace ℝ (Fin 2)) n}
    (h : poly.IsStrictlyPosConvex stdPlaneOrientation)
    {i a b : Fin n} (ha : 0 < (a - i).val) (hab : (a - i).val < (b - i).val) :
    0 < stdPlaneOrientation.areaForm (poly a - poly i) (poly b - poly i) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, (Nat.sub_add_cancel h.three_le).symm⟩
  let polyR := Polygon.rotate^[i.val] poly
  have hR : polyR.IsStrictlyPosConvex stdPlaneOrientation :=
    isStrictlyPosConvex_iterate_rotate h i.val
  have hrot0 : polyR 0 = poly i := by
    rw [rotate_iterate_apply]
    simp
  have hrota : polyR (a - i) = poly a := by
    rw [rotate_iterate_apply]
    simp
  have hrotb : polyR (b - i) = poly b := by
    rw [rotate_iterate_apply]
    simp
  rw [← hrot0, ← hrota, ← hrotb]
  exact areaForm_vsub_zero_pos_of_isStrictlyPosConvex hR ha hab

/-- Strictly increasing triples `i < j < k` of vertices of a strictly positively convex polygon
in $\mathbb{R}^2$ have strictly positive signed triangle area. -/
theorem areaForm_sub_pos_of_lt {n : ℕ}
    {poly : Polygon (EuclideanSpace ℝ (Fin 2)) n}
    (h : poly.IsStrictlyPosConvex stdPlaneOrientation)
    {i j k : Fin n} (hij : i < j) (hjk : j < k) :
    0 < stdPlaneOrientation.areaForm (poly j - poly i) (poly k - poly i) := by
  have hij' : i.val < j.val := hij
  have hjk' : j.val < k.val := hjk
  have hj_sub : (j - i).val = j.val - i.val := by
    rw [Fin.coe_sub_iff_le.mpr hij.le]
  have hk_sub : (k - i).val = k.val - i.val := by
    rw [Fin.coe_sub_iff_le.mpr (hij.trans hjk).le]
  exact areaForm_sub_pos_of_cyclic_lt h (by omega) (by omega)

end CyclicOrder

/-! ### Section 2: Kernel Identification and Maximal Rank (Step 1) -/

section KernelIdentification

private lemma mem_range_stressAffineEvalMap_of_affineMap {n : ℕ}
    (poly : Polygon (EuclideanSpace ℝ (Fin 2)) n)
    (φ : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] ℝ) :
    (fun i : Fin n ↦ φ (poly i)) ∈ LinearMap.range (stressAffineEvalMap (fun i ↦ poly i)) := by
  refine ⟨(φ.linear, φ 0), ?_⟩
  ext i
  have hmap := φ.map_vadd 0 (poly i)
  simp only [vadd_eq_add, add_zero] at hmap
  rw [stressAffineEvalMap_apply, ← hmap]

private noncomputable def areaFormAffineMap (u p₀ : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] ℝ :=
  AffineMap.mk' (fun z ↦ stdPlaneOrientation.areaForm u (z - p₀))
    (stdPlaneOrientation.areaForm u) p₀ fun _ ↦ by simp

private lemma sum_sum_antisymm_mul_eq_zero {ι : Type*} (S : Finset ι)
    {ω : ι → ι → ℝ} (hω : ∀ i j, ω i j = ω j i)
    {f : ι → ι → ℝ} (hf : ∀ i j, f j i = -f i j) :
    ∑ i ∈ S, ∑ j ∈ S, ω i j * f i j = 0 := by
  have hswap : ∑ i ∈ S, ∑ j ∈ S, ω i j * f i j = ∑ i ∈ S, ∑ j ∈ S, -(ω i j * f i j) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hω j i, hf i j, mul_neg]
  have hdouble : 2 * ∑ i ∈ S, ∑ j ∈ S, ω i j * f i j = 0 := by
    calc 2 * ∑ i ∈ S, ∑ j ∈ S, ω i j * f i j
        = (∑ i ∈ S, ∑ j ∈ S, ω i j * f i j) + ∑ i ∈ S, ∑ j ∈ S, -(ω i j * f i j) := by
            rw [two_mul]; congr 1
      _ = 0 := by simp [Finset.sum_neg_distrib]
  linarith

private lemma sum_sum_symm_smul_sub_eq_zero {ι V : Type*} [AddCommGroup V] [Module ℝ V]
    (S : Finset ι) {ω : ι → ι → ℝ} (hω : ∀ i j, ω i j = ω j i) (p : ι → V) :
    ∑ i ∈ S, ∑ j ∈ S, ω i j • (p i - p j) = 0 := by
  have hswap : ∑ i ∈ S, ∑ j ∈ S, ω i j • (p i - p j) =
      ∑ i ∈ S, ∑ j ∈ S, -(ω i j • (p i - p j)) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hω j i, show p j - p i = -(p i - p j) by abel, smul_neg]
  have hdouble : (2 : ℝ) • ∑ i ∈ S, ∑ j ∈ S, ω i j • (p i - p j) = 0 := by
    rw [two_smul]
    calc (∑ i ∈ S, ∑ j ∈ S, ω i j • (p i - p j)) +
            ∑ i ∈ S, ∑ j ∈ S, ω i j • (p i - p j)
        = (∑ i ∈ S, ∑ j ∈ S, ω i j • (p i - p j)) +
            ∑ i ∈ S, ∑ j ∈ S, -(ω i j • (p i - p j)) := by congr 1
      _ = 0 := by simp [Finset.sum_neg_distrib]
  exact (smul_eq_zero.mp hdouble).resolve_left (by norm_num)

open Fin.NatCast in
private lemma exists_arc_partition_of_nonneg_three_zeros {n : ℕ} (hn4 : 4 ≤ n)
    {y : Fin n → ℝ} (hy_nn : ∀ i, 0 ≤ y i) {v₀ : Fin n} (hv₀ : 0 < y v₀)
    {i₀ i₁ i₂ : Fin n} (h01 : i₀ ≠ i₁) (h02 : i₀ ≠ i₂) (h12 : i₁ ≠ i₂)
    (hz0 : y i₀ = 0) (hz1 : y i₁ = 0) (hz2 : y i₂ = 0) :
    ∃ (a b : Fin n) (S B : Finset (Fin n)),
      y a = 0 ∧ y b = 0 ∧ a ≠ b ∧
      2 ≤ (b - a).val ∧ (b - a).val ≤ n - 2 ∧
      finRotate n a ∈ S ∧ (finRotate n).symm a ∈ B ∧
      a ∉ S ∧ b ∉ S ∧ a ∉ B ∧ b ∉ B ∧ Disjoint S B ∧
      (∀ x : Fin n, x ∈ S ∨ x = a ∨ x = b ∨ x ∈ B) ∧
      (∀ i ∈ S, 0 < y i) ∧
      (∀ i ∈ S, 0 < (i - a).val ∧ (i - a).val < (b - a).val) ∧
      (∀ j ∈ B, (b - a).val < (j - a).val) := by
  classical
  have : NeZero n := ⟨by omega⟩
  have h1lt : 1 < n := by omega
  have hval1_fin : (1 : Fin n).val = 1 := by simp [Nat.mod_eq_of_lt h1lt]
  let Dp : Finset ℕ := (Finset.Ioo 0 n).filter (fun d ↦ y (v₀ + (Nat.cast d : Fin n)) = 0)
  let Dm : Finset ℕ := (Finset.Ioo 0 n).filter (fun d ↦ y (v₀ - (Nat.cast d : Fin n)) = 0)
  have hmem_Dp : ∀ c : Fin n, y c = 0 → (c - v₀).val ∈ Dp := fun c hc ↦ by
    have hcv : c ≠ v₀ := fun h ↦ by subst h; linarith
    have hsub_ne : c - v₀ ≠ 0 := sub_ne_zero.mpr hcv
    have hpos : 0 < (c - v₀).val := Nat.pos_of_ne_zero (Fin.val_ne_of_ne hsub_ne)
    refine Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨hpos, (c - v₀).isLt⟩, ?_⟩
    simpa [Fin.cast_val_eq_self] using hc
  have hmem_Dm : ∀ c : Fin n, y c = 0 → (v₀ - c).val ∈ Dm := fun c hc ↦ by
    have hcv : c ≠ v₀ := fun h ↦ by subst h; linarith
    have hsub_ne : v₀ - c ≠ 0 := sub_ne_zero.mpr hcv.symm
    have hpos : 0 < (v₀ - c).val := Nat.pos_of_ne_zero (Fin.val_ne_of_ne hsub_ne)
    refine Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨hpos, (v₀ - c).isLt⟩, ?_⟩
    simpa [Fin.cast_val_eq_self] using hc
  have hDp_ne : Dp.Nonempty := ⟨(i₀ - v₀).val, hmem_Dp i₀ hz0⟩
  have hDm_ne : Dm.Nonempty := ⟨(v₀ - i₀).val, hmem_Dm i₀ hz0⟩
  let kp : ℕ := Dp.min' hDp_ne
  let km : ℕ := Dm.min' hDm_ne
  have hkp_mem : kp ∈ Dp := Dp.min'_mem hDp_ne
  have hkm_mem : km ∈ Dm := Dm.min'_mem hDm_ne
  have hkp_pos : 0 < kp := (Finset.mem_Ioo.mp (Finset.mem_filter.mp hkp_mem).1).1
  have hkp_lt : kp < n := (Finset.mem_Ioo.mp (Finset.mem_filter.mp hkp_mem).1).2
  have hkm_pos : 0 < km := (Finset.mem_Ioo.mp (Finset.mem_filter.mp hkm_mem).1).1
  have hkm_lt : km < n := (Finset.mem_Ioo.mp (Finset.mem_filter.mp hkm_mem).1).2
  let a : Fin n := v₀ - (Nat.cast km : Fin n)
  let b : Fin n := v₀ + (Nat.cast kp : Fin n)
  have hya : y a = 0 := (Finset.mem_filter.mp hkm_mem).2
  have hyb : y b = 0 := (Finset.mem_filter.mp hkp_mem).2
  obtain ⟨c, hcy, hca, hcb⟩ : ∃ c : Fin n, y c = 0 ∧ c ≠ a ∧ c ≠ b := by
    by_cases h0 : i₀ ≠ a ∧ i₀ ≠ b
    · exact ⟨i₀, hz0, h0.1, h0.2⟩
    · by_cases h1 : i₁ ≠ a ∧ i₁ ≠ b
      · exact ⟨i₁, hz1, h1.1, h1.2⟩
      · refine ⟨i₂, hz2, ?_, ?_⟩ <;> intro h <;>
          simp only [not_and, not_not] at h0 h1 <;>
          rcases eq_or_ne i₀ a with rfl | h0a <;> rcases eq_or_ne i₁ a with rfl | h1a <;>
          simp_all
  have hcv : c ≠ v₀ := fun h ↦ by subst h; linarith
  have hsum_val : (c - v₀).val + (v₀ - c).val = n := by
    have hne : c - v₀ ≠ 0 := sub_ne_zero.mpr hcv
    rw [show v₀ - c = -(c - v₀) by abel, Fin.val_neg]
    split_ifs with h0
    · exact (hne h0).elim
    · omega
  have hkp_lt_c : kp < (c - v₀).val := by
    have hle : kp ≤ (c - v₀).val := Dp.min'_le _ (hmem_Dp c hcy)
    refine lt_of_le_of_ne hle fun heq ↦ hcb ?_
    dsimp [b]
    rw [heq, Fin.cast_val_eq_self]
    abel
  have hkm_lt_c : km < (v₀ - c).val := by
    have hle : km ≤ (v₀ - c).val := Dm.min'_le _ (hmem_Dm c hcy)
    refine lt_of_le_of_ne hle fun heq ↦ hca ?_
    dsimp [a]
    rw [heq, Fin.cast_val_eq_self]
    abel
  have hsum_k : kp + km ≤ n - 2 := by omega
  have hba_eq : b - a = (Nat.cast (kp + km) : Fin n) := by
    dsimp [a, b]
    push_cast
    abel
  have hba_val : (b - a).val = kp + km := by
    rw [hba_eq, Fin.val_natCast, Nat.mod_eq_of_lt (by omega)]
  have hba_ge : 2 ≤ (b - a).val := by omega
  have hba_le : (b - a).val ≤ n - 2 := by omega
  have hab_ne : a ≠ b := by
    intro heq
    have : (b - a).val = 0 := by simp [heq]
    omega
  let S : Finset (Fin n) := Finset.univ.filter (fun i ↦ 0 < (i - a).val ∧ (i - a).val < (b - a).val)
  let B : Finset (Fin n) := Finset.univ \ (S ∪ {a, b})
  have haS : a ∉ S := by simp [S]
  have hbS : b ∉ S := by simp [S]
  have haB : a ∉ B := by simp [B]
  have hbB : b ∉ B := by simp [B]
  have hdisj : Disjoint S B := Finset.disjoint_left.mpr fun x hxS hxB ↦ by
    simp [B, hxS] at hxB
  have hcover : ∀ x : Fin n, x ∈ S ∨ x = a ∨ x = b ∨ x ∈ B := fun x ↦ by
    by_cases hxS : x ∈ S
    · exact Or.inl hxS
    · by_cases hxa : x = a
      · exact Or.inr (Or.inl hxa)
      · by_cases hxb : x = b
        · exact Or.inr (Or.inr (Or.inl hxb))
        · exact Or.inr (Or.inr (Or.inr (Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, by
            simp [hxS, hxa, hxb]⟩)))
  have hrot_a : finRotate n a ∈ S := by
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    have hdiff : finRotate n a - a = (1 : Fin n) := by
      rw [finRotate_apply]; abel
    rw [hdiff, hval1_fin]
    omega
  have hsymm_a : (finRotate n).symm a ∈ B := by
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩
    have hsym : (finRotate n).symm a = a - 1 := by
      apply (finRotate n).injective
      rw [Equiv.apply_symm_apply, finRotate_apply]
      abel
    have hdiff : (finRotate n).symm a - a = (-1 : Fin n) := by
      rw [hsym]; abel
    have hval1 : (-1 : Fin n).val = n - 1 := by
      have h1ne : (1 : Fin n) ≠ 0 := fun h ↦ by
        have hv := congrArg Fin.val h
        rw [hval1_fin, Fin.val_zero] at hv
        omega
      rw [Fin.val_neg]
      split_ifs with h0
      · exact (h1ne h0).elim
      · rw [hval1_fin]
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, not_or]
    refine ⟨fun hmem ↦ ?_, ?_, ?_⟩
    · have hb_lt := (Finset.mem_filter.mp hmem).2.2
      rw [hdiff, hval1] at hb_lt
      omega
    · intro heq
      have h0 : ((finRotate n).symm a - a).val = 0 := by simp [heq]
      rw [hdiff, hval1] at h0
      omega
    · intro heq
      have hval := congrArg Fin.val (congrArg (· - a) heq)
      rw [hdiff, hval1] at hval
      omega
  have hS_pos : ∀ i ∈ S, 0 < y i := fun i hiS ↦ by
    obtain ⟨hr0, hr_lt⟩ := (Finset.mem_filter.mp hiS).2
    set r := (i - a).val
    have hi_eq : i = a + (Nat.cast r : Fin n) := by
      dsimp [r]; rw [Fin.cast_val_eq_self]; abel
    rcases lt_trichotomy r km with hr_km | hr_km | hr_km
    · have hd_lt : km - r < km := by omega
      have hd_pos : 0 < km - r := by omega
      have hnot : km - r ∉ Dm := fun hmem ↦ (not_lt_of_ge (Dm.min'_le _ hmem)) hd_lt
      have hy_ne : y (v₀ - (Nat.cast (km - r) : Fin n)) ≠ 0 := fun hy0 ↦
        hnot (Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨hd_pos, by omega⟩, hy0⟩)
      have heq_v : i = v₀ - (Nat.cast (km - r) : Fin n) := by
        rw [hi_eq]; dsimp [a]
        have hkm_cast : (Nat.cast km : Fin n) = (Nat.cast (km - r + r) : Fin n) := by
          congr 1; omega
        rw [hkm_cast, Nat.cast_add]
        abel
      exact (hy_nn i).lt_of_ne' (heq_v ▸ hy_ne)
    · have heq_v : i = v₀ := by
        rw [hi_eq, hr_km]; dsimp [a]; abel
      exact heq_v ▸ hv₀
    · have hd_lt : r - km < kp := by omega
      have hd_pos : 0 < r - km := by omega
      have hnot : r - km ∉ Dp := fun hmem ↦ (not_lt_of_ge (Dp.min'_le _ hmem)) hd_lt
      have hy_ne : y (v₀ + (Nat.cast (r - km) : Fin n)) ≠ 0 := fun hy0 ↦
        hnot (Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨hd_pos, by omega⟩, hy0⟩)
      have heq_v : i = v₀ + (Nat.cast (r - km) : Fin n) := by
        rw [hi_eq]; dsimp [a]
        have hr_cast : (Nat.cast r : Fin n) = (Nat.cast (km + (r - km)) : Fin n) := by
          congr 1; omega
        rw [hr_cast, Nat.cast_add]
        abel
      exact (hy_nn i).lt_of_ne' (heq_v ▸ hy_ne)
  have hS_bounds : ∀ i ∈ S, 0 < (i - a).val ∧ (i - a).val < (b - a).val :=
    fun i hi ↦ (Finset.mem_filter.mp hi).2
  have hB_bounds : ∀ j ∈ B, (b - a).val < (j - a).val := fun j hj ↦ by
    simp only [B, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_union, Finset.mem_insert,
      Finset.mem_singleton, true_and, not_or] at hj
    have hjS : ¬ (0 < (j - a).val ∧ (j - a).val < (b - a).val) := by
      intro hlt
      exact hj.1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)
    have hja : j - a ≠ 0 := sub_ne_zero.mpr hj.2.1
    have hjb : (j - a).val ≠ (b - a).val := fun heq ↦
      hj.2.2 (sub_left_injective (Fin.ext heq))
    have hpos : 0 < (j - a).val := Nat.pos_of_ne_zero (Fin.val_ne_of_ne hja)
    omega
  exact ⟨a, b, S, B, hya, hyb, hab_ne, hba_ge, hba_le, hrot_a, hsymm_a, haS, hbS, haB, hbB,
    hdisj, hcover, hS_pos, hS_bounds, hB_bounds⟩

private lemma arc_force_parallel_neg {n : ℕ}
    {poly : Polygon (EuclideanSpace ℝ (Fin 2)) n}
    {ω : Fin n → Fin n → ℝ}
    (hω : IsEquilibriumStress (⊤ : SimpleGraph (Fin n)) (fun i ↦ poly i) ω)
    (T : Finset (Fin n)) (a b v_edge : Fin n)
    (hba : poly b - poly a ≠ 0) (hva : poly v_edge - poly a ≠ 0)
    (haT : a ∉ T) (hbT : b ∉ T) (hab : a ≠ b) (hvT : v_edge ∈ T)
    (hzero : ∀ i ∈ T, ∀ j : Fin n, j ∉ T → j ≠ a → j ≠ b → ω i j = 0)
    (hv_pos : 0 < ω v_edge a)
    (hT_nonpos : ∀ i ∈ T.erase v_edge, ω i a ≤ 0)
    (w : EuclideanSpace ℝ (Fin 2))
    (hwv : stdPlaneOrientation.areaForm w (poly v_edge - poly a) = 0)
    (hwb : 0 < stdPlaneOrientation.areaForm w (poly b - poly a))
    (hwT : ∀ i ∈ T.erase v_edge, 0 < stdPlaneOrientation.areaForm w (poly i - poly a)) :
    ∃ lam : ℝ, lam < 0 ∧ ∑ i ∈ T, ω i a • (poly i - poly a) = lam • (poly b - poly a) := by
  let F : EuclideanSpace ℝ (Fin 2) := ∑ i ∈ T, ω i a • (poly i - poly a)
  let G : EuclideanSpace ℝ (Fin 2) := ∑ i ∈ T, ω i b • (poly i - poly b)
  have hsplit_eq : ∀ i ∈ T,
      ω i a • (poly i - poly a) + ω i b • (poly i - poly b) +
        ∑ j ∈ T, ω i j • (poly i - poly j) = 0 := fun i hi ↦ by
    have heq : ∑ j : Fin n, ω i j • (poly i - poly j) = 0 := hω.2 i
    have hsub : ∀ j : Fin n, j ∉ T → j ≠ a → j ≠ b →
        ω i j • (poly i - poly j) = 0 := fun j hj hja hjb ↦ by
      rw [hzero i hi j hj hja hjb, zero_smul]
    have hunion : ∑ j : Fin n, ω i j • (poly i - poly j) =
        ∑ j ∈ T ∪ {a, b}, ω i j • (poly i - poly j) := by
      refine (Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ ?_).symm
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, not_or] at hj
      exact hsub j hj.1 hj.2.1 hj.2.2
    have hdisj : Disjoint T {a, b} := by
      rw [Finset.disjoint_left]
      intro x hx hmem
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with rfl | rfl <;> contradiction
    rw [hunion, Finset.sum_union hdisj, Finset.sum_pair hab] at heq
    rw [← heq]
    abel
  have hFG : F + G = 0 := by
    have hsum := Finset.sum_eq_zero hsplit_eq
    simp only [Finset.sum_add_distrib] at hsum
    have hTT : ∑ i ∈ T, ∑ j ∈ T, ω i j • (poly i - poly j) = 0 :=
      sum_sum_symm_smul_sub_eq_zero T hω.1.symm (fun i ↦ poly i)
    rw [hTT, add_zero] at hsum
    exact hsum
  have htorque : stdPlaneOrientation.areaForm (poly b - poly a) G = 0 := by
    have hterm : ∀ i ∈ T,
        stdPlaneOrientation.areaForm (poly i - poly a)
          (∑ j : Fin n, ω i j • (poly i - poly j)) = 0 := fun i _ ↦ by
      have hi0 : ∑ j : Fin n, ω i j • (poly i - poly j) = 0 := hω.2 i
      rw [hi0, map_zero]
    have hsum_t : ∑ i ∈ T, ∑ j : Fin n,
        ω i j * stdPlaneOrientation.areaForm (poly i - poly a) (poly i - poly j) = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have hi0 := hterm i hi
      simp only [map_sum, map_smul, smul_eq_mul] at hi0
      exact hi0
    have hsplit_t : ∑ i ∈ T, ∑ j : Fin n,
        ω i j * stdPlaneOrientation.areaForm (poly i - poly a) (poly i - poly j) =
        (∑ i ∈ T, ∑ j ∈ T,
          ω i j * stdPlaneOrientation.areaForm (poly i - poly a) (poly i - poly j)) +
        (∑ i ∈ T, ω i b * stdPlaneOrientation.areaForm (poly b - poly a) (poly i - poly b)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hunion : ∑ j : Fin n,
          ω i j * stdPlaneOrientation.areaForm (poly i - poly a) (poly i - poly j) =
          ∑ j ∈ T ∪ {a, b},
            ω i j * stdPlaneOrientation.areaForm (poly i - poly a) (poly i - poly j) := by
        refine (Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ ?_).symm
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, not_or] at hj
        rw [hzero i hi j hj.1 hj.2.1 hj.2.2, zero_mul]
      have hdisj : Disjoint T {a, b} := by
        rw [Finset.disjoint_left]
        intro x hx hmem
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with rfl | rfl <;> contradiction
      rw [hunion, Finset.sum_union hdisj, Finset.sum_pair hab]
      have ha_zero : stdPlaneOrientation.areaForm (poly i - poly a) (poly i - poly a) = 0 :=
        stdPlaneOrientation.areaForm_apply_self _
      have hb_eq : stdPlaneOrientation.areaForm (poly i - poly a) (poly i - poly b) =
          stdPlaneOrientation.areaForm (poly b - poly a) (poly i - poly b) :=
        areaForm_sub_sub_eq (poly i) (poly a) (poly b)
      rw [ha_zero, mul_zero, zero_add, hb_eq]
    have hTT_t : ∑ i ∈ T, ∑ j ∈ T,
        ω i j * stdPlaneOrientation.areaForm (poly i - poly a) (poly i - poly j) = 0 := by
      have hrewrite : ∀ i j : Fin n,
          stdPlaneOrientation.areaForm (poly i - poly a) (poly i - poly j) =
            stdPlaneOrientation.areaForm (poly j - poly a) (poly i - poly a) := fun i j ↦ by
        have hv : poly i - poly j = (poly i - poly a) - (poly j - poly a) := by abel
        rw [hv, map_sub, stdPlaneOrientation.areaForm_apply_self, zero_sub,
          ← stdPlaneOrientation.areaForm_swap]
      simp_rw [hrewrite]
      exact sum_sum_antisymm_mul_eq_zero T hω.1.symm fun i j ↦
        stdPlaneOrientation.areaForm_swap (poly i - poly a) (poly j - poly a)
    rw [hsplit_t, hTT_t, zero_add] at hsum_t
    simpa [G, map_sum, map_smul, smul_eq_mul] using hsum_t
  have hF_area : stdPlaneOrientation.areaForm (poly b - poly a) F = 0 := by
    have hG_eq : F = -G := eq_neg_of_add_eq_zero_left hFG
    rw [hG_eq, map_neg, htorque, neg_zero]
  obtain ⟨lam, hlam⟩ := exists_smul_eq_of_areaForm_eq_zero hba hF_area
  have hF_test : stdPlaneOrientation.areaForm w F =
      ∑ i ∈ T.erase v_edge, ω i a * stdPlaneOrientation.areaForm w (poly i - poly a) := by
    dsimp [F]
    rw [← Finset.add_sum_erase T (fun i ↦ ω i a • (poly i - poly a)) hvT, map_add, map_smul,
      smul_eq_mul, hwv, mul_zero, zero_add, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, smul_eq_mul]
  have hF_le : stdPlaneOrientation.areaForm w F ≤ 0 := by
    rw [hF_test]
    exact Finset.sum_nonpos fun i hi ↦ mul_nonpos_of_nonpos_of_nonneg
      (hT_nonpos i hi) (hwT i hi).le
  have hF_ne : stdPlaneOrientation.areaForm w F ≠ 0 := by
    intro h0
    have hlam0 : lam = 0 := by
      have : lam * stdPlaneOrientation.areaForm w (poly b - poly a) = 0 := by
        simpa [hlam, map_smul, smul_eq_mul] using h0
      exact (mul_eq_zero.mp this).resolve_right hwb.ne'
    have hF0 : F = 0 := by rw [hlam, hlam0, zero_smul]
    rw [h0] at hF_test
    have hall : ∀ i ∈ T.erase v_edge,
        ω i a * stdPlaneOrientation.areaForm w (poly i - poly a) = 0 := by
      have hneg := (Finset.sum_eq_zero_iff_of_nonneg fun i hi ↦
        neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg (hT_nonpos i hi) (hwT i hi).le)).mp
        (by rw [Finset.sum_neg_distrib, hF_test.symm, neg_zero])
      intro i hi
      linarith [hneg i hi]
    have hω_erase : ∀ i ∈ T.erase v_edge, ω i a = 0 := fun i hi ↦
      (mul_eq_zero.mp (hall i hi)).resolve_right (hwT i hi).ne'
    have hF_single : F = ω v_edge a • (poly v_edge - poly a) := by
      dsimp [F]
      rw [← Finset.add_sum_erase T (fun i ↦ ω i a • (poly i - poly a)) hvT,
        Finset.sum_eq_zero fun i hi ↦ by rw [hω_erase i hi, zero_smul], add_zero]
    rw [hF0] at hF_single
    have hsm := smul_eq_zero.mp hF_single.symm
    rcases hsm with hω0 | hpa0
    · linarith
    · exact hva hpa0
  have hF_lt : stdPlaneOrientation.areaForm w F < 0 := hF_le.lt_of_ne hF_ne
  rw [hlam, map_smul, smul_eq_mul] at hF_lt
  have hlam_lt : lam < 0 := by
    by_contra hge
    push Not at hge
    nlinarith
  exact ⟨lam, hlam_lt, hlam⟩

/-- **Kernel identification (Step 1)**: for a strictly positively convex $n$-gon ($4 \le n$) in
$\mathbb{R}^2$ and any complete-graph equilibrium stress $\omega$ that is strictly positive on
all consecutive boundary edges and non-positive on all non-boundary vertex pairs,
$\ker(\Omega(\omega)) = \mathrm{im}(A_{\mathrm{poly}})$. -/
theorem ker_stressMatrix_eq_range_stressAffineEvalMap_of_isStrictlyPosConvex {n : ℕ}
    (hn4 : 4 ≤ n) {poly : Polygon (EuclideanSpace ℝ (Fin 2)) n}
    (hconv : poly.IsStrictlyPosConvex stdPlaneOrientation) {ω : Fin n → Fin n → ℝ}
    (hω : IsEquilibriumStress (⊤ : SimpleGraph (Fin n)) (fun i ↦ poly i) ω)
    (hbdy : ∀ i : Fin n, 0 < ω i (finRotate n i))
    (hint : ∀ i j : Fin n, j ≠ i → j ≠ finRotate n i → finRotate n j ≠ i → ω i j ≤ 0) :
    LinearMap.ker (stressMatrix ω).mulVecLin =
      LinearMap.range (stressAffineEvalMap (fun i ↦ poly i)) := by
  classical
  have : NeZero n := ⟨by omega⟩
  have hn3 : 3 ≤ n := by omega
  have h1lt : 1 < n := by omega
  have hval1_fin : (1 : Fin n).val = 1 := by simp [Nat.mod_eq_of_lt h1lt]
  have hpinj : Function.Injective (fun i : Fin n ↦ poly i) := hconv.injective
  refine le_antisymm ?_ (range_stressAffineEvalMap_le_ker_stressMatrix hω)
  intro x hx_ker
  by_contra hx_not
  -- Step 1a: shift so minimum is 0 at i₀
  obtain ⟨i₀, -, hi₀_min⟩ := Finset.univ.exists_min_image x Finset.univ_nonempty
  let y₁ : Fin n → ℝ := fun i ↦ x i - x i₀
  have hy₁_nn : ∀ i : Fin n, 0 ≤ y₁ i := fun i ↦ sub_nonneg.mpr (hi₀_min i (Finset.mem_univ i))
  have hy₁_i₀ : y₁ i₀ = 0 := sub_self (x i₀)
  have hy₁_not : y₁ ∉ LinearMap.range (stressAffineEvalMap (fun i ↦ poly i)) := by
    intro hy₁_mem
    have hconst : Function.const (Fin n) (x i₀) ∈
        LinearMap.range (stressAffineEvalMap (fun i ↦ poly i)) :=
      ⟨(0, x i₀), funext fun _ ↦ by simp⟩
    have hsum : y₁ + Function.const (Fin n) (x i₀) = x := by
      ext i; simp [y₁]
    exact hx_not (hsum ▸ Submodule.add_mem _ hy₁_mem hconst)
  have hy₁_ker : y₁ ∈ LinearMap.ker (stressMatrix ω).mulVecLin := by
    have hconst_ker : Function.const (Fin n) (x i₀) ∈
        LinearMap.ker (stressMatrix ω).mulVecLin := by
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, stressMatrix_mulVec_const]
    have hsub : x - Function.const (Fin n) (x i₀) = y₁ := by
      ext i; simp [y₁]
    exact hsub ▸ Submodule.sub_mem _ hx_ker hconst_ker
  -- Step 1b: pivot 1 around i₀
  let j_prev : Fin n := (finRotate n).symm i₀
  let j_next : Fin n := finRotate n i₀
  have hj_prev_rot : finRotate n j_prev = i₀ := (finRotate n).apply_symm_apply i₀
  have hj_prev_ne : j_prev ≠ i₀ := by
    intro h
    have : finRotate n i₀ = i₀ := by simpa [j_prev, h] using hj_prev_rot
    exact (by simpa [finRotate_apply] using TauCeti.add_one_ne_self (by omega) i₀ :
      finRotate n i₀ ≠ i₀) this
  have hj_next_ne : j_next ≠ i₀ := by
    simpa [j_next, finRotate_apply] using TauCeti.add_one_ne_self (by omega) i₀
  have hj_prev_next : j_prev ≠ j_next := by
    intro h
    have h2 : finRotate n (finRotate n j_prev) = j_prev := by
      rw [hj_prev_rot]; exact h.symm
    exact (by simpa [finRotate_apply] using TauCeti.add_one_add_one_ne_self hn3 j_prev :
      finRotate n (finRotate n j_prev) ≠ j_prev) h2
  let ψ₁ : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] ℝ :=
    areaFormAffineMap (poly j_next - poly i₀) (poly i₀) +
      areaFormAffineMap (poly i₀ - poly j_prev) (poly j_prev)
  have hψ₁_apply : ∀ z : EuclideanSpace ℝ (Fin 2),
      ψ₁ z = stdPlaneOrientation.areaForm (poly j_next - poly i₀) (z - poly i₀) +
        stdPlaneOrientation.areaForm (poly i₀ - poly j_prev) (z - poly j_prev) := fun z ↦ by
    simp [ψ₁, areaFormAffineMap]
  have hψ₁_i₀ : ψ₁ (poly i₀) = 0 := by
    rw [hψ₁_apply, sub_self, map_zero, zero_add, stdPlaneOrientation.areaForm_apply_self]
  have hψ₁_pos : ∀ j : Fin n, j ≠ i₀ → 0 < ψ₁ (poly j) := fun j hji₀ ↦ by
    rw [hψ₁_apply]
    have hedge1 : poly.edgeVec i₀ = poly j_next - poly i₀ := rfl
    have hedge2 : poly.edgeVec j_prev = poly i₀ - poly j_prev := by
      rw [Polygon.edgeVec_def, hj_prev_rot, vsub_eq_sub]
    by_cases hj1 : j = j_next
    · subst hj1
      have h0 : stdPlaneOrientation.areaForm (poly j_next - poly i₀)
          (poly j_next - poly i₀) = 0 := stdPlaneOrientation.areaForm_apply_self _
      have hpos : 0 < stdPlaneOrientation.areaForm (poly i₀ - poly j_prev)
          (poly j_next - poly j_prev) := by
        simpa [Polygon.mem_openEdgeHalfPlane_iff, hedge2] using
          hconv.vertex_mem_openEdgeHalfPlane j_prev j_next hj_prev_next.symm
            (hj_prev_rot ▸ hj_next_ne)
      linarith
    · by_cases hj2 : j = j_prev
      · subst hj2
        have h0 : stdPlaneOrientation.areaForm (poly i₀ - poly j_prev)
            (poly j_prev - poly j_prev) = 0 := by simp
        have hpos : 0 < stdPlaneOrientation.areaForm (poly j_next - poly i₀)
            (poly j_prev - poly i₀) := by
          simpa [Polygon.mem_openEdgeHalfPlane_iff, hedge1] using
            hconv.vertex_mem_openEdgeHalfPlane i₀ j_prev hj_prev_ne hj_prev_next
        linarith
      · have hpos1 : 0 < stdPlaneOrientation.areaForm (poly j_next - poly i₀)
            (poly j - poly i₀) := by
          simpa [Polygon.mem_openEdgeHalfPlane_iff, hedge1] using
            hconv.vertex_mem_openEdgeHalfPlane i₀ j hji₀ hj1
        have hpos2 : 0 < stdPlaneOrientation.areaForm (poly i₀ - poly j_prev)
            (poly j - poly j_prev) := by
          simpa [Polygon.mem_openEdgeHalfPlane_iff, hedge2] using
            hconv.vertex_mem_openEdgeHalfPlane j_prev j hj2 (hj_prev_rot ▸ hji₀)
        linarith
  let J₁ : Finset (Fin n) := Finset.univ.erase i₀
  have hJ₁_ne : J₁.Nonempty := ⟨j_next, Finset.mem_erase.mpr ⟨hj_next_ne, Finset.mem_univ _⟩⟩
  obtain ⟨i₁, hi₁_mem, hi₁_min⟩ :=
    J₁.exists_min_image (fun j ↦ y₁ j / ψ₁ (poly j)) hJ₁_ne
  have hi₁_ne : i₁ ≠ i₀ := (Finset.mem_erase.mp hi₁_mem).1
  let t₁ : ℝ := y₁ i₁ / ψ₁ (poly i₁)
  let y₂ : Fin n → ℝ := fun j ↦ y₁ j - t₁ * ψ₁ (poly j)
  have hy₂_nn : ∀ j : Fin n, 0 ≤ y₂ j := fun j ↦ by
    by_cases hj : j = i₀
    · subst hj; simp [y₂, hy₁_i₀, hψ₁_i₀]
    · have hj_mem : j ∈ J₁ := Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩
      have hψ_pos := hψ₁_pos j hj
      have hle := hi₁_min j hj_mem
      dsimp [y₂, t₁]
      rw [le_div_iff₀ hψ_pos] at hle
      linarith
  have hy₂_i₀ : y₂ i₀ = 0 := by simp [y₂, hy₁_i₀, hψ₁_i₀]
  have hy₂_i₁ : y₂ i₁ = 0 := by
    dsimp [y₂, t₁]
    rw [div_mul_cancel₀ _ (hψ₁_pos i₁ hi₁_ne).ne', sub_self]
  have hy₂_range : (fun j ↦ t₁ * ψ₁ (poly j)) ∈
      LinearMap.range (stressAffineEvalMap (fun i ↦ poly i)) :=
    Submodule.smul_mem _ t₁ (mem_range_stressAffineEvalMap_of_affineMap poly ψ₁)
  have hy₂_not : y₂ ∉ LinearMap.range (stressAffineEvalMap (fun i ↦ poly i)) := by
    intro hmem
    have hsum : y₂ + (fun j ↦ t₁ * ψ₁ (poly j)) = y₁ := by ext j; dsimp [y₂]; ring
    exact hy₁_not (hsum ▸ Submodule.add_mem _ hmem hy₂_range)
  have hy₂_ker : y₂ ∈ LinearMap.ker (stressMatrix ω).mulVecLin := by
    have hsub : y₁ - (fun j ↦ t₁ * ψ₁ (poly j)) = y₂ := rfl
    exact hsub ▸ Submodule.sub_mem _ hy₁_ker
      (range_stressAffineEvalMap_le_ker_stressMatrix hω hy₂_range)
  -- Step 1c: obtain a 3rd zero preserving nonnegativity
  obtain ⟨y, i₂, h02, h12, hy_nn, hy_z0, hy_z1, hy_z2, hy_not, hy_ker⟩ :
      ∃ (y : Fin n → ℝ) (i₂ : Fin n), i₀ ≠ i₂ ∧ i₁ ≠ i₂ ∧
        (∀ j : Fin n, 0 ≤ y j) ∧ y i₀ = 0 ∧ y i₁ = 0 ∧ y i₂ = 0 ∧
        y ∉ LinearMap.range (stressAffineEvalMap (fun i ↦ poly i)) ∧
        y ∈ LinearMap.ker (stressMatrix ω).mulVecLin := by
    by_cases hthird : ∃ j : Fin n, j ≠ i₀ ∧ j ≠ i₁ ∧ y₂ j = 0
    · obtain ⟨i₂, hi20, hi21, hy2_2⟩ := hthird
      exact ⟨y₂, i₂, hi20.symm, hi21.symm, hy₂_nn, hy₂_i₀, hy₂_i₁, hy2_2, hy₂_not, hy₂_ker⟩
    · push Not at hthird
      obtain ⟨k₀, hk₀_mem⟩ : (Finset.univ \ ({i₀, i₁} : Finset (Fin n))).Nonempty := by
        rw [← Finset.ne_empty_iff_nonempty]
        intro hemp
        have hsub : Finset.univ ⊆ ({i₀, i₁} : Finset (Fin n)) :=
          Finset.sdiff_eq_empty_iff_subset.mp hemp
        have hcard := Finset.card_le_card hsub
        have hle2 : ({i₀, i₁} : Finset (Fin n)).card ≤ 2 := Finset.card_le_two
        rw [Finset.card_fin] at hcard
        omega
      simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
        true_and, not_or] at hk₀_mem
      let ψ₀ : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] ℝ :=
        areaFormAffineMap (poly i₁ - poly i₀) (poly i₀)
      have hψ₀_apply : ∀ z : EuclideanSpace ℝ (Fin 2),
          ψ₀ z = stdPlaneOrientation.areaForm (poly i₁ - poly i₀) (z - poly i₀) := fun _ ↦ rfl
      have hψ₀_ne : ψ₀ (poly k₀) ≠ 0 := by
        rw [hψ₀_apply]
        have h10 : i₁ - i₀ ≠ 0 := sub_ne_zero.mpr hi₁_ne
        have hk0 : k₀ - i₀ ≠ 0 := sub_ne_zero.mpr hk₀_mem.1
        have h1k : (i₁ - i₀).val ≠ (k₀ - i₀).val := fun heq ↦
          hk₀_mem.2 (sub_left_injective (Fin.ext heq)).symm
        have h10_pos : 0 < (i₁ - i₀).val := Nat.pos_of_ne_zero (Fin.val_ne_of_ne h10)
        have hk0_pos : 0 < (k₀ - i₀).val := Nat.pos_of_ne_zero (Fin.val_ne_of_ne hk0)
        rcases lt_or_gt_of_ne h1k with hlt | hgt
        · exact (areaForm_sub_pos_of_cyclic_lt hconv h10_pos hlt).ne'
        · rw [stdPlaneOrientation.areaForm_swap]
          exact neg_ne_zero.mpr (areaForm_sub_pos_of_cyclic_lt hconv hk0_pos hgt).ne'
      let s_sign : ℝ := if 0 < ψ₀ (poly k₀) then 1 else -1
      let ψ₂ : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] ℝ :=
        AffineMap.mk' (fun z ↦ s_sign * ψ₀ z) (s_sign • ψ₀.linear) (poly i₀) fun x ↦ by
          have hmap := ψ₀.map_vadd (poly i₀) (x -ᵥ poly i₀)
          rw [vsub_vadd] at hmap
          simp only [hmap, vadd_eq_add, LinearMap.smul_apply, smul_eq_mul]
          ring
      have hψ₂_apply : ∀ z : EuclideanSpace ℝ (Fin 2), ψ₂ z = s_sign * ψ₀ z := fun _ ↦ rfl
      have hψ₂_i₀ : ψ₂ (poly i₀) = 0 := by
        rw [hψ₂_apply, hψ₀_apply, sub_self, map_zero, mul_zero]
      have hψ₂_i₁ : ψ₂ (poly i₁) = 0 := by
        rw [hψ₂_apply, hψ₀_apply, stdPlaneOrientation.areaForm_apply_self, mul_zero]
      have hψ₂_k₀ : 0 < ψ₂ (poly k₀) := by
        rw [hψ₂_apply]
        dsimp [s_sign]
        split_ifs with hp
        · linarith
        · have hneg : ψ₀ (poly k₀) < 0 := (le_of_not_gt hp).lt_of_ne hψ₀_ne
          linarith
      let J₂ : Finset (Fin n) := Finset.univ.filter (fun j ↦ 0 < ψ₂ (poly j))
      have hJ₂_ne : J₂.Nonempty := ⟨k₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hψ₂_k₀⟩⟩
      obtain ⟨i₂, hi₂_mem, hi₂_min⟩ :=
        J₂.exists_min_image (fun j ↦ y₂ j / ψ₂ (poly j)) hJ₂_ne
      have hψ₂_i₂ : 0 < ψ₂ (poly i₂) := (Finset.mem_filter.mp hi₂_mem).2
      have hi₂0 : i₂ ≠ i₀ := fun heq ↦ by rw [heq, hψ₂_i₀] at hψ₂_i₂; exact lt_irrefl 0 hψ₂_i₂
      have hi₂1 : i₂ ≠ i₁ := fun heq ↦ by rw [heq, hψ₂_i₁] at hψ₂_i₂; exact lt_irrefl 0 hψ₂_i₂
      have hy₂_i₂_pos : 0 < y₂ i₂ := (hy₂_nn i₂).lt_of_ne' (hthird i₂ hi₂0 hi₂1)
      let t₂ : ℝ := y₂ i₂ / ψ₂ (poly i₂)
      let y : Fin n → ℝ := fun j ↦ y₂ j - t₂ * ψ₂ (poly j)
      have hy_nn : ∀ j : Fin n, 0 ≤ y j := fun j ↦ by
        by_cases hj : j ∈ J₂
        · have hψ_pos := (Finset.mem_filter.mp hj).2
          have hle := hi₂_min j hj
          dsimp [y, t₂]
          rw [le_div_iff₀ hψ_pos] at hle
          linarith
        · have hψ_nonpos : ψ₂ (poly j) ≤ 0 := by simpa [J₂] using hj
          have ht₂_pos : 0 < t₂ := div_pos hy₂_i₂_pos hψ₂_i₂
          dsimp [y]
          nlinarith [hy₂_nn j]
      have hy_range : (fun j ↦ t₂ * ψ₂ (poly j)) ∈
          LinearMap.range (stressAffineEvalMap (fun i ↦ poly i)) :=
        Submodule.smul_mem _ t₂ (mem_range_stressAffineEvalMap_of_affineMap poly ψ₂)
      have hy_not : y ∉ LinearMap.range (stressAffineEvalMap (fun i ↦ poly i)) := by
        intro hmem
        have hsum : y + (fun j ↦ t₂ * ψ₂ (poly j)) = y₂ := by ext j; dsimp [y]; ring
        exact hy₂_not (hsum ▸ Submodule.add_mem _ hmem hy_range)
      have hy_ker : y ∈ LinearMap.ker (stressMatrix ω).mulVecLin := by
        have hsub : y₂ - (fun j ↦ t₂ * ψ₂ (poly j)) = y := rfl
        exact hsub ▸ Submodule.sub_mem _ hy₂_ker
          (range_stressAffineEvalMap_le_ker_stressMatrix hω hy_range)
      exact ⟨y, i₂, hi₂0.symm, hi₂1.symm, hy_nn,
        by simp [y, hy₂_i₀, hψ₂_i₀],
        by simp [y, hy₂_i₁, hψ₂_i₁],
        by dsimp [y, t₂]; rw [div_mul_cancel₀ _ hψ₂_i₂.ne', sub_self],
        hy_not, hy_ker⟩
  -- Since y ∉ range (and 0 ∈ range), y ≠ 0, so there exists v₀ with 0 < y v₀
  have hy_ne0 : y ≠ 0 := fun h0 ↦ hy_not (h0 ▸ Submodule.zero_mem _)
  obtain ⟨v₀, hv₀⟩ : ∃ v₀ : Fin n, 0 < y v₀ := by
    by_contra hno
    push Not at hno
    exact hy_ne0 (funext fun j ↦ le_antisymm (hno j) (hy_nn j))
  -- Step 1d: arc partition (a, b, S, B) and decoupling ω_{ij} = 0 on S × B
  obtain ⟨a, b, S, B, hya, hyb, hab_ne, hba_ge, hba_le, hrot_a, hsymm_a, haS, hbS, haB, hbB,
      hdisj, hcover, hS_pos, hS_bounds, hB_bounds⟩ :=
    exists_arc_partition_of_nonneg_three_zeros hn4 hy_nn hv₀ hi₁_ne.symm h02 h12
      hy_z0 hy_z1 hy_z2
  let ℓ : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] ℝ := areaFormAffineMap (poly a - poly b) (poly a)
  let q : Fin n → ℝ := fun i ↦ ℓ (poly i)
  have hq_apply : ∀ z : Fin n,
      q z = stdPlaneOrientation.areaForm (poly a - poly b) (poly z - poly a) := fun _ ↦ rfl
  have hq_a : q a = 0 := by rw [hq_apply, sub_self, map_zero]
  have hq_b : q b = 0 := by
    rw [hq_apply, show poly b - poly a = -(poly a - poly b) by abel, map_neg,
      stdPlaneOrientation.areaForm_apply_self, neg_zero]
  have hq_S : ∀ i ∈ S, 0 < q i := fun i hiS ↦ by
    obtain ⟨hi0, hib⟩ := hS_bounds i hiS
    have hpos := areaForm_sub_pos_of_cyclic_lt hconv hi0 hib
    rw [hq_apply, show poly a - poly b = -(poly b - poly a) by abel, map_neg, LinearMap.neg_apply,
      stdPlaneOrientation.areaForm_swap, neg_neg]
    exact hpos
  have hq_B : ∀ j ∈ B, q j < 0 := fun j hjB ↦ by
    have hbj := hB_bounds j hjB
    have hb0 : 0 < (b - a).val := by omega
    have hpos := areaForm_sub_pos_of_cyclic_lt hconv hb0 hbj
    rw [hq_apply, show poly a - poly b = -(poly b - poly a) by abel, map_neg, LinearMap.neg_apply]
    linarith
  have hq_ker : q ∈ LinearMap.ker (stressMatrix ω).mulVecLin :=
    range_stressAffineEvalMap_le_ker_stressMatrix hω
      (mem_range_stressAffineEvalMap_of_affineMap poly ℓ)
  have hker_row : ∀ (f : Fin n → ℝ), f ∈ LinearMap.ker (stressMatrix ω).mulVecLin →
      ∀ i : Fin n, ∑ j : Fin n, ω i j * (f i - f j) = 0 := fun f hf i ↦ by
    have hi := congr_fun (LinearMap.mem_ker.mp hf) i
    rw [Matrix.mulVecLin_apply] at hi
    have hsm := hω.1.sum_stressMatrix_smul f i
    simp only [smul_eq_mul] at hsm
    simpa [Matrix.mulVec, dotProduct, hsm] using hi
  have hSB_nonbdy : ∀ i ∈ S, ∀ j ∈ B,
      j ≠ i ∧ j ≠ finRotate n i ∧ finRotate n j ≠ i := fun i hiS j hjB ↦ by
    obtain ⟨hi0, hib⟩ := hS_bounds i hiS
    have hbj := hB_bounds j hjB
    have hij : j ≠ i := fun h ↦ by subst h; omega
    have hj_rot : j ≠ finRotate n i := fun h ↦ by
      have hdiff : finRotate n i - a = (i - a) + 1 := by rw [finRotate_apply]; abel
      have hval : (finRotate n i - a).val = (i - a).val + 1 := by
        rw [hdiff, Fin.val_add, hval1_fin, Nat.mod_eq_of_lt (by omega)]
      rw [h] at hbj
      omega
    have hi_rot : finRotate n j ≠ i := fun h ↦ by
      have hdiff : finRotate n j - a = (j - a) + 1 := by rw [finRotate_apply]; abel
      by_cases hlast : (j - a).val + 1 = n
      · have hzero : finRotate n j - a = 0 := by
          apply Fin.ext
          rw [hdiff, Fin.val_add, hval1_fin, hlast, Nat.mod_self, Fin.val_zero]
        have ha_eq : finRotate n j = a := sub_eq_zero.mp hzero
        exact haS (ha_eq ▸ h ▸ hiS)
      · have hjlt : (j - a).val + 1 < n := by
          have := (j - a).isLt
          omega
        have hval : (finRotate n j - a).val = (j - a).val + 1 := by
          rw [hdiff, Fin.val_add, hval1_fin, Nat.mod_eq_of_lt hjlt]
        rw [h] at hval
        omega
    exact ⟨hij, hj_rot, hi_rot⟩
  have huniv_eq : (Finset.univ : Finset (Fin n)) = S ∪ B ∪ {a, b} := by
    ext z
    simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
      true_iff]
    rcases hcover z with h | h | h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
    · exact Or.inl (Or.inr h)
  have hdisj_SB_ab : Disjoint (S ∪ B) {a, b} := by
    rw [Finset.disjoint_left]
    intro z hz hmem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases Finset.mem_union.mp hz with hzS | hzB <;>
      rcases hmem with rfl | rfl <;> contradiction
  have hSB_zero : ∀ i ∈ S, ∀ j ∈ B, ω i j = 0 := by
    have hcomb0 : ∑ i ∈ S, (y i * (∑ j : Fin n, ω i j * (q i - q j)) -
        q i * (∑ j : Fin n, ω i j * (y i - y j))) = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [hker_row q hq_ker i, hker_row y hy_ker i, mul_zero, mul_zero, sub_self]
    have hrewrite : ∀ i ∈ S,
        y i * (∑ j : Fin n, ω i j * (q i - q j)) - q i * (∑ j : Fin n, ω i j * (y i - y j)) =
          ∑ j : Fin n, ω i j * (q i * y j - y i * q j) := fun i _ ↦ by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    have hsum_all : ∑ i ∈ S, ∑ j : Fin n, ω i j * (q i * y j - y i * q j) = 0 := by
      rw [← Finset.sum_congr rfl hrewrite]; exact hcomb0
    have hsplit_j : ∀ i ∈ S, ∑ j : Fin n, ω i j * (q i * y j - y i * q j) =
        (∑ j ∈ S, ω i j * (q i * y j - y i * q j)) +
        (∑ j ∈ B, ω i j * (q i * y j - y i * q j)) := fun i _ ↦ by
      rw [huniv_eq, Finset.sum_union hdisj_SB_ab, Finset.sum_union hdisj,
        Finset.sum_pair hab_ne, hya, hq_a, hyb, hq_b]
      simp
    rw [Finset.sum_congr rfl hsplit_j, Finset.sum_add_distrib] at hsum_all
    have hSS : ∑ i ∈ S, ∑ j ∈ S, ω i j * (q i * y j - y i * q j) = 0 :=
      sum_sum_antisymm_mul_eq_zero S hω.1.symm fun i j ↦ by ring
    rw [hSS, zero_add] at hsum_all
    have hnonpos : ∀ i ∈ S, ∑ j ∈ B, ω i j * (q i * y j - y i * q j) ≤ 0 := fun i hiS ↦
      Finset.sum_nonpos fun j hjB ↦ by
        obtain ⟨hij, hj_rot, hi_rot⟩ := hSB_nonbdy i hiS j hjB
        have hω_le := hint i j hij hj_rot hi_rot
        have hpos_det : 0 < q i * y j - y i * q j := by
          have := hq_S i hiS; have := hS_pos i hiS; have := hq_B j hjB; have := hy_nn j
          nlinarith
        exact mul_nonpos_of_nonpos_of_nonneg hω_le hpos_det.le
    have hall_i : ∀ i ∈ S, ∑ j ∈ B, ω i j * (q i * y j - y i * q j) = 0 := fun i hiS ↦ by
      have hneg := (Finset.sum_eq_zero_iff_of_nonneg fun r hr ↦ neg_nonneg.mpr (hnonpos r hr)).mp
        (by rw [Finset.sum_neg_distrib, hsum_all, neg_zero])
      linarith [hneg i hiS]
    intro i hiS j hjB
    have hall_j : ∀ j ∈ B, ω i j * (q i * y j - y i * q j) = 0 := fun r hr ↦ by
      have hneg := (Finset.sum_eq_zero_iff_of_nonneg fun r hr ↦ neg_nonneg.mpr (by
        obtain ⟨hir, hr_rot, hi_rot⟩ := hSB_nonbdy i hiS r hr
        have hpos_det : 0 < q i * y r - y i * q r := by
          have := hq_S i hiS; have := hS_pos i hiS; have := hq_B r hr; have := hy_nn r
          nlinarith
        exact mul_nonpos_of_nonpos_of_nonneg (hint i r hir hr_rot hi_rot) hpos_det.le)).mp
        (by rw [Finset.sum_neg_distrib, hall_i i hiS, neg_zero])
      linarith [hneg r hr]
    have hpos_det : 0 < q i * y j - y i * q j := by
      have := hq_S i hiS; have := hS_pos i hiS; have := hq_B j hjB; have := hy_nn j
      nlinarith
    exact (mul_eq_zero.mp (hall_j j hjB)).resolve_right hpos_det.ne'
  -- Step 1e: collinear force balance along poly b - poly a
  have hba_ne0 : poly b - poly a ≠ 0 := sub_ne_zero.mpr (hpinj.ne hab_ne.symm)
  let a₁ : Fin n := finRotate n a
  let a' : Fin n := (finRotate n).symm a
  have ha₁_ne : a₁ ≠ a := fun h ↦ haS (h ▸ hrot_a)
  have ha'_ne : a' ≠ a := fun h ↦ haB (h ▸ hsymm_a)
  have hS_force : ∃ lamS : ℝ, lamS < 0 ∧
      ∑ i ∈ S, ω i a • (poly i - poly a) = lamS • (poly b - poly a) := by
    refine arc_force_parallel_neg hω S a b a₁ hba_ne0 (sub_ne_zero.mpr (hpinj.ne ha₁_ne))
      haS hbS hab_ne hrot_a ?_ ?_ ?_ (poly a₁ - poly a) ?_ ?_ ?_
    · intro i hiS j hjS hja hjb
      rcases hcover j with hjS' | rfl | rfl | hjB
      · exact (hjS hjS').elim
      · exact (hja rfl).elim
      · exact (hjb rfl).elim
      · exact hSB_zero i hiS j hjB
    · rw [hω.1.symm]; exact hbdy a
    · intro i hi
      obtain ⟨hi_ne, hiS⟩ := Finset.mem_erase.mp hi
      obtain ⟨hi0, hib⟩ := hS_bounds i hiS
      have hia : i ≠ a := fun h ↦ haS (h ▸ hiS)
      have hia₁ : i ≠ finRotate n a := hi_ne
      have hrot_ia : finRotate n i ≠ a := by
        intro h
        have hdiff : finRotate n i - a = (i - a) + 1 := by rw [finRotate_apply]; abel
        have hlt : (i - a).val + 1 < n := by omega
        have hval : (finRotate n i - a).val = (i - a).val + 1 := by
          rw [hdiff, Fin.val_add, hval1_fin, Nat.mod_eq_of_lt hlt]
        rw [h, sub_self, Fin.val_zero] at hval
        omega
      rw [hω.1.symm]
      exact hint a i hia hia₁ hrot_ia
    · exact stdPlaneOrientation.areaForm_apply_self _
    · have ha₁_diff : (a₁ - a).val = 1 := by
        have hdiff : a₁ - a = (1 : Fin n) := by dsimp [a₁]; rw [finRotate_apply]; abel
        rw [hdiff, hval1_fin]
      exact areaForm_sub_pos_of_cyclic_lt hconv (by omega) (by omega)
    · intro i hi
      obtain ⟨hi_ne, hiS⟩ := Finset.mem_erase.mp hi
      obtain ⟨hi0, _⟩ := hS_bounds i hiS
      have ha₁_diff : (a₁ - a).val = 1 := by
        have hdiff : a₁ - a = (1 : Fin n) := by dsimp [a₁]; rw [finRotate_apply]; abel
        rw [hdiff, hval1_fin]
      have h1_lt : 1 < (i - a).val := by
        refine lt_of_le_of_ne hi0 (fun heq ↦ hi_ne ?_)
        apply sub_left_injective (b := a)
        apply Fin.ext
        rw [ha₁_diff, heq]
      exact areaForm_sub_pos_of_cyclic_lt hconv (by omega) (by omega)
  have hB_force : ∃ lamB : ℝ, lamB < 0 ∧
      ∑ j ∈ B, ω j a • (poly j - poly a) = lamB • (poly b - poly a) := by
    have ha'_diff : (a' - a).val = n - 1 := by
      have hsym : a' = a - 1 := by
        apply (finRotate n).injective
        dsimp [a']; rw [Equiv.apply_symm_apply, finRotate_apply]; abel
      have hdiff : a' - a = (-1 : Fin n) := by rw [hsym]; abel
      have h1ne : (1 : Fin n) ≠ 0 := fun h ↦ by
        have hv := congrArg Fin.val h
        rw [hval1_fin, Fin.val_zero] at hv
        omega
      rw [hdiff, Fin.val_neg]
      split_ifs with h0
      · exact (h1ne h0).elim
      · rw [hval1_fin]
    refine arc_force_parallel_neg hω B a b a' hba_ne0 (sub_ne_zero.mpr (hpinj.ne ha'_ne))
      haB hbB hab_ne hsymm_a ?_ ?_ ?_ (poly a - poly a') ?_ ?_ ?_
    · intro j hjB i hiB hia hib
      rcases hcover i with hiS | rfl | rfl | hiB'
      · rw [hω.1.symm]; exact hSB_zero i hiS j hjB
      · exact (hia rfl).elim
      · exact (hib rfl).elim
      · exact (hiB hiB').elim
    · have ha'_rot : finRotate n a' = a := (finRotate n).apply_symm_apply a
      simpa [ha'_rot] using hbdy a'
    · intro j hj
      obtain ⟨hj_ne, hjB⟩ := Finset.mem_erase.mp hj
      have hbj := hB_bounds j hjB
      have hja : j ≠ a := fun h ↦ haB (h ▸ hjB)
      have hja₁ : j ≠ finRotate n a := fun h ↦ by
        have hdiff : finRotate n a - a = (1 : Fin n) := by rw [finRotate_apply]; abel
        have hval : (finRotate n a - a).val = 1 := by rw [hdiff, hval1_fin]
        rw [← h] at hval; omega
      have hrot_ja : finRotate n j ≠ a := fun h ↦ hj_ne ((finRotate n).injective (by
        have ha'_rot : finRotate n a' = a := (finRotate n).apply_symm_apply a
        rw [h, ha'_rot]))
      rw [hω.1.symm]
      exact hint a j hja hja₁ hrot_ja
    · rw [show poly a' - poly a = -(poly a - poly a') by abel, map_neg,
        stdPlaneOrientation.areaForm_apply_self, neg_zero]
    · have hpos := areaForm_sub_pos_of_cyclic_lt hconv (by omega : 0 < (b - a).val)
        (by rw [ha'_diff]; omega)
      rw [show poly a - poly a' = -(poly a' - poly a) by abel, map_neg, LinearMap.neg_apply,
        stdPlaneOrientation.areaForm_swap, neg_neg]
      exact hpos
    · intro j hj
      obtain ⟨hj_ne, hjB⟩ := Finset.mem_erase.mp hj
      have hbj := hB_bounds j hjB
      have hja_lt : (j - a).val < n - 1 := by
        refine lt_of_le_of_ne (by have := (j - a).isLt; omega) (fun heq ↦ hj_ne ?_)
        apply sub_left_injective (b := a)
        exact Fin.ext (heq.trans ha'_diff.symm)
      have hpos := areaForm_sub_pos_of_cyclic_lt hconv (by omega : 0 < (j - a).val)
        (by rw [ha'_diff]; omega)
      rw [show poly a - poly a' = -(poly a' - poly a) by abel, map_neg, LinearMap.neg_apply,
        stdPlaneOrientation.areaForm_swap, neg_neg]
      exact hpos
  obtain ⟨lamS, hlamS_lt, hlamS⟩ := hS_force
  obtain ⟨lamB, hlamB_lt, hlamB⟩ := hB_force
  have heq_a : ∑ j : Fin n, ω a j • (poly a - poly j) =
      -((lamS + lamB + ω a b) • (poly b - poly a)) := by
    rw [huniv_eq, Finset.sum_union hdisj_SB_ab, Finset.sum_union hdisj, Finset.sum_pair hab_ne]
    have hS_neg : ∑ i ∈ S, ω a i • (poly a - poly i) = -(lamS • (poly b - poly a)) := by
      rw [← hlamS, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hω.1.symm a i, show poly a - poly i = -(poly i - poly a) by abel, smul_neg]
    have hB_neg : ∑ j ∈ B, ω a j • (poly a - poly j) = -(lamB • (poly b - poly a)) := by
      rw [← hlamB, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hω.1.symm a j, show poly a - poly j = -(poly j - poly a) by abel, smul_neg]
    have hab_neg : ω a b • (poly a - poly b) = -(ω a b • (poly b - poly a)) := by
      rw [show poly a - poly b = -(poly b - poly a) by abel, smul_neg]
    rw [hS_neg, hB_neg, sub_self, smul_zero, zero_add, hab_neg,
      ← neg_add, ← neg_add, ← add_smul, ← add_smul]
  rw [hω.2 a, eq_comm, neg_eq_zero, smul_eq_zero] at heq_a
  have hsum_zero : lamS + lamB + ω a b = 0 := heq_a.resolve_right hba_ne0
  have hab_nonbdy_1 : b ≠ a := hab_ne.symm
  have hab_nonbdy_2 : b ≠ finRotate n a := by
    intro h
    have hdiff : finRotate n a - a = (1 : Fin n) := by rw [finRotate_apply]; abel
    have hval : (finRotate n a - a).val = 1 := by rw [hdiff, hval1_fin]
    rw [← h] at hval
    omega
  have hab_nonbdy_3 : finRotate n b ≠ a := by
    intro h
    have hdiff : finRotate n b - a = (b - a) + 1 := by rw [finRotate_apply]; abel
    have hval : (finRotate n b - a).val = (b - a).val + 1 := by
      rw [hdiff, Fin.val_add, hval1_fin, Nat.mod_eq_of_lt (by omega)]
    rw [h, sub_self, Fin.val_zero] at hval
    omega
  have hω_ab_le : ω a b ≤ 0 := hint a b hab_nonbdy_1 hab_nonbdy_2 hab_nonbdy_3
  linarith

/-- **Maximal rank of boundary-positive stresses**: under the hypotheses of
`EuclideanGeometry.ker_stressMatrix_eq_range_stressAffineEvalMap_of_isStrictlyPosConvex`,
$\mathrm{rank}(\Omega(\omega)) = n - 3$. -/
theorem rank_stressMatrix_eq_of_isStrictlyPosConvex {n : ℕ} (hn4 : 4 ≤ n)
    {poly : Polygon (EuclideanSpace ℝ (Fin 2)) n}
    (hconv : poly.IsStrictlyPosConvex stdPlaneOrientation) {ω : Fin n → Fin n → ℝ}
    (hω : IsEquilibriumStress (⊤ : SimpleGraph (Fin n)) (fun i ↦ poly i) ω)
    (hbdy : ∀ i : Fin n, 0 < ω i (finRotate n i))
    (hint : ∀ i j : Fin n, j ≠ i → j ≠ finRotate n i → finRotate n j ≠ i → ω i j ≤ 0) :
    (stressMatrix ω).rank = n - 3 := by
  have hker := ker_stressMatrix_eq_range_stressAffineEvalMap_of_isStrictlyPosConvex
    hn4 hconv hω hbdy hint
  have hspan := affineSpan_range_eq_top_of_isStrictlyPosConvex hconv
  have hdim_range := finrank_range_stressAffineEvalMap_of_affineSpan_eq_top hspan
  have hdim_ker : Module.finrank ℝ (LinearMap.ker (stressMatrix ω).mulVecLin) = 3 := by
    rw [hker, hdim_range]
  have hrn : (stressMatrix ω).rank +
      Module.finrank ℝ (LinearMap.ker (stressMatrix ω).mulVecLin) = n := by
    simpa [Matrix.finrank_range_mulVecLin, Module.finrank_fintype_fun_eq_card] using
      LinearMap.finrank_range_add_finrank_ker (stressMatrix ω).mulVecLin
  omega

end KernelIdentification

end EuclideanGeometry

