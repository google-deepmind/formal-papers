module

public import PaperLib.Dynamics.Circle.ExpandingMap

/-!
# Equal-Arc Partitions, Dyadic Arcs, and Binary Word Coding on the Circle

Geometry, Markov transition theory, intersection criteria, and binary sliding-window word coding
for equal-arc partitions and dyadic arcs on `UnitAddCircle` under `circleMulMap m` ($m \ge 1$) and
the circle doubling map `circleMulMap 2`.

## Main declarations
- Circle arc helpers: `Dynamics.isConnected_circleIcc`, `Dynamics.isConnected_circleIoo`,
  `Dynamics.nonempty_circleIcc_inter_iff`, `Dynamics.nonempty_circleIoo_inter_iff`,
  `Dynamics.circleIcc_inter_preimage_circleMulMap`.
- Equal-arc partitions: `Dynamics.equalArcPartition`, regularity, diameter, Markov covering &
  interior-overlap equivalences (`equalArcPartition_subset_image_circleMulMap_iff`,
  `equalArcPartition_subset_image_of_inter_interior_nonempty`), and the $N = 2$ disconnectedness
  witness `Dynamics.not_isConnected_equalArcPartition_two_zero_inter_preimage` (sharp at $N = 4$).
- Dyadic arcs: `Dynamics.dyadicArc`, periodicity (`dyadicArc_add_pow`, `dyadicArc_mod`,
  `dyadicArc_eq_iff`), regularity, diameter, images under `circleMulMap 2`, subdivision,
  same-level and consecutive-level intersection windows (`nonempty_dyadicArc_inter_self_iff`,
  `nonempty_dyadicArc_inter_succ_iff`), and `Dynamics.dyadicArc_inter_preimage_eq`.
- Binary word coding ($N = 2^k$): `Dynamics.IsDyadicAdmissibleWord`, `Dynamics.dyadicWordToNatAux`,
  `Dynamics.dyadicWordIndex`, `Dynamics.dyadicWordOfIndex`, `Dynamics.dyadicWordEquiv`,
  `Dynamics.dyadicWordIndex_tail_eq_mod`, and exact cylinder identification
  `Dynamics.iInter_preimage_equalArcPartition_pow_eq_dyadicArc` ($k \ge 2$).
-/

@[expose] public section

namespace Dynamics
open Function Set

section CircleArcHelpers
private lemma univ_ne_circleIoo_zero_one :
    (Set.univ : Set UnitAddCircle) ≠ circleIoo (0 : ℝ) 1 := fun h ↦ by
  have h0 : (0 : UnitAddCircle) ∈ circleIoo (0 : ℝ) 1 := h ▸ mem_univ _
  rw [show circleIoo (0 : ℝ) 1 = {((0 : ℝ) : UnitAddCircle)}ᶜ by
    simpa using circleIoo_eq_compl_singleton (0 : ℝ)] at h0; exact h0 (by simp)

/-- Every closed circle arc `circleIcc a b` with $a \le b$ is connected. -/
theorem isConnected_circleIcc {a b : ℝ} (hab : a ≤ b) : IsConnected (circleIcc a b) :=
  circleIcc_def a b ▸ (isConnected_Icc hab).image _ (AddCircle.continuous_mk' 1).continuousOn

/-- Every open circle arc `circleIoo a b` with $a < b$ is connected. -/
theorem isConnected_circleIoo {a b : ℝ} (hab : a < b) : IsConnected (circleIoo a b) :=
  circleIoo_def a b ▸ (isConnected_Ioo hab).image _ (AddCircle.continuous_mk' 1).continuousOn

/-- Monotonicity of closed circle arcs under endpoint inclusion. -/
theorem circleIcc_mono {a₁ b₁ a₂ b₂ : ℝ} (ha : a₂ ≤ a₁) (hb : b₁ ≤ b₂) :
    circleIcc a₁ b₁ ⊆ circleIcc a₂ b₂ := by
  rw [circleIcc_def, circleIcc_def]; exact image_mono (Icc_subset_Icc ha hb)

/-- The union of adjacent closed circle arcs `[a, b]` and `[b, c]` equals `[a, c]`. -/
theorem circleIcc_union_circleIcc {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) :
    circleIcc a b ∪ circleIcc b c = circleIcc a c := by
  rw [circleIcc_def, circleIcc_def, circleIcc_def, ← image_union, Icc_union_Icc_eq_Icc hab hbc]

/-- Two nonempty closed circle arcs intersect iff some integer translate overlaps. -/
theorem nonempty_circleIcc_inter_iff {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) :
    (circleIcc a b ∩ circleIcc c d).Nonempty ↔ ∃ k : ℤ, a ≤ d + k ∧ c + k ≤ b := by
  refine ⟨fun ⟨z, hz1, hz2⟩ ↦ ?_, fun ⟨k, h1, h2⟩ ↦ ?_⟩
  · obtain ⟨x, ⟨hax, hxb⟩, rfl⟩ := (mem_circleIcc_iff a b z).mp hz1
    obtain ⟨y, ⟨hcy, hyd⟩, hyx⟩ := (mem_circleIcc_iff c d _).mp hz2
    obtain ⟨k, hk⟩ := (UnitAddCircle.coe_eq_coe_iff_exists_int_sub x y).mp hyx.symm
    exact ⟨k, by linarith, by linarith⟩
  · let x : ℝ := max a (c + k); have : x ≤ d + k := max_le h1 (by linarith)
    exact ⟨(x : UnitAddCircle),
      (mem_circleIcc_iff a b _).mpr ⟨x, ⟨le_max_left _ _, max_le hab h2⟩, rfl⟩,
      (mem_circleIcc_iff c d _).mpr ⟨x - k,
        ⟨by linarith [le_max_right a (c + k)], by linarith⟩, UnitAddCircle.coe_sub_int x k⟩⟩

/-- Two nonempty open circle arcs intersect iff some integer translate overlaps. -/
theorem nonempty_circleIoo_inter_iff {a b c d : ℝ} (hab : a < b) (hcd : c < d) :
    (circleIoo a b ∩ circleIoo c d).Nonempty ↔ ∃ k : ℤ, a < d + k ∧ c + k < b := by
  refine ⟨fun ⟨z, hz1, hz2⟩ ↦ ?_, fun ⟨k, h1, h2⟩ ↦ ?_⟩
  · obtain ⟨x, ⟨hax, hxb⟩, rfl⟩ := (mem_circleIoo_iff a b z).mp hz1
    obtain ⟨y, ⟨hcy, hyd⟩, hyx⟩ := (mem_circleIoo_iff c d _).mp hz2
    obtain ⟨k, hk⟩ := (UnitAddCircle.coe_eq_coe_iff_exists_int_sub x y).mp hyx.symm
    exact ⟨k, by linarith, by linarith⟩
  · let l := max a (c + k); let r := min b (d + k)
    have hlr : l < r := lt_min (max_lt hab h2) (max_lt h1 (by linarith))
    let x := (l + r) / 2
    have hlx : l < x := by dsimp only [x]; linarith
    have hxr : x < r := by dsimp only [x]; linarith
    exact ⟨(x : UnitAddCircle), (mem_circleIoo_iff a b _).mpr
        ⟨x, ⟨(le_max_left _ _).trans_lt hlx, hxr.trans_le (min_le_left _ _)⟩, rfl⟩,
      (mem_circleIoo_iff c d _).mpr ⟨x - k,
        ⟨by linarith [le_max_right a (c + k)], by linarith [min_le_right b (d + k)]⟩,
        UnitAddCircle.coe_sub_int x k⟩⟩

private lemma nonempty_circleIoo_div_inter_iff {N : ℕ} (hN : 0 < N) {a b c : ℤ} (hab : a < b) :
    (circleIoo ((a : ℝ) / N) ((b : ℝ) / N) ∩
        circleIoo ((c : ℝ) / N) (((c : ℝ) + 1) / N)).Nonempty ↔
      ∃ k : ℤ, a ≤ c + k * N ∧ c + 1 + k * N ≤ b := by
  have hN_r : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  rw [nonempty_circleIoo_inter_iff (div_lt_div_of_pos_right (by exact_mod_cast hab) hN_r)
    (div_lt_div_of_pos_right (by linarith) hN_r)]
  refine exists_congr fun k ↦ ?_
  rw [show ((c : ℝ) + 1) / N + k = ((c + 1 + k * N : ℤ) : ℝ) / N by push_cast; field_simp,
    show (c : ℝ) / N + k = ((c + k * N : ℤ) : ℝ) / N by push_cast; field_simp,
    div_lt_div_iff_of_pos_right hN_r, div_lt_div_iff_of_pos_right hN_r]
  norm_cast; omega

/-- Preimage contraction under `circleMulMap m` ($m \ge 1$): if $m (b - a) < 1$ and
$[c, d] \subseteq [m a, m b]$, then $[a, b]_{\mathbb{S}} \cap E_m^{-1}([c, d]_{\mathbb{S}})
= [c / m, d / m]_{\mathbb{S}}$. -/
theorem circleIcc_inter_preimage_circleMulMap {m : ℕ} (hm : 1 ≤ m) {a b c d : ℝ}
    (hlen : (m : ℝ) * (b - a) < 1) (hac : (m : ℝ) * a ≤ c) (hdb : d ≤ (m : ℝ) * b) :
    circleIcc a b ∩ circleMulMap m ⁻¹' circleIcc c d = circleIcc (c / m) (d / m) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  ext z; simp only [mem_inter_iff, mem_preimage, mem_circleIcc_iff, mem_Icc]; constructor
  · rintro ⟨⟨x, ⟨hax, hxb⟩, rfl⟩, ⟨y, ⟨hcy, hyd⟩, hy⟩⟩
    rw [circleMulMap_coe] at hy
    obtain ⟨r, hr⟩ := (UnitAddCircle.coe_eq_coe_iff_exists_int_sub ((m : ℝ) * x) y).mp hy.symm
    have := mul_le_mul_of_nonneg_left hax hm_pos.le
    have := mul_le_mul_of_nonneg_left hxb hm_pos.le
    have : (-1 : ℤ) < r := by exact_mod_cast (by linarith : (-1 : ℝ) < r)
    have : r < (1 : ℤ) := by exact_mod_cast (by linarith : (r : ℝ) < 1)
    rw [show r = 0 by omega, Int.cast_zero] at hr
    exact ⟨x, ⟨(div_le_iff₀' hm_pos).mpr (by linarith), (le_div_iff₀' hm_pos).mpr (by linarith)⟩,
      rfl⟩
  · rintro ⟨x, ⟨hcx, hxd⟩, rfl⟩
    have hlo : c ≤ (m : ℝ) * x := (div_le_iff₀' hm_pos).mp hcx
    have hhi : (m : ℝ) * x ≤ d := (le_div_iff₀' hm_pos).mp hxd
    exact ⟨⟨x, ⟨le_of_mul_le_mul_left (hac.trans hlo) hm_pos,
      le_of_mul_le_mul_left (hhi.trans hdb) hm_pos⟩, rfl⟩,
      ⟨(m : ℝ) * x, ⟨hlo, hhi⟩, (circleMulMap_coe m x).symm⟩⟩
end CircleArcHelpers

/-! ### Equal-arc partitions on `UnitAddCircle` -/

section EqualArcPartition
/-- Equal-arc partition of `UnitAddCircle` into $N$ arcs $A_i = [i / N, (i + 1) / N]_{\mathbb{S}}$.
-/
noncomputable def equalArcPartition (N : ℕ) : Fin N → Set UnitAddCircle :=
  fun i ↦ circleIcc ((i : ℝ) / N) (((i : ℝ) + 1) / N)

lemma equalArcPartition_def (N : ℕ) :
    equalArcPartition N = fun i : Fin N ↦ circleIcc ((i : ℝ) / N) (((i : ℝ) + 1) / N) := rfl

lemma equalArcPartition_apply (N : ℕ) (i : Fin N) :
    equalArcPartition N i = circleIcc ((i : ℝ) / N) (((i : ℝ) + 1) / N) := rfl

@[simp, grind =] lemma mem_equalArcPartition_iff (N : ℕ) (i : Fin N) (z : UnitAddCircle) :
    z ∈ equalArcPartition N i ↔
      ∃ x ∈ Icc ((i : ℝ) / N) (((i : ℝ) + 1) / N), (x : UnitAddCircle) = z := Iff.rfl

private lemma equalArcPartition_endpoints_lt (N : ℕ) (i : Fin N) :
    (i : ℝ) / N < ((i : ℝ) + 1) / N :=
  div_lt_div_of_pos_right (by linarith) (Nat.cast_pos.mpr (Fin.pos i))

private lemma equalArcPartition_width (N : ℕ) (i : Fin N) :
    ((i : ℝ) + 1) / N - (i : ℝ) / N = 1 / (N : ℝ) := by ring

private lemma equalArcPartition_one_eq_univ (i : Fin 1) : equalArcPartition 1 i = Set.univ := by
  fin_cases i; rw [equalArcPartition_apply]; exact circleIcc_eq_univ_of_one_le (by norm_num)

/-- Every atom of `equalArcPartition N` is closed. -/
theorem isClosed_equalArcPartition (N : ℕ) (i : Fin N) : IsClosed (equalArcPartition N i) :=
  isClosed_circleIcc _ _

/-- Every atom of `equalArcPartition N` is compact. -/
theorem isCompact_equalArcPartition (N : ℕ) (i : Fin N) : IsCompact (equalArcPartition N i) :=
  isCompact_circleIcc _ _

/-- Every atom of `equalArcPartition N` is nonempty. -/
theorem nonempty_equalArcPartition (N : ℕ) (i : Fin N) : (equalArcPartition N i).Nonempty :=
  circleIcc_nonempty (equalArcPartition_endpoints_lt N i).le

/-- Every atom of `equalArcPartition N` is connected. -/
theorem isConnected_equalArcPartition (N : ℕ) (i : Fin N) : IsConnected (equalArcPartition N i) :=
  isConnected_circleIcc (equalArcPartition_endpoints_lt N i).le

/-- For $N \ge 2$, the topological interior of atom $i$ is `circleIoo (i / N) ((i + 1) / N)`. -/
theorem interior_equalArcPartition {N : ℕ} (hN : 2 ≤ N) (i : Fin N) :
    interior (equalArcPartition N i) = circleIoo ((i : ℝ) / N) (((i : ℝ) + 1) / N) := by
  refine interior_circleIcc_eq_circleIoo ?_
  rw [equalArcPartition_width, div_lt_one (by exact_mod_cast (by omega : 0 < N))]
  exact_mod_cast (by omega : 1 < N)

/-- Sharpness witness for `interior_equalArcPartition` at $N = 1$. -/
theorem not_interior_equalArcPartition_one :
    interior (equalArcPartition 1 0) ≠ circleIoo (0 : ℝ) 1 := by
  rw [equalArcPartition_one_eq_univ 0, interior_univ]; exact univ_ne_circleIoo_zero_one

/-- Every atom of `equalArcPartition N` is regular closed: `closure (interior (A i)) = A i`. -/
theorem closure_interior_equalArcPartition (N : ℕ) (i : Fin N) :
    closure (interior (equalArcPartition N i)) = equalArcPartition N i := by
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt (Fin.pos i)) with hN1 | hN2
  · subst hN1; rw [equalArcPartition_one_eq_univ i, interior_univ, closure_univ]
  · rw [interior_equalArcPartition hN2 i,
      closure_circleIoo_eq_circleIcc (equalArcPartition_endpoints_lt N i)]; rfl

/-- Every atom of `equalArcPartition N` has nonempty topological interior. -/
theorem nonempty_interior_equalArcPartition (N : ℕ) (i : Fin N) :
    (interior (equalArcPartition N i)).Nonempty := by
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt (Fin.pos i)) with hN1 | hN2
  · subst hN1; rw [equalArcPartition_one_eq_univ i, interior_univ]; exact ⟨0, mem_univ _⟩
  · rw [interior_equalArcPartition hN2 i]
    exact circleIoo_nonempty (equalArcPartition_endpoints_lt N i)

/-- Distinct atoms of `equalArcPartition N` have disjoint topological interiors. -/
theorem disjoint_interior_equalArcPartition {N : ℕ} {i j : Fin N} (hij : i ≠ j) :
    Disjoint (interior (equalArcPartition N i)) (interior (equalArcPartition N j)) := by
  have hN : 2 ≤ N := by by_contra hlt; exact hij (Fin.ext (by omega))
  rw [interior_equalArcPartition hN i, interior_equalArcPartition hN j, disjoint_iff_inter_eq_empty]
  by_contra hne
  have h := nonempty_circleIoo_div_inter_iff (by omega : 0 < N) (a := (i.val : ℤ))
    (b := (i.val : ℤ) + 1) (c := (j.val : ℤ)) (by omega); push_cast at h
  obtain ⟨k, h1, h2⟩ := h.mp (ne_empty_iff_nonempty.mp hne)
  have hmod : (i.val : ℤ) % N = (j.val : ℤ) % N := by
    rw [show (i.val : ℤ) = (j.val : ℤ) + k * N by omega, Int.add_mul_emod_self_right]
  rw [Int.emod_eq_of_lt (Nat.cast_nonneg _) (by exact_mod_cast i.isLt),
    Int.emod_eq_of_lt (Nat.cast_nonneg _) (by exact_mod_cast j.isLt)] at hmod
  exact hij (Fin.ext (by exact_mod_cast hmod))

/-- For every $N \ge 1$, the equal-arc partition covers `UnitAddCircle`. -/
theorem iUnion_equalArcPartition_eq_univ {N : ℕ} (hN : 1 ≤ N) :
    ⋃ i : Fin N, equalArcPartition N i = Set.univ := by
  refine eq_univ_iff_forall.mpr fun z ↦ ?_
  let x : ℝ := (AddCircle.equivIco (1 : ℝ) 0 z : ℝ); have hx :=
      (AddCircle.equivIco (1 : ℝ) 0 z).property
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hk_lt : ⌊(N : ℝ) * x⌋₊ < N := (Nat.floor_lt (mul_nonneg hN_pos.le hx.1)).mpr
    (by linarith [mul_lt_mul_of_pos_left (by linarith [hx.2] : x < 1) hN_pos])
  exact mem_iUnion.mpr ⟨⟨⌊(N : ℝ) * x⌋₊, hk_lt⟩, (mem_equalArcPartition_iff N _ z).mpr ⟨x,
    ⟨(div_le_iff₀' hN_pos).mpr (Nat.floor_le (mul_nonneg hN_pos.le hx.1)),
      (le_div_iff₀' hN_pos).mpr (Nat.lt_floor_add_one ((N : ℝ) * x)).le⟩, AddCircle.coe_equivIco⟩⟩

/-- For $N \ge 2$, every atom of `equalArcPartition N` has exact metric diameter $1 / N$. -/
theorem diam_equalArcPartition {N : ℕ} (hN : 2 ≤ N) (i : Fin N) :
    Metric.diam (equalArcPartition N i) = 1 / (N : ℝ) := by
  rw [equalArcPartition_apply, diam_circleIcc_of_le_half (equalArcPartition_endpoints_lt N i).le]
  · exact equalArcPartition_width N i
  · rw [equalArcPartition_width, div_le_div_iff₀ (Nat.cast_pos.mpr (by omega)) (by norm_num)]
    linarith [show (2 : ℝ) ≤ N by exact_mod_cast hN]

/-- Sharpness witness for `diam_equalArcPartition` at $N = 1$ ($1/2 \ne 1/1$). -/
theorem diam_equalArcPartition_one : Metric.diam (equalArcPartition 1 0) = 1 / 2 := by
  rw [equalArcPartition_one_eq_univ 0, diam_univ_unitAddCircle]

/-- For $m \ge 1$, `circleMulMap m` sends atom $i$ onto `[m i / N, m (i + 1) / N]`. -/
theorem image_circleMulMap_equalArcPartition {m : ℕ} (hm : 1 ≤ m) (N : ℕ) (i : Fin N) :
    circleMulMap m '' equalArcPartition N i =
      circleIcc ((m : ℝ) * (i : ℝ) / N) ((m : ℝ) * ((i : ℝ) + 1) / N) := by
  rw [equalArcPartition_apply, image_circleMulMap_circleIcc hm, mul_div_assoc, mul_div_assoc]

/-- For $m \ge 1, N \ge 2$, `circleMulMap m` sends `interior (A i)` onto `(m i / N, m(i+1) / N)`. -/
theorem image_circleMulMap_interior_equalArcPartition {m : ℕ} (hm : 1 ≤ m) {N : ℕ}
    (hN : 2 ≤ N) (i : Fin N) :
    circleMulMap m '' interior (equalArcPartition N i) =
      circleIoo ((m : ℝ) * (i : ℝ) / N) ((m : ℝ) * ((i : ℝ) + 1) / N) := by
  rw [interior_equalArcPartition hN i, image_circleMulMap_circleIoo hm]; simp only [mul_div_assoc]

private lemma exists_int_mul_window_iff {m N a b : ℕ} (hb : b < N) :
    (∃ k : ℤ, (m * a : ℤ) ≤ b + k * N ∧ (b : ℤ) + 1 + k * N ≤ m * ((a : ℤ) + 1)) ↔
      ∃ r : ℕ, r < m ∧ b = (m * a + r) % N := by
  have hmul : (m : ℤ) * ((a : ℤ) + 1) = (m : ℤ) * a + m := by ring
  refine ⟨fun ⟨k, h1, h2⟩ ↦ ?_, fun ⟨r, hrm, hr⟩ ↦ ?_⟩
  · let d : ℤ := (b : ℤ) + k * N - m * a
    have hd0 : 0 ≤ d := by linarith
    refine ⟨d.toNat, by omega, ?_⟩
    have hEq : ((m * a + d.toNat : ℕ) : ℤ) = b + k * N := by
      push_cast; linarith [Int.toNat_of_nonneg hd0]
    exact_mod_cast (show (((m * a + d.toNat) % N : ℕ) : ℤ) = b by
      rw [Int.natCast_emod, hEq, Int.add_mul_emod_self_right,
        Int.emod_eq_of_lt (Nat.cast_nonneg _) (by exact_mod_cast hb)]).symm
  · have hdiv : (b : ℤ) + ((m * a + r) / N : ℕ) * N = m * a + r := by
      exact_mod_cast (by rw [hr, mul_comm, Nat.mod_add_div'] : b + (m * a + r) / N * N = m * a + r)
    have : (r : ℤ) + 1 ≤ m := by exact_mod_cast hrm
    exact ⟨((m * a + r) / N : ℕ), by linarith [Nat.cast_nonneg (α := ℤ) r], by linarith⟩

/-- Exact arithmetic characterization of Markov covering under `circleMulMap m` ($m \ge 1$). -/
theorem equalArcPartition_subset_image_circleMulMap_iff {m : ℕ} (hm : 1 ≤ m) {N : ℕ}
    (i j : Fin N) :
    equalArcPartition N j ⊆ circleMulMap m '' equalArcPartition N i ↔
      ∃ r : ℕ, r < m ∧ j.val = (m * i.val + r) % N := by
  have hN_r : (0 : ℝ) < N := Nat.cast_pos.mpr (Fin.pos i)
  rw [← exists_int_mul_window_iff (a := i.val) j.isLt, image_circleMulMap_equalArcPartition hm N i]
  refine ⟨fun hsub ↦ ?_, fun ⟨k, h1, h2⟩ ↦ ?_⟩
  · let mid : ℝ := ((j.val : ℝ) + 1 / 2) / N
    have hmid : (mid : UnitAddCircle) ∈ equalArcPartition N j :=
      (mem_equalArcPartition_iff N j _).mpr ⟨mid,
        ⟨div_le_div_of_nonneg_right (by linarith) hN_r.le,
          div_le_div_of_nonneg_right (by linarith) hN_r.le⟩, rfl⟩
    obtain ⟨x, ⟨hx1, hx2⟩, hxm⟩ := (mem_circleIcc_iff _ _ _).mp (hsub hmid)
    obtain ⟨k, hk⟩ := (UnitAddCircle.coe_eq_coe_iff_exists_int_sub x mid).mp hxm
    have hmul : x * N = (j.val : ℝ) + 1 / 2 + k * N := by
      rw [show x = mid + k by linarith]; dsimp only [mid]; field_simp
    have h1 := mul_le_mul_of_nonneg_right hx1 hN_r.le
    have h2 := mul_le_mul_of_nonneg_right hx2 hN_r.le; field_simp at h1 h2
    have : (m * i.val : ℤ) < (j.val : ℤ) + k * N + 1 := by exact_mod_cast (by push_cast; linarith :
      ((m * i.val : ℤ) : ℝ) < ((j.val : ℤ) + k * N + 1 : ℤ))
    have : (j.val : ℤ) + k * N < m * ((i.val : ℤ) + 1) := by
        exact_mod_cast (by push_cast; linarith :
      ((j.val : ℤ) + k * N : ℝ) < (((m : ℤ) * ((i.val : ℤ) + 1) : ℤ) : ℝ))
    exact ⟨k, by omega, by omega⟩
  · rw [equalArcPartition_apply, ← circleIcc_add_int ((j.val : ℝ) / N) (((j.val : ℝ) + 1) / N) k]
    refine circleIcc_mono
      (by rw [show (j.val : ℝ) / N + k = ((j.val : ℝ) + k * N) / N by field_simp]
          exact div_le_div_of_nonneg_right (by exact_mod_cast h1) hN_r.le)
      (by rw [show ((j.val : ℝ) + 1) / N + k = ((j.val : ℝ) + 1 + k * N) / N by field_simp]
          exact div_le_div_of_nonneg_right (by exact_mod_cast h2) hN_r.le)

/-- Exact arithmetic characterization of interior image overlap under `circleMulMap m`. -/
theorem nonempty_image_interior_equalArcPartition_iff {m : ℕ} (hm : 1 ≤ m) {N : ℕ}
    (i j : Fin N) :
    (circleMulMap m '' interior (equalArcPartition N i) ∩
        interior (equalArcPartition N j)).Nonempty ↔
      ∃ r : ℕ, r < m ∧ j.val = (m * i.val + r) % N := by
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt (Fin.pos i)) with hN1 | hN2
  · obtain rfl : N = 1 := hN1.symm
    obtain rfl : i = 0 := Subsingleton.elim i 0; obtain rfl : j = 0 := Subsingleton.elim j 0
    rw [equalArcPartition_one_eq_univ 0, interior_univ,
      image_univ_of_surjective (surjective_circleMulMap hm), univ_inter]
    exact ⟨fun _ ↦ ⟨0, by omega, by simp⟩, fun _ ↦ ⟨0, mem_univ _⟩⟩
  · rw [image_circleMulMap_interior_equalArcPartition hm hN2 i, interior_equalArcPartition hN2 j,
      ← exists_int_mul_window_iff (a := i.val) j.isLt]
    have hlt : (m : ℤ) * i.val < m * ((i.val : ℤ) + 1) := by
      have : (0 : ℤ) < m := by exact_mod_cast hm
      nlinarith
    have h := nonempty_circleIoo_div_inter_iff (by omega : 0 < N) hlt (c := (j.val : ℤ))
    push_cast at h; exact h

/-- Markov equivalence: interior image overlap is equivalent to full atom covering. -/
theorem inter_interior_nonempty_iff_subset_image_equalArcPartition {m : ℕ} (hm : 1 ≤ m)
    {N : ℕ} (i j : Fin N) :
    (circleMulMap m '' interior (equalArcPartition N i) ∩
        interior (equalArcPartition N j)).Nonempty ↔
      equalArcPartition N j ⊆ circleMulMap m '' equalArcPartition N i := by
  rw [nonempty_image_interior_equalArcPartition_iff hm i j,
    equalArcPartition_subset_image_circleMulMap_iff hm i j]

/-- Markov transition property for `equalArcPartition N` under `circleMulMap m` ($m \ge 1$). -/
theorem equalArcPartition_subset_image_of_inter_interior_nonempty {m : ℕ} (hm : 1 ≤ m) {N : ℕ}
    {i j : Fin N} (h : (circleMulMap m '' interior (equalArcPartition N i) ∩
      interior (equalArcPartition N j)).Nonempty) :
    equalArcPartition N j ⊆ circleMulMap m '' equalArcPartition N i :=
  (inter_interior_nonempty_iff_subset_image_equalArcPartition hm i j).mp h

/-- Doubling transition criterion: atom `j` is covered iff `j ≡ 2 * i` or `2 * i + 1 (mod N)`. -/
theorem equalArcPartition_subset_image_circleMulMap_two_iff {N : ℕ} (i j : Fin N) :
    equalArcPartition N j ⊆ circleMulMap 2 '' equalArcPartition N i ↔
      j.val = (2 * i.val) % N ∨ j.val = (2 * i.val + 1) % N := by
  rw [equalArcPartition_subset_image_circleMulMap_iff (by omega : 1 ≤ 2) i j]
  refine ⟨fun ⟨r, hr, hj⟩ ↦ ?_, fun h ↦ h.elim
    (fun h0 ↦ ⟨0, by omega, by simpa using h0⟩) (fun h1 ↦ ⟨1, by omega, h1⟩)⟩
  rcases (by omega : r = 0 ∨ r = 1) with rfl | rfl
  exacts [Or.inl (by simpa using hj), Or.inr hj]

/-- Both atoms of `equalArcPartition 2` map onto the full circle under `circleMulMap 2`. -/
theorem equalArcPartition_two_image_eq_univ (i : Fin 2) :
    circleMulMap 2 '' equalArcPartition 2 i = Set.univ := by
  rw [image_circleMulMap_equalArcPartition (by omega : 1 ≤ 2) 2 i]
  exact circleIcc_eq_univ_of_one_le (by ring_nf; norm_num)

/-- The midpoint `(1 / 2 : UnitAddCircle)` does not belong to `circleIcc 0 (1 / 4)`. -/
theorem coe_half_notMem_circleIcc_zero_quarter :
    ((1 / 2 : ℝ) : UnitAddCircle) ∉ circleIcc (0 : ℝ) (1 / 4) := fun hmem ↦ by
  obtain ⟨x, ⟨hx0, hx1⟩, hxe⟩ := (mem_circleIcc_iff 0 (1 / 4) _).mp hmem
  obtain ⟨k, hk⟩ := (UnitAddCircle.coe_eq_coe_iff_exists_int_sub x (1 / 2)).mp hxe
  have : (-1 : ℤ) < k := by exact_mod_cast (by linarith : (-1 : ℝ) < k)
  have : k < (0 : ℤ) := by exact_mod_cast (by linarith : (k : ℝ) < 0)
  omega

/-- At $N = 2$, `equalArcPartition 2 0 ∩ circleMulMap 2 ⁻¹' equalArcPartition 2 0` equals
`[0, 1 / 4] ∪ {1 / 2}`. -/
theorem equalArcPartition_two_zero_inter_preimage_eq :
    equalArcPartition 2 0 ∩ circleMulMap 2 ⁻¹' equalArcPartition 2 0 =
      circleIcc (0 : ℝ) (1 / 4) ∪ {((1 / 2 : ℝ) : UnitAddCircle)} := by
  ext z
  simp only [mem_inter_iff, mem_preimage, mem_equalArcPartition_iff, mem_union, mem_circleIcc_iff,
    mem_singleton_iff, mem_Icc, Fin.val_zero, Nat.cast_zero, zero_div, zero_add, Nat.cast_ofNat]
  constructor
  · rintro ⟨⟨x, ⟨hx0, hx1⟩, rfl⟩, ⟨y, ⟨hy0, hy1⟩, hy⟩⟩
    rw [circleMulMap_coe] at hy
    obtain ⟨k, hk⟩ := (UnitAddCircle.coe_eq_coe_iff_exists_int_sub ((2 : ℝ) * x) y).mp hy.symm
    have : (-1 : ℤ) < k := by exact_mod_cast (by linarith : (-1 : ℝ) < k)
    have : k < (2 : ℤ) := by exact_mod_cast (by linarith : (k : ℝ) < 2)
    rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
    · rw [Int.cast_zero] at hk; exact Or.inl ⟨x, ⟨hx0, by linarith⟩, rfl⟩
    · rw [Int.cast_one] at hk; exact Or.inr (by rw [show x = 1 / 2 by linarith])
  · rintro (⟨x, ⟨hx0, hx1⟩, rfl⟩ | rfl)
    · exact ⟨⟨x, ⟨hx0, by linarith⟩, rfl⟩,
        ⟨2 * x, ⟨by linarith, by linarith⟩, (circleMulMap_coe 2 x).symm⟩⟩
    · refine ⟨⟨1 / 2, ⟨by norm_num, le_rfl⟩, rfl⟩, ⟨0, ⟨le_rfl, by norm_num⟩, ?_⟩⟩
      rw [circleMulMap_coe, show ((2 : ℕ) : ℝ) * (1 / 2 : ℝ) = (0 : ℝ) + (1 : ℤ) by norm_num,
        UnitAddCircle.coe_add_int]

/-- Negative connectedness witness (Erratum 4): at $N = 2$, the level-$2$ cylinder is **not**
connected. -/
theorem not_isConnected_equalArcPartition_two_zero_inter_preimage :
    ¬ IsConnected (equalArcPartition 2 0 ∩ circleMulMap 2 ⁻¹' equalArcPartition 2 0) := by
  rw [equalArcPartition_two_zero_inter_preimage_eq]; intro hconn
  let A : Set UnitAddCircle := circleIcc 0 (1 / 4)
  let B : Set UnitAddCircle := {((1 / 2 : ℝ) : UnitAddCircle)}
  have h0A : ((0 : ℝ) : UnitAddCircle) ∈ A :=
    (mem_circleIcc_iff 0 (1 / 4) _).mpr ⟨0, ⟨le_rfl, by norm_num⟩, rfl⟩
  have hsub : A ∪ B ⊆ Bᶜ ∪ Aᶜ := fun z _ ↦ if hz : z ∈ B then
    Or.inr fun hzA ↦ coe_half_notMem_circleIcc_zero_quarter (hz ▸ hzA) else Or.inl hz
  obtain ⟨z, hzAB, hznB, hznA⟩ := hconn.isPreconnected Bᶜ Aᶜ isClosed_singleton.isOpen_compl
    (isClosed_circleIcc 0 (1 / 4)).isOpen_compl hsub
    ⟨(0 : ℝ), Or.inl h0A, fun h0 ↦ coe_half_notMem_circleIcc_zero_quarter (h0 ▸ h0A)⟩
    ⟨((1 / 2 : ℝ) : UnitAddCircle), Or.inr rfl, coe_half_notMem_circleIcc_zero_quarter⟩
  exact hzAB.elim hznA hznB

/-- Sharpness witness at $N = 4$: the level-$2$ cylinder equals `[0, 1 / 8]`. -/
theorem equalArcPartition_four_zero_inter_preimage_eq :
    equalArcPartition 4 0 ∩ circleMulMap 2 ⁻¹' equalArcPartition 4 0 =
      circleIcc (0 : ℝ) (1 / 8) := by
  have h4 : equalArcPartition 4 0 = circleIcc (0 : ℝ) (1 / 4) := by
    rw [equalArcPartition_apply]; norm_num
  rw [h4, circleIcc_inter_preimage_circleMulMap (m := 2) (by omega)
    (by norm_num) (by norm_num) (by norm_num)]; norm_num

/-- Sharpness witness at $N = 4$: the level-$2$ cylinder is connected. -/
theorem isConnected_equalArcPartition_four_zero_inter_preimage :
    IsConnected (equalArcPartition 4 0 ∩ circleMulMap 2 ⁻¹' equalArcPartition 4 0) :=
  equalArcPartition_four_zero_inter_preimage_eq ▸ isConnected_circleIcc (by norm_num)
end EqualArcPartition

/-! ### Dyadic arcs on `UnitAddCircle` -/

section DyadicArc
/-- Closed dyadic arc $I_{i, n} = [i / 2^n, (i + 1) / 2^n]_{\mathbb{S}}$ on `UnitAddCircle`. -/
noncomputable def dyadicArc (i : ℤ) (n : ℕ) : Set UnitAddCircle :=
  circleIcc ((i : ℝ) / (2 : ℝ) ^ n) (((i : ℝ) + 1) / (2 : ℝ) ^ n)

lemma dyadicArc_def (i : ℤ) (n : ℕ) :
    dyadicArc i n = circleIcc ((i : ℝ) / (2 : ℝ) ^ n) (((i : ℝ) + 1) / (2 : ℝ) ^ n) := rfl

@[simp, grind =] lemma mem_dyadicArc_iff (i : ℤ) (n : ℕ) (z : UnitAddCircle) :
    z ∈ dyadicArc i n ↔
      ∃ x ∈ Icc ((i : ℝ) / (2 : ℝ) ^ n) (((i : ℝ) + 1) / (2 : ℝ) ^ n),
        (x : UnitAddCircle) = z := Iff.rfl

private lemma dyadicArc_endpoints_lt (i : ℤ) (n : ℕ) :
    (i : ℝ) / (2 : ℝ) ^ n < ((i : ℝ) + 1) / (2 : ℝ) ^ n :=
  div_lt_div_of_pos_right (by linarith) (pow_pos (by norm_num : (0 : ℝ) < 2) n)

private lemma dyadicArc_width (i : ℤ) (n : ℕ) :
    ((i : ℝ) + 1) / (2 : ℝ) ^ n - (i : ℝ) / (2 : ℝ) ^ n = 1 / (2 : ℝ) ^ n := by ring

private lemma modEq_of_add_mul_eq {j a k m : ℤ} (h : j + k * m = a) : j ≡ a [ZMOD m] := by
  change j % m = a % m; rw [← h, Int.add_mul_emod_self_right]

private lemma exists_add_mul_between_iff {a b j m : ℤ} :
    (∃ k : ℤ, a ≤ j + k * m ∧ j + k * m ≤ b) ↔
      ∃ r : ℤ, a ≤ r ∧ r ≤ b ∧ j ≡ r [ZMOD m] :=
  ⟨fun ⟨k, h1, h2⟩ ↦ ⟨j + k * m, h1, h2, modEq_of_add_mul_eq rfl⟩,
    fun ⟨r, h1, h2, hmod⟩ ↦ let ⟨k, hk⟩ := Int.modEq_iff_dvd.mp hmod; ⟨k, by linarith, by linarith⟩⟩

/-- At level $n = 0$, every dyadic arc `dyadicArc i 0` is the full circle. -/
@[simp] theorem dyadicArc_zero (i : ℤ) : dyadicArc i 0 = Set.univ := by
  rw [dyadicArc_def]; exact circleIcc_eq_univ_of_one_le (by simp)

/-- Atoms of `equalArcPartition (2 ^ k)` coincide with level-$k$ dyadic arcs. -/
theorem equalArcPartition_pow_eq_dyadicArc (k : ℕ) (i : Fin (2 ^ k)) :
    equalArcPartition (2 ^ k) i = dyadicArc (i.val : ℤ) k := by
  rw [equalArcPartition_apply, dyadicArc_def]; push_cast; rfl

/-- Shifting the index of `dyadicArc i n` by any integer multiple of $2^n$ preserves the arc. -/
theorem dyadicArc_add_mul_pow (i k : ℤ) (n : ℕ) :
    dyadicArc (i + k * (2 : ℤ) ^ n) n = dyadicArc i n := by
  rw [dyadicArc_def, dyadicArc_def,
    show ((i + k * (2 : ℤ) ^ n : ℤ) : ℝ) / (2 : ℝ) ^ n = (i : ℝ) / (2 : ℝ) ^ n + k by
      push_cast; field_simp,
    show (((i + k * (2 : ℤ) ^ n : ℤ) : ℝ) + 1) / (2 : ℝ) ^ n =
      ((i : ℝ) + 1) / (2 : ℝ) ^ n + k by push_cast; field_simp; ring, circleIcc_add_int]

/-- Periodicity of `dyadicArc`: `dyadicArc (i + 2 ^ n) n = dyadicArc i n`. -/
@[simp] theorem dyadicArc_add_pow (i : ℤ) (n : ℕ) : dyadicArc (i + (2 : ℤ) ^ n) n = dyadicArc i n :=
  by simpa using dyadicArc_add_mul_pow i 1 n

/-- Periodicity of `dyadicArc` under subtraction: `dyadicArc (i - 2 ^ n) n = dyadicArc i n`. -/
@[simp] theorem dyadicArc_sub_pow (i : ℤ) (n : ℕ) : dyadicArc (i - (2 : ℤ) ^ n) n = dyadicArc i n :=
  by simpa [sub_eq_add_neg] using dyadicArc_add_mul_pow i (-1) n

/-- Reducing the index modulo $2^n$ leaves `dyadicArc i n` unchanged. -/
theorem dyadicArc_mod (i : ℤ) (n : ℕ) : dyadicArc (i % (2 : ℤ) ^ n) n = dyadicArc i n := by
  conv_rhs => rw [← Int.emod_add_mul_ediv i ((2 : ℤ) ^ n)]
  rw [mul_comm, dyadicArc_add_mul_pow]

/-- Congruent indices modulo $2^n$ define identical dyadic arcs at level $n$. -/
theorem dyadicArc_eq_of_modEq {i j : ℤ} {n : ℕ} (h : i ≡ j [ZMOD (2 : ℤ) ^ n]) :
    dyadicArc i n = dyadicArc j n := by rw [← dyadicArc_mod i n, ← dyadicArc_mod j n, h]

/-- Every dyadic arc is closed in `UnitAddCircle`. -/
theorem isClosed_dyadicArc (i : ℤ) (n : ℕ) : IsClosed (dyadicArc i n) := isClosed_circleIcc _ _

/-- Every dyadic arc is compact in `UnitAddCircle`. -/
theorem isCompact_dyadicArc (i : ℤ) (n : ℕ) : IsCompact (dyadicArc i n) := isCompact_circleIcc _ _

/-- Every dyadic arc is nonempty. -/
theorem nonempty_dyadicArc (i : ℤ) (n : ℕ) : (dyadicArc i n).Nonempty :=
  circleIcc_nonempty (dyadicArc_endpoints_lt i n).le

/-- Every dyadic arc is connected. -/
theorem isConnected_dyadicArc (i : ℤ) (n : ℕ) : IsConnected (dyadicArc i n) :=
  isConnected_circleIcc (dyadicArc_endpoints_lt i n).le

/-- For $n \ge 1$, the interior of `dyadicArc i n` is `circleIoo (i / 2^n) ((i + 1) / 2^n)`. -/
theorem interior_dyadicArc (i : ℤ) {n : ℕ} (hn : 1 ≤ n) :
    interior (dyadicArc i n) = circleIoo ((i : ℝ) / (2 : ℝ) ^ n) (((i : ℝ) + 1) / (2 : ℝ) ^ n) := by
  refine interior_circleIcc_eq_circleIoo ?_
  rw [dyadicArc_width, div_lt_one (pow_pos (by norm_num) n)]
  exact one_lt_pow₀ (by norm_num : (1 : ℝ) < 2) (by omega)

/-- Sharpness witness for `interior_dyadicArc` at $n = 0$. -/
theorem not_interior_dyadicArc_zero : interior (dyadicArc 0 0) ≠ circleIoo (0 : ℝ) 1 := by
  rw [dyadicArc_zero, interior_univ]; exact univ_ne_circleIoo_zero_one

/-- Every dyadic arc is regular closed: `closure (interior (dyadicArc i n)) = dyadicArc i n`. -/
theorem closure_interior_dyadicArc (i : ℤ) (n : ℕ) :
    closure (interior (dyadicArc i n)) = dyadicArc i n := by
  cases n with
  | zero => rw [dyadicArc_zero, interior_univ, closure_univ]
  | succ m =>
    rw [interior_dyadicArc i (Nat.succ_pos m),
      closure_circleIoo_eq_circleIcc (dyadicArc_endpoints_lt i (m + 1))]; rfl

/-- Same-level interior intersection criterion: `interior (dyadicArc i n)` meets
`interior (dyadicArc j n)` iff $i \equiv j \pmod{2^n}$. -/
theorem nonempty_interior_dyadicArc_inter_self_iff (i j : ℤ) (n : ℕ) :
    (interior (dyadicArc i n) ∩ interior (dyadicArc j n)).Nonempty ↔
      i ≡ j [ZMOD (2 : ℤ) ^ n] := by
  cases n with
  | zero =>
    rw [dyadicArc_zero, dyadicArc_zero, interior_univ, univ_inter]
    exact ⟨fun _ ↦ by change i % 1 = j % 1; simp, fun _ ↦ ⟨0, mem_univ _⟩⟩
  | succ m =>
    rw [interior_dyadicArc i (Nat.succ_pos m), interior_dyadicArc j (Nat.succ_pos m)]
    have h := nonempty_circleIoo_div_inter_iff (N := 2 ^ (m + 1)) (Nat.two_pow_pos _)
      (a := i) (b := i + 1) (c := j) (by omega); push_cast at h; rw [h]
    exact ⟨fun ⟨k, h1, h2⟩ ↦ (modEq_of_add_mul_eq (by omega : j + k * (2 : ℤ) ^ (m + 1) = i)).symm,
      fun hmod ↦ let ⟨k, hk⟩ := Int.modEq_iff_dvd.mp hmod.symm; ⟨k, by linarith, by linarith⟩⟩

/-- Exact equality criterion: `dyadicArc i n = dyadicArc j n` iff $i \equiv j \pmod{2^n}$. -/
theorem dyadicArc_eq_iff {i j : ℤ} {n : ℕ} :
    dyadicArc i n = dyadicArc j n ↔ i ≡ j [ZMOD (2 : ℤ) ^ n] := by
  refine ⟨fun h ↦ (nonempty_interior_dyadicArc_inter_self_iff i j n).mp ?_, dyadicArc_eq_of_modEq⟩
  rw [h, inter_self]
  cases n with
  | zero => rw [dyadicArc_zero, interior_univ]; exact ⟨0, mem_univ _⟩
  | succ m =>
    rw [interior_dyadicArc j (Nat.succ_pos m)]
    exact circleIoo_nonempty (dyadicArc_endpoints_lt j (m + 1))

/-- For $n \ge 1$, `dyadicArc i n` has exact metric diameter $1 / 2^n$. -/
theorem diam_dyadicArc (i : ℤ) {n : ℕ} (hn : 1 ≤ n) :
    Metric.diam (dyadicArc i n) = 1 / (2 : ℝ) ^ n := by
  have hpow : (2 : ℝ) ≤ (2 : ℝ) ^ n :=
    (pow_one (2 : ℝ)).symm.le.trans (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hn)
  rw [dyadicArc_def, diam_circleIcc_of_le_half (dyadicArc_endpoints_lt i n).le]
  · exact dyadicArc_width i n
  · rw [dyadicArc_width, div_le_div_iff₀ (pow_pos (by norm_num) n) (by norm_num)]; linarith

/-- Sharpness witness for `diam_dyadicArc` at $n = 0$. -/
theorem diam_dyadicArc_zero (i : ℤ) : Metric.diam (dyadicArc i 0) = 1 / 2 := by
  rw [dyadicArc_zero, diam_univ_unitAddCircle]

/-- The circle doubling map sends `dyadicArc i (n + 1)` onto `dyadicArc i n`. -/
theorem image_circleMulMap_two_dyadicArc (i : ℤ) (n : ℕ) :
    circleMulMap 2 '' dyadicArc i (n + 1) = dyadicArc i n := by
  rw [dyadicArc_def, dyadicArc_def, image_circleMulMap_circleIcc (by omega : 1 ≤ 2)]
  congr 1 <;> (rw [pow_succ']; push_cast; ring)

/-- The $t$-th iterate of the doubling map sends `dyadicArc i (n + t)` onto `dyadicArc i n`. -/
theorem image_iterate_circleMulMap_two_dyadicArc (i : ℤ) (n t : ℕ) :
    (circleMulMap 2)^[t] '' dyadicArc i (n + t) = dyadicArc i n := by
  induction t generalizing n with
  | zero => simp
  | succ t ih =>
    rw [Function.iterate_succ, image_comp, ← Nat.add_assoc, image_circleMulMap_two_dyadicArc, ih]

/-- Binary subdivision of a dyadic arc into its left and right halves. -/
theorem dyadicArc_union_succ (i : ℤ) (n : ℕ) :
    dyadicArc (2 * i) (n + 1) ∪ dyadicArc (2 * i + 1) (n + 1) = dyadicArc i n := by
  rw [dyadicArc_def, dyadicArc_def, dyadicArc_def,
    show (((2 * i : ℤ) : ℝ) + 1) / (2 : ℝ) ^ (n + 1) =
      ((2 * i + 1 : ℤ) : ℝ) / (2 : ℝ) ^ (n + 1) by push_cast; ring,
    circleIcc_union_circleIcc
      (div_le_div_of_nonneg_right (by push_cast; linarith) (by positivity))
      (div_le_div_of_nonneg_right (by push_cast; linarith) (by positivity))]
  congr 1 <;> (rw [pow_succ']; push_cast; ring)

/-- Left child inclusion: `dyadicArc (2 * i) (n + 1) ⊆ dyadicArc i n`. -/
theorem dyadicArc_subset_of_succ_left (i : ℤ) (n : ℕ) :
    dyadicArc (2 * i) (n + 1) ⊆ dyadicArc i n := dyadicArc_union_succ i n ▸ subset_union_left

/-- Right child inclusion: `dyadicArc (2 * i + 1) (n + 1) ⊆ dyadicArc i n`. -/
theorem dyadicArc_subset_of_succ_right (i : ℤ) (n : ℕ) :
    dyadicArc (2 * i + 1) (n + 1) ⊆ dyadicArc i n := dyadicArc_union_succ i n ▸ subset_union_right

/-- Child inclusion modulo $2^{n+1}$: if $j \equiv 2i$ or $2i + 1$, then
$I_{j, n+1} \subseteq I_{i, n}$. -/
theorem dyadicArc_subset_of_succ {i j : ℤ} {n : ℕ}
    (h : j ≡ 2 * i [ZMOD (2 : ℤ) ^ (n + 1)] ∨ j ≡ 2 * i + 1 [ZMOD (2 : ℤ) ^ (n + 1)]) :
    dyadicArc j (n + 1) ⊆ dyadicArc i n :=
  h.elim (fun h0 ↦ dyadicArc_eq_of_modEq h0 ▸ dyadicArc_subset_of_succ_left i n)
    (fun h1 ↦ dyadicArc_eq_of_modEq h1 ▸ dyadicArc_subset_of_succ_right i n)

/-- General two-level dyadic arc intersection criterion between level $n$ and level $n + d$. -/
theorem nonempty_dyadicArc_inter_add_iff (i j : ℤ) (n d : ℕ) :
    (dyadicArc i n ∩ dyadicArc j (n + d)).Nonempty ↔
      ∃ k : ℤ, i * (2 : ℤ) ^ d - 1 ≤ j + k * (2 : ℤ) ^ (n + d) ∧
        j + k * (2 : ℤ) ^ (n + d) ≤ (i + 1) * (2 : ℤ) ^ d := by
  rw [dyadicArc_def, dyadicArc_def, nonempty_circleIcc_inter_iff
    (dyadicArc_endpoints_lt i n).le (dyadicArc_endpoints_lt j (n + d)).le]
  have hpow : (0 : ℝ) < (2 : ℝ) ^ (n + d) := pow_pos (by norm_num) _
  refine exists_congr fun k ↦ ?_
  rw [show (i : ℝ) / (2 : ℝ) ^ n = ((i * (2 : ℤ) ^ d : ℤ) : ℝ) / (2 : ℝ) ^ (n + d) by
        rw [pow_add]; push_cast; field_simp,
      show ((i : ℝ) + 1) / (2 : ℝ) ^ n = (((i + 1) * (2 : ℤ) ^ d : ℤ) : ℝ) / (2 : ℝ) ^ (n + d) by
        rw [pow_add]; push_cast; field_simp,
      show ((j : ℝ) + 1) / (2 : ℝ) ^ (n + d) + k =
        ((j + 1 + k * (2 : ℤ) ^ (n + d) : ℤ) : ℝ) / (2 : ℝ) ^ (n + d) by push_cast; field_simp,
      show (j : ℝ) / (2 : ℝ) ^ (n + d) + k =
        ((j + k * (2 : ℤ) ^ (n + d) : ℤ) : ℝ) / (2 : ℝ) ^ (n + d) by push_cast; field_simp,
      div_le_div_iff_of_pos_right hpow, div_le_div_iff_of_pos_right hpow]
  norm_cast; omega

/-- Distance-form same-level intersection: iff $\exists d \in \mathbb{Z},\ |d| \le 1 \land j \equiv
i + d \pmod{2^n}$. -/
theorem nonempty_dyadicArc_inter_self_iff_exists_abs_le_one (i j : ℤ) (n : ℕ) :
    (dyadicArc i n ∩ dyadicArc j n).Nonempty ↔
      ∃ d : ℤ, |d| ≤ 1 ∧ j ≡ i + d [ZMOD (2 : ℤ) ^ n] := by
  have h := nonempty_dyadicArc_inter_add_iff i j n 0
  simp only [add_zero, pow_zero, mul_one, exists_add_mul_between_iff] at h; rw [h]
  exact ⟨fun ⟨r, h1, h2, hm⟩ ↦ ⟨r - i, abs_le.mpr ⟨by omega, by omega⟩, by simpa using hm⟩,
    fun ⟨d, hd, hm⟩ ↦ ⟨i + d, by have := abs_le.mp hd; omega, by have := abs_le.mp hd; omega, hm⟩⟩

/-- Same-level intersection: `dyadicArc i n` meets `dyadicArc j n` iff $j \equiv i-1, i, i+1$. -/
theorem nonempty_dyadicArc_inter_self_iff (i j : ℤ) (n : ℕ) :
    (dyadicArc i n ∩ dyadicArc j n).Nonempty ↔
      j ≡ i - 1 [ZMOD (2 : ℤ) ^ n] ∨ j ≡ i [ZMOD (2 : ℤ) ^ n] ∨
        j ≡ i + 1 [ZMOD (2 : ℤ) ^ n] := by
  rw [nonempty_dyadicArc_inter_self_iff_exists_abs_le_one]
  refine ⟨fun ⟨d, hd, hm⟩ ↦ ?_, fun h ↦ ?_⟩
  · rcases (by have := abs_le.mp hd; omega : d = -1 ∨ d = 0 ∨ d = 1) with rfl | rfl | rfl
    exacts [Or.inl (by simpa [sub_eq_add_neg] using hm), Or.inr (Or.inl (by simpa using hm)),
      Or.inr (Or.inr hm)]
  · rcases h with h | h | h
    exacts [⟨-1, by norm_num, by simpa [sub_eq_add_neg] using h⟩,
      ⟨0, by norm_num, by simpa using h⟩, ⟨1, by norm_num, h⟩]

/-- Range-form consecutive-level intersection: iff $\exists d \in [-1, 2],\ j \equiv 2i + d$. -/
theorem nonempty_dyadicArc_inter_succ_iff_exists_range (i j : ℤ) (n : ℕ) :
    (dyadicArc i n ∩ dyadicArc j (n + 1)).Nonempty ↔
      ∃ d : ℤ, -1 ≤ d ∧ d ≤ 2 ∧ j ≡ 2 * i + d [ZMOD (2 : ℤ) ^ (n + 1)] := by
  have h := nonempty_dyadicArc_inter_add_iff i j n 1
  simp only [pow_one, exists_add_mul_between_iff] at h; rw [h]
  exact ⟨fun ⟨r, h1, h2, hm⟩ ↦ ⟨r - 2 * i, by omega, by omega, by simpa using hm⟩,
    fun ⟨d, h1, h2, hm⟩ ↦ ⟨2 * i + d, by omega, by omega, hm⟩⟩

/-- Consecutive-level intersection: `dyadicArc i n` meets `dyadicArc j (n + 1)` iff
$j \in \{2i - 1, 2i, 2i + 1, 2i + 2\} \pmod{2^{n+1}}$. -/
theorem nonempty_dyadicArc_inter_succ_iff (i j : ℤ) (n : ℕ) :
    (dyadicArc i n ∩ dyadicArc j (n + 1)).Nonempty ↔
      j ≡ 2 * i - 1 [ZMOD (2 : ℤ) ^ (n + 1)] ∨ j ≡ 2 * i [ZMOD (2 : ℤ) ^ (n + 1)] ∨
        j ≡ 2 * i + 1 [ZMOD (2 : ℤ) ^ (n + 1)] ∨ j ≡ 2 * i + 2 [ZMOD (2 : ℤ) ^ (n + 1)] := by
  rw [nonempty_dyadicArc_inter_succ_iff_exists_range]
  refine ⟨fun ⟨d, h1, h2, hm⟩ ↦ ?_, fun h ↦ ?_⟩
  · rcases (by omega : d = -1 ∨ d = 0 ∨ d = 1 ∨ d = 2) with rfl | rfl | rfl | rfl
    exacts [Or.inl (by simpa [sub_eq_add_neg] using hm), Or.inr (Or.inl (by simpa using hm)),
      Or.inr (Or.inr (Or.inl hm)), Or.inr (Or.inr (Or.inr hm))]
  · rcases h with h | h | h | h
    exacts [⟨-1, by omega, by omega, by simpa [sub_eq_add_neg] using h⟩,
      ⟨0, by omega, by omega, by simpa using h⟩, ⟨1, by omega, by omega, h⟩,
      ⟨2, by omega, by omega, h⟩]

/-- Preimage refinement of dyadic arcs ($k \ge 2$): if $i \cdot 2^d \le j$ and
$j + 1 \le (i + 1) \cdot 2^d$, then $I_{i, k} \cap E_2^{-1}(I_{j, k-1+d}) = I_{j, k+d}$. -/
theorem dyadicArc_inter_preimage_eq {i j : ℤ} {k d : ℕ} (hk : 2 ≤ k)
    (hlo : i * (2 : ℤ) ^ d ≤ j) (hhi : j + 1 ≤ (i + 1) * (2 : ℤ) ^ d) :
    dyadicArc i k ∩ circleMulMap 2 ⁻¹' dyadicArc j (k - 1 + d) = dyadicArc j (k + d) := by
  rw [dyadicArc_def, dyadicArc_def, dyadicArc_def]
  have h2k : (2 : ℝ) ^ k = 2 * (2 : ℝ) ^ (k - 1) := by
    rw [← pow_succ', show k - 1 + 1 = k by omega]
  have hscale : ∀ x : ℝ, ((2 : ℕ) : ℝ) * (x / (2 : ℝ) ^ k) =
      (x * (2 : ℝ) ^ d) / (2 : ℝ) ^ (k - 1 + d) := fun x ↦ by
    rw [Nat.cast_ofNat, h2k, pow_add]; field_simp
  have hlen : ((2 : ℕ) : ℝ) * (((i : ℝ) + 1) / (2 : ℝ) ^ k - (i : ℝ) / (2 : ℝ) ^ k) < 1 := by
    rw [dyadicArc_width, Nat.cast_ofNat, h2k,
      show 2 * (1 / (2 * (2 : ℝ) ^ (k - 1))) = 1 / (2 : ℝ) ^ (k - 1) by field_simp,
      div_lt_one (pow_pos (by norm_num) _)]
    exact one_lt_pow₀ (by norm_num : (1 : ℝ) < 2) (by omega)
  rw [circleIcc_inter_preimage_circleMulMap (by omega : 1 ≤ 2) hlen
    (by rw [hscale]; exact div_le_div_of_nonneg_right (by exact_mod_cast hlo) (by positivity))
    (by rw [hscale]; exact div_le_div_of_nonneg_right (by exact_mod_cast hhi) (by positivity))]
  congr 1 <;> (rw [show k + d = (k - 1 + d) + 1 by omega, pow_succ]; push_cast; ring)
end DyadicArc

/-! ### Dyadic word coding for `N = 2 ^ k` -/

section DyadicWordCoding
/-- A word `w : Fin n → Fin (2 ^ k)` is dyadic-admissible if $w_{t+1} \equiv 2 w_t$ or
$2 w_t + 1 \pmod{2^k}$ for each consecutive pair. -/
def IsDyadicAdmissibleWord (k : ℕ) {n : ℕ} (w : Fin n → Fin (2 ^ k)) : Prop :=
  ∀ t s : Fin n, s.val = t.val + 1 →
    (w s).val = (2 * (w t).val) % 2 ^ k ∨ (w s).val = (2 * (w t).val + 1) % 2 ^ k

lemma isDyadicAdmissibleWord_def (k : ℕ) {n : ℕ} (w : Fin n → Fin (2 ^ k)) :
    IsDyadicAdmissibleWord k w = (∀ t s : Fin n, s.val = t.val + 1 →
      (w s).val = (2 * (w t).val) % 2 ^ k ∨ (w s).val = (2 * (w t).val + 1) % 2 ^ k) := rfl

@[simp, grind =] lemma isDyadicAdmissibleWord_iff (k : ℕ) {n : ℕ} (w : Fin n → Fin (2 ^ k)) :
    IsDyadicAdmissibleWord k w ↔ ∀ t s : Fin n, s.val = t.val + 1 →
      (w s).val = (2 * (w t).val) % 2 ^ k ∨ (w s).val = (2 * (w t).val + 1) % 2 ^ k := Iff.rfl

/-- Bridge between `IsDyadicAdmissibleWord` and Markov atom covering under `circleMulMap 2`. -/
theorem isDyadicAdmissibleWord_iff_subset_image (k : ℕ) {n : ℕ} (w : Fin n → Fin (2 ^ k)) :
    IsDyadicAdmissibleWord k w ↔ ∀ t s : Fin n, s.val = t.val + 1 →
      equalArcPartition (2 ^ k) (w s) ⊆ circleMulMap 2 '' equalArcPartition (2 ^ k) (w t) :=
  forall₃_congr fun t s _ ↦ (equalArcPartition_subset_image_circleMulMap_two_iff (w t) (w s)).symm

/-- Bridge between `IsDyadicAdmissibleWord` and interior image overlap under `circleMulMap 2`. -/
theorem isDyadicAdmissibleWord_iff_inter_interior (k : ℕ) {n : ℕ} (w : Fin n → Fin (2 ^ k)) :
    IsDyadicAdmissibleWord k w ↔ ∀ t s : Fin n, s.val = t.val + 1 →
      (circleMulMap 2 '' interior (equalArcPartition (2 ^ k) (w t)) ∩
        interior (equalArcPartition (2 ^ k) (w s))).Nonempty := by
  rw [isDyadicAdmissibleWord_iff_subset_image]
  exact forall₃_congr fun t s _ ↦ (inter_interior_nonempty_iff_subset_image_equalArcPartition
    (by omega : 1 ≤ 2) (w t) (w s)).symm

/-- Dropping the leading letter of a dyadic-admissible word preserves admissibility. -/
theorem IsDyadicAdmissibleWord.tail {k n : ℕ} {w : Fin (n + 1) → Fin (2 ^ k)}
    (hw : IsDyadicAdmissibleWord k w) : IsDyadicAdmissibleWord k (fun j : Fin n ↦ w j.succ) :=
  fun t s hst ↦ hw t.succ s.succ (by simp [hst])

/-- Auxiliary binary decoder accumulating a word `w : ℕ → ℕ` of length $n$ over $2^k$-arc
indices into a natural number bounded by $2^{k + n - 1}$ ($n \ge 1$). -/
def dyadicWordToNatAux (k : ℕ) : ℕ → (ℕ → ℕ) → ℕ
  | 0, _ => 0
  | 1, w => w 0 % 2 ^ k
  | m + 2, w => 2 * dyadicWordToNatAux k (m + 1) w + w (m + 1) % 2

@[simp, grind =] lemma dyadicWordToNatAux_zero (k : ℕ) (w : ℕ → ℕ) :
    dyadicWordToNatAux k 0 w = 0 := rfl

@[simp, grind =] lemma dyadicWordToNatAux_one (k : ℕ) (w : ℕ → ℕ) :
    dyadicWordToNatAux k 1 w = w 0 % 2 ^ k := rfl

@[simp, grind =] lemma dyadicWordToNatAux_succ_succ (k m : ℕ) (w : ℕ → ℕ) :
    dyadicWordToNatAux k (m + 2) w = 2 * dyadicWordToNatAux k (m + 1) w + w (m + 1) % 2 := rfl

/-- Congruence for `dyadicWordToNatAux` depending only on the first $n$ coordinates. -/
theorem dyadicWordToNatAux_congr (k n : ℕ) {w₁ w₂ : ℕ → ℕ} (h : ∀ j < n, w₁ j = w₂ j) :
    dyadicWordToNatAux k n w₁ = dyadicWordToNatAux k n w₂ := by
  match n with
  | 0 => rfl
  | 1 => simp [h 0 (by omega)]
  | m + 2 =>
    simp only [dyadicWordToNatAux_succ_succ, h (m + 1) (by omega)]
    rw [dyadicWordToNatAux_congr k (m + 1) (fun j hj ↦ h j (by omega))]

/-- Unconditional upper bound `dyadicWordToNatAux k n w < 2 ^ (k + n - 1)` for all $n \ge 1$. -/
theorem dyadicWordToNatAux_lt (k : ℕ) {n : ℕ} (hn : 1 ≤ n) (w : ℕ → ℕ) :
    dyadicWordToNatAux k n w < 2 ^ (k + n - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  induction m with
  | zero => simpa using Nat.mod_lt (w 0) (Nat.two_pow_pos k)
  | succ m ih =>
    have hih : dyadicWordToNatAux k (m + 1) w < 2 ^ (k + m) := by simpa using ih
    have := Nat.mod_lt (w (m + 1)) (by decide : 0 < 2)
    rw [show m + 1 + 1 = m + 2 from rfl, dyadicWordToNatAux_succ_succ,
      show k + (m + 2) - 1 = k + m + 1 by omega, pow_succ']; omega

/-- Right-shifting `dyadicWordToNatAux k n w` by $n - m$ bits recovers the length-$m$ prefix. -/
theorem dyadicWordToNatAux_div_two_pow (k : ℕ) {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n)
    (w : ℕ → ℕ) : dyadicWordToNatAux k n w / 2 ^ (n - m) = dyadicWordToNatAux k m w := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn
  induction d with
  | zero => simp
  | succ d ih =>
    obtain ⟨p, hp⟩ : ∃ p, m + d = p + 1 := ⟨m + d - 1, by omega⟩
    rw [show m + (d + 1) - m = d + 1 by omega, show m + (d + 1) = p + 2 by omega,
      dyadicWordToNatAux_succ_succ, pow_succ', ← Nat.div_div_eq_div_mul,
      show (2 * dyadicWordToNatAux k (p + 1) w + w (p + 1) % 2) / 2 =
        dyadicWordToNatAux k (p + 1) w by
          have := Nat.mod_lt (w (p + 1)) (by decide : 0 < 2); omega, ← hp]
    simpa [Nat.add_sub_cancel_left] using ih

/-- Canonical dyadic index in `Fin (2 ^ (k + n - 1))` of a nonempty word ($1 \le n$). -/
def dyadicWordIndex (k : ℕ) {n : ℕ} (hn : 1 ≤ n) (w : Fin n → Fin (2 ^ k)) :
    Fin (2 ^ (k + n - 1)) :=
  ⟨dyadicWordToNatAux k n (fun j ↦ if hj : j < n then (w ⟨j, hj⟩).val else 0),
    dyadicWordToNatAux_lt k hn _⟩

lemma dyadicWordIndex_def (k : ℕ) {n : ℕ} (hn : 1 ≤ n) (w : Fin n → Fin (2 ^ k)) :
    dyadicWordIndex k hn w = ⟨dyadicWordToNatAux k n
      (fun j ↦ if hj : j < n then (w ⟨j, hj⟩).val else 0), dyadicWordToNatAux_lt k hn _⟩ := rfl

@[simp, grind =] lemma val_dyadicWordIndex (k : ℕ) {n : ℕ} (hn : 1 ≤ n)
    (w : Fin n → Fin (2 ^ k)) : (dyadicWordIndex k hn w).val =
      dyadicWordToNatAux k n (fun j ↦ if hj : j < n then (w ⟨j, hj⟩).val else 0) := rfl

lemma val_dyadicWordIndex_one (k : ℕ) (w : Fin 1 → Fin (2 ^ k)) :
    (dyadicWordIndex k le_rfl w).val = (w 0).val := by simp [Nat.mod_eq_of_lt (w 0).isLt]

private lemma val_dyadicWordIndex_succ_succ (k m : ℕ) (w : Fin (m + 2) → Fin (2 ^ k)) :
    (dyadicWordIndex k (Nat.le_add_left 1 (m + 1)) w).val =
      2 * (dyadicWordIndex k (Nat.le_add_left 1 m) (fun j : Fin (m + 1) ↦ w j.castSucc)).val +
        (w (Fin.last (m + 1))).val % 2 := by
  rw [val_dyadicWordIndex, dyadicWordToNatAux_succ_succ, val_dyadicWordIndex,
    dyadicWordToNatAux_congr k (m + 1) (w₂ := fun j ↦
      if hj : j < m + 1 then (w (⟨j, hj⟩ : Fin (m + 1)).castSucc).val else 0)
      fun j hj ↦ by simp [hj, show j < m + 2 by omega],
    dite_eq_left (by omega : m + 1 < m + 2)]; rfl

/-- Inverse sliding-window binary encoder sending `idx : Fin (2 ^ (k + n - 1))` to the word
whose symbol $t$ is $\lfloor \mathrm{idx} / 2^{n - 1 - t} \rfloor \bmod 2^k$. -/
def dyadicWordOfIndex (k n : ℕ) (idx : Fin (2 ^ (k + n - 1))) : Fin n → Fin (2 ^ k) :=
  fun t ↦ ⟨(idx.val / 2 ^ (n - 1 - t.val)) % 2 ^ k, Nat.mod_lt _ (Nat.two_pow_pos k)⟩

lemma dyadicWordOfIndex_def (k n : ℕ) (idx : Fin (2 ^ (k + n - 1))) :
    dyadicWordOfIndex k n idx =
      fun t ↦ ⟨(idx.val / 2 ^ (n - 1 - t.val)) % 2 ^ k, Nat.mod_lt _ (Nat.two_pow_pos k)⟩ := rfl

@[simp, grind =] lemma val_dyadicWordOfIndex (k n : ℕ) (idx : Fin (2 ^ (k + n - 1))) (t : Fin n) :
    (dyadicWordOfIndex k n idx t).val = (idx.val / 2 ^ (n - 1 - t.val)) % 2 ^ k := rfl

/-- Every word produced by `dyadicWordOfIndex` is dyadic-admissible. -/
theorem isDyadicAdmissibleWord_dyadicWordOfIndex {k n : ℕ} (idx : Fin (2 ^ (k + n - 1))) :
    IsDyadicAdmissibleWord k (dyadicWordOfIndex k n idx) := by
  intro t s hst; simp only [val_dyadicWordOfIndex]
  let d := n - 1 - s.val; let q := idx.val / 2 ^ d
  rw [show idx.val / 2 ^ (n - 1 - t.val) = q / 2 by
    rw [show n - 1 - t.val = d + 1 by omega, pow_succ, ← Nat.div_div_eq_div_mul]]
  have hmod : q % 2 ^ k = (2 * (q / 2 % 2 ^ k) + q % 2) % 2 ^ k := by
    conv_lhs => rw [← Nat.div_add_mod q 2]
    rw [Nat.add_mod, Nat.mul_mod]; (conv_rhs => rw [Nat.add_mod, Nat.mul_mod]); simp
  rcases Nat.mod_two_eq_zero_or_one q with h0 | h1
  exacts [Or.inl (by simpa [h0] using hmod), Or.inr (by simpa [h1] using hmod)]

private lemma mod_two_pow_mod_two {k a : ℕ} (hk : 1 ≤ k) : (a % 2 ^ k) % 2 = a % 2 :=
  Nat.mod_mod_of_dvd a (dvd_pow_self 2 (by omega))

/-- Left inverse ($k \ge 1, n \ge 1$): decoding `dyadicWordOfIndex k n idx` recovers `idx`. -/
theorem leftInverse_dyadicWordOfIndex {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n)
    (idx : Fin (2 ^ (k + n - 1))) : dyadicWordIndex k hn (dyadicWordOfIndex k n idx) = idx := by
  apply Fin.ext; rw [val_dyadicWordIndex]
  suffices h : ∀ m, 1 ≤ m → m ≤ n → dyadicWordToNatAux k m
      (fun j ↦ if hj : j < n then (dyadicWordOfIndex k n idx ⟨j, hj⟩).val else 0) =
      idx.val / 2 ^ (n - m) by simpa using h n hn le_rfl
  intro m hm hmn; obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le' hm
  induction p with
  | zero =>
    simp only [zero_add, dyadicWordToNatAux_one, show 0 < n by omega, ↓reduceDIte,
      val_dyadicWordOfIndex, Nat.sub_zero, Nat.mod_mod]
    exact Nat.mod_eq_of_lt ((Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr
      (by rw [← pow_add, show k + (n - 1) = k + n - 1 by omega]; exact idx.isLt))
  | succ p ih =>
    rw [show p + 1 + 1 = p + 2 from rfl, dyadicWordToNatAux_succ_succ, ih (by omega) (by omega)]
    simp only [show p + 1 < n by omega, ↓reduceDIte, val_dyadicWordOfIndex, mod_two_pow_mod_two hk]
    rw [show n - (p + 1) = (n - (p + 2)) + 1 by omega,
      show n - 1 - (p + 1) = n - (p + 2) by omega,
      pow_succ, ← Nat.div_div_eq_div_mul, Nat.div_add_mod]

private lemma mod_two_pow_eq_of_admissible {k n : ℕ} (hk : 1 ≤ k) {w : Fin n → Fin (2 ^ k)}
    (hw : IsDyadicAdmissibleWord k w) : ∀ t : Fin n, dyadicWordToNatAux k (t.val + 1)
      (fun j ↦ if hj : j < n then (w ⟨j, hj⟩).val else 0) % 2 ^ k = (w t).val := by
  intro ⟨t, ht⟩
  induction t with
  | zero => simp [ht, Nat.mod_eq_of_lt (w ⟨0, ht⟩).isLt]
  | succ t ih =>
    have ht' : t < n := by omega
    rw [show t + 1 + 1 = t + 2 from rfl, dyadicWordToNatAux_succ_succ, dite_eq_left ht,
      Nat.add_mod, Nat.mul_mod, ih ht', show (2 % 2 ^ k * (w ⟨t, ht'⟩).val % 2 ^ k +
        (w ⟨t + 1, ht⟩).val % 2 % 2 ^ k) % 2 ^ k =
        (2 * (w ⟨t, ht'⟩).val + (w ⟨t + 1, ht⟩).val % 2) % 2 ^ k by
      (conv_rhs => rw [Nat.add_mod, Nat.mul_mod]); simp [Nat.mod_eq_of_lt (w ⟨t, ht'⟩).isLt]]
    rcases hw ⟨t, ht'⟩ ⟨t + 1, ht⟩ rfl with h0 | h1
    · rw [show (w ⟨t + 1, ht⟩).val % 2 = 0 by rw [h0, mod_two_pow_mod_two hk]; omega, add_zero, h0]
    · rw [show (w ⟨t + 1, ht⟩).val % 2 = 1 by rw [h1, mod_two_pow_mod_two hk]; omega, h1]

/-- Right inverse ($k \ge 1, n \ge 1$): re-encoding the index of an admissible word recovers it. -/
theorem rightInverse_dyadicWordOfIndex {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n)
    {w : Fin n → Fin (2 ^ k)} (hw : IsDyadicAdmissibleWord k w) :
    dyadicWordOfIndex k n (dyadicWordIndex k hn w) = w := by
  funext t; apply Fin.ext
  rw [val_dyadicWordOfIndex, val_dyadicWordIndex, show n - 1 - t.val = n - (t.val + 1) by omega,
    dyadicWordToNatAux_div_two_pow k (Nat.succ_pos _) (Nat.succ_le_of_lt t.isLt)]
  exact mod_two_pow_eq_of_admissible hk hw t

/-- Explicit bijection between dyadic-admissible words of length $n \ge 1$ over `Fin (2 ^ k)`
($k \ge 1$) and dyadic indices in `Fin (2 ^ (k + n - 1))`. -/
def dyadicWordEquiv {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) :
    { w : Fin n → Fin (2 ^ k) // IsDyadicAdmissibleWord k w } ≃ Fin (2 ^ (k + n - 1)) where
  toFun w := dyadicWordIndex k hn w.val
  invFun idx := ⟨dyadicWordOfIndex k n idx, isDyadicAdmissibleWord_dyadicWordOfIndex idx⟩
  left_inv w := Subtype.ext (rightInverse_dyadicWordOfIndex hk hn w.property)
  right_inv idx := leftInverse_dyadicWordOfIndex hk hn idx

lemma dyadicWordEquiv_def {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) :
    dyadicWordEquiv hk hn = ⟨fun w ↦ dyadicWordIndex k hn w.val,
      fun idx ↦ ⟨dyadicWordOfIndex k n idx, isDyadicAdmissibleWord_dyadicWordOfIndex idx⟩,
      fun w ↦ Subtype.ext (rightInverse_dyadicWordOfIndex hk hn w.property),
      leftInverse_dyadicWordOfIndex hk hn⟩ := rfl

@[simp, grind =] lemma dyadicWordEquiv_apply {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n)
    (w : { w : Fin n → Fin (2 ^ k) // IsDyadicAdmissibleWord k w }) :
    dyadicWordEquiv hk hn w = dyadicWordIndex k hn w.val := rfl

@[simp, grind =] lemma dyadicWordEquiv_symm_apply {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n)
    (idx : Fin (2 ^ (k + n - 1))) :
    ((dyadicWordEquiv hk hn).symm idx).val = dyadicWordOfIndex k n idx := rfl

/-- Shift-modulo law ($k \ge 1$): dropping the leading letter reduces the index mod $2^{k + m}$. -/
theorem dyadicWordIndex_tail_eq_mod {k m : ℕ} (hk : 1 ≤ k) {w : Fin (m + 2) → Fin (2 ^ k)}
    (hw : IsDyadicAdmissibleWord k w) :
    (dyadicWordIndex k (Nat.le_add_left 1 m) (fun j : Fin (m + 1) ↦ w j.succ)).val =
      (dyadicWordIndex k (Nat.le_add_left 1 (m + 1)) w).val % 2 ^ (k + m) := by
  induction m with
  | zero =>
    rw [val_dyadicWordIndex_one, show (dyadicWordIndex k (Nat.le_add_left 1 1) w).val =
        2 * (w 0).val + (w 1).val % 2 by simp [val_dyadicWordIndex, Nat.mod_eq_of_lt (w 0).isLt],
      add_zero]
    change (w 1).val = _
    rcases hw 0 1 rfl with h0 | h1
    · rw [show (w 1).val % 2 = 0 by rw [h0, mod_two_pow_mod_two hk]; omega, add_zero, h0]
    · rw [show (w 1).val % 2 = 1 by rw [h1, mod_two_pow_mod_two hk]; omega, h1]
  | succ m ih =>
    let w' : Fin (m + 2) → Fin (2 ^ k) := fun j ↦ w j.castSucc
    have hih := ih (fun t s hst ↦ hw t.castSucc s.castSucc (by simpa using hst))
    have hlt_tail := (dyadicWordIndex k (Nat.le_add_left 1 (m + 1))
      (fun j : Fin (m + 2) ↦ w j.succ)).isLt
    set A := (dyadicWordIndex k (Nat.le_add_left 1 (m + 1)) w').val
    set B := (dyadicWordIndex k (Nat.le_add_left 1 m) (fun j : Fin (m + 1) ↦ w' j.succ)).val
    set r := (w (Fin.last (m + 2))).val % 2
    have hA : A = 2 ^ (k + m) * (A / 2 ^ (k + m)) + B := by
      rw [hih]; exact (Nat.div_add_mod A (2 ^ (k + m))).symm
    have htail' : (dyadicWordIndex k (Nat.le_add_left 1 (m + 1))
        (fun j : Fin (m + 2) ↦ w j.succ)).val = 2 * B + r := by
      simpa [B, w', r] using val_dyadicWordIndex_succ_succ k m (fun j : Fin (m + 2) ↦ w j.succ)
    have hfull' : (dyadicWordIndex k (Nat.le_add_left 1 (m + 2)) w).val = 2 * A + r :=
      val_dyadicWordIndex_succ_succ k (m + 1) w
    rw [hfull', htail', hA,
      show 2 * (2 ^ (k + m) * (A / 2 ^ (k + m)) + B) + r =
        2 ^ (k + (m + 1)) * (A / 2 ^ (k + m)) + (2 * B + r) by
        rw [show k + (m + 1) = k + m + 1 by omega, pow_succ']; ring,
      Nat.mul_add_mod, Nat.mod_eq_of_lt (htail' ▸ hlt_tail)]

/-- Main cylinder identification theorem ($k \ge 2, n \ge 1$): for any dyadic-admissible word `w`,
$\bigcap_{t < n} E_2^{-t}(A_{w_t}) = I_{\mathrm{idx}(w),\, k + n - 1}$. -/
theorem iInter_preimage_equalArcPartition_pow_eq_dyadicArc {k n : ℕ} (hk : 2 ≤ k) (hn : 1 ≤ n)
    {w : Fin n → Fin (2 ^ k)} (hw : IsDyadicAdmissibleWord k w) :
    (⋂ t : Fin n, (circleMulMap 2)^[t.val] ⁻¹' equalArcPartition (2 ^ k) (w t)) =
      dyadicArc ((dyadicWordIndex k hn w).val : ℤ) (k + n - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  induction m with
  | zero =>
    rw [show (⋂ t : Fin 1, (circleMulMap 2)^[t.val] ⁻¹' equalArcPartition (2 ^ k) (w t)) =
      equalArcPartition (2 ^ k) (w 0) by ext z; simp [Fin.forall_fin_one],
      equalArcPartition_pow_eq_dyadicArc, val_dyadicWordIndex_one]; simp
  | succ m ih =>
    let tail : Fin (m + 1) → Fin (2 ^ k) := fun j ↦ w j.succ
    have hsplit : (⋂ t : Fin (m + 2), (circleMulMap 2)^[t.val] ⁻¹'
        equalArcPartition (2 ^ k) (w t)) = equalArcPartition (2 ^ k) (w 0) ∩ circleMulMap 2 ⁻¹'
        (⋂ t : Fin (m + 1), (circleMulMap 2)^[t.val] ⁻¹' equalArcPartition (2 ^ k) (tail t)) := by
      ext z; simp only [mem_iInter, mem_inter_iff, mem_preimage, Fin.forall_fin_succ,
        Fin.val_zero, Function.iterate_zero_apply, Fin.val_succ, Function.iterate_succ_apply, tail]
    rw [hsplit, ih (Nat.le_add_left 1 m) hw.tail, equalArcPartition_pow_eq_dyadicArc]
    set I := (dyadicWordIndex k (Nat.le_add_left 1 (m + 1)) w).val
    set J := (dyadicWordIndex k (Nat.le_add_left 1 m) tail).val
    have hmod_int : (J : ℤ) ≡ (I : ℤ) [ZMOD (2 : ℤ) ^ (k + m)] := by
      change (J : ℤ) % (2 : ℤ) ^ (k + m) = (I : ℤ) % (2 : ℤ) ^ (k + m)
      have hJ : (J : ℤ) = ((I % 2 ^ (k + m) : ℕ) : ℤ) := by
        exact_mod_cast dyadicWordIndex_tail_eq_mod (hk := by omega) hw
      rw [hJ, Int.natCast_emod, Int.natCast_pow, Nat.cast_ofNat]; exact Int.emod_emod _ _
    rw [show dyadicArc (J : ℤ) (k + (m + 1) - 1) = dyadicArc (I : ℤ) (k - 1 + (m + 1)) by
      rw [show k + (m + 1) - 1 = k + m by omega, show k - 1 + (m + 1) = k + m by omega]
      exact dyadicArc_eq_of_modEq hmod_int]
    have hdiv : I / 2 ^ (m + 1) = (w 0).val := (dyadicWordToNatAux_div_two_pow k (m := 1)
      (n := m + 2) le_rfl (by omega) _).trans (by
        rw [dyadicWordToNatAux_one, dite_eq_left (by omega : 0 < m + 2)]
        exact Nat.mod_eq_of_lt (w 0).isLt)
    have hdm : (w 0).val * 2 ^ (m + 1) + I % 2 ^ (m + 1) = I := by
      rw [mul_comm, ← hdiv, Nat.div_add_mod]
    have hrem := Nat.mod_lt I (Nat.two_pow_pos (m + 1))
    rw [show k + (m + 1 + 1) - 1 = k + (m + 1) by omega]
    exact dyadicArc_inter_preimage_eq hk
      (by exact_mod_cast (by omega : (w 0).val * 2 ^ (m + 1) ≤ I))
      (by exact_mod_cast (by nlinarith : I + 1 ≤ ((w 0).val + 1) * 2 ^ (m + 1)))

/-- Every admissible finite cylinder of `equalArcPartition (2 ^ k)` ($k \ge 2, n \ge 1$) under
`circleMulMap 2` is connected. -/
theorem isConnected_iInter_preimage_equalArcPartition_pow {k n : ℕ} (hk : 2 ≤ k) (hn : 1 ≤ n)
    {w : Fin n → Fin (2 ^ k)} (hw : IsDyadicAdmissibleWord k w) :
    IsConnected (⋂ t : Fin n, (circleMulMap 2)^[t.val] ⁻¹' equalArcPartition (2 ^ k) (w t)) :=
  iInter_preimage_equalArcPartition_pow_eq_dyadicArc hk hn hw ▸ isConnected_dyadicArc _ _

/-! ### Non-vacuity and sharpness witnesses -/

private lemma iInter_two_zero_zero_eq :
    (⋂ t : Fin 2, (circleMulMap 2)^[t.val] ⁻¹'
      equalArcPartition (2 ^ 1) ((![(0 : Fin (2 ^ 1)), 0]) t)) =
      equalArcPartition 2 0 ∩ circleMulMap 2 ⁻¹' equalArcPartition 2 0 := by
  ext z; simp [Fin.forall_fin_two]

/-- Positive witness for `IsDyadicAdmissibleWord`: `[0, 1]` over `Fin (2 ^ 3)`. -/
theorem isDyadicAdmissibleWord_eight_zero_one :
    IsDyadicAdmissibleWord 3 (![(0 : Fin (2 ^ 3)), 1]) := fun t s hst ↦ by
  fin_cases t <;> fin_cases s <;> simp_all

/-- Negative witness for `IsDyadicAdmissibleWord`: `[0, 2]` over `Fin (2 ^ 3)`. -/
theorem not_isDyadicAdmissibleWord_eight_zero_two :
    ¬ IsDyadicAdmissibleWord 3 (![(0 : Fin (2 ^ 3)), 2]) := fun h ↦ by
  have h01 := h 0 1 rfl; norm_num at h01

/-- Sharpness of $1 \le k$ in `leftInverse_dyadicWordOfIndex`: fails at $k = 0, n = 2$. -/
theorem not_leftInverse_dyadicWordOfIndex_zero :
    dyadicWordIndex 0 (n := 2) (by omega)
      (dyadicWordOfIndex 0 2 (1 : Fin (2 ^ (0 + 2 - 1)))) ≠ (1 : Fin (2 ^ (0 + 2 - 1))) := by
  decide

/-- Positive admissibility witness at $k = 1$ ($N = 2$): `[0, 0]` over `Fin (2 ^ 1)`. -/
theorem isDyadicAdmissibleWord_two_zero_zero :
    IsDyadicAdmissibleWord 1 (![(0 : Fin (2 ^ 1)), 0]) := fun t s hst ↦ by
  fin_cases t <;> fin_cases s <;> simp_all

/-- Sharpness of $2 \le k$ in `iInter_preimage_equalArcPartition_pow_eq_dyadicArc` at $k = 1$. -/
theorem iInter_preimage_equalArcPartition_two_zero_zero_ne_dyadicArc :
    (⋂ t : Fin 2, (circleMulMap 2)^[t.val] ⁻¹'
      equalArcPartition (2 ^ 1) ((![(0 : Fin (2 ^ 1)), 0]) t)) ≠
    dyadicArc ((dyadicWordIndex 1 (by omega : 1 ≤ 2) (![(0 : Fin (2 ^ 1)), 0])).val : ℤ)
      (1 + 2 - 1) := by
  rw [iInter_two_zero_zero_eq, equalArcPartition_two_zero_inter_preimage_eq,
    show dyadicArc ((dyadicWordIndex 1 (by omega : 1 ≤ 2)
      (![(0 : Fin (2 ^ 1)), 0])).val : ℤ) (1 + 2 - 1) = circleIcc (0 : ℝ) (1 / 4) by
        rw [dyadicArc_def, show (dyadicWordIndex 1 (by omega : 1 ≤ 2)
          (![(0 : Fin (2 ^ 1)), 0])).val = 0 by decide]; norm_num]
  exact fun h ↦ coe_half_notMem_circleIcc_zero_quarter (h ▸ Or.inr rfl)

/-- Sharpness of $2 \le k$ for connectedness: at $k = 1$ ($N = 2$), `[0, 0]` is disconnected. -/
theorem not_isConnected_iInter_preimage_equalArcPartition_two_zero_zero :
    ¬ IsConnected (⋂ t : Fin 2, (circleMulMap 2)^[t.val] ⁻¹'
      equalArcPartition (2 ^ 1) ((![(0 : Fin (2 ^ 1)), 0]) t)) :=
  iInter_two_zero_zero_eq ▸ not_isConnected_equalArcPartition_two_zero_inter_preimage

/-- Positive witness at the sharp threshold $k = 2$ ($N = 4$): `[0, 0]` gives `dyadicArc 0 3`. -/
theorem iInter_preimage_equalArcPartition_four_zero_zero_eq :
    (⋂ t : Fin 2, (circleMulMap 2)^[t.val] ⁻¹'
      equalArcPartition (2 ^ 2) ((![(0 : Fin (2 ^ 2)), 0]) t)) = dyadicArc 0 3 := by
  have hadm : IsDyadicAdmissibleWord 2 (![(0 : Fin (2 ^ 2)), 0]) := fun t s hst ↦ by
    fin_cases t <;> fin_cases s <;> simp_all
  have hidx : (dyadicWordIndex 2 (by omega : 1 ≤ 2) (![(0 : Fin (2 ^ 2)), 0])).val = 0 := by decide
  simpa [hidx] using iInter_preimage_equalArcPartition_pow_eq_dyadicArc (k := 2) (by omega)
    (by omega : 1 ≤ 2) hadm
end DyadicWordCoding

end Dynamics
