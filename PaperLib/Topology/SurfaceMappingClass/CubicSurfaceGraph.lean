module

public import PaperLib.Topology.SurfaceMappingClass.CubicTruncation
public import TauCeti.Topology.JordanCurve.Path

/-!
# Cubic Embedded Surface Graphs via Vertex Truncation

This module constructs a simple embedded surface graph `G : EmbeddedSurfaceGraph S` on any compact
connected locally-Euclidean Hausdorff 2-manifold `S` satisfying:
- **Cubic degree bound**: every vertex `v ∈ G.verts` has degree `2 ≤ (G.incEdges v).card ≤ 3`,
- **Cycle cover**: every point of `G.carrier` lies on a Jordan curve in `G.carrier`,
- **Face-in-disks**: every complementary face closure lies inside a single chart ball
  `φ i '' ball 0 3`,
- **Chart escape**: every chart `φ i '' closedBall 0 3` is avoided by a Jordan curve in
  `G.carrier`.

## Structure

1. **Cyclic arc subdivision of Jordan curves** (`exists_two_arcs_of_isJordanCurve`): partitions any
   Jordan curve at `m ≥ 2` marked points into `m` cyclically ordered arcs, specializing at `m = 2`
   to two internally disjoint arcs between any two distinct points on the curve.
2. **Single-vertex truncation** (`exists_truncate_vertex`): replaces one vertex `v` of degree
   `d ≥ 4` by a `d`-cycle of degree-3 vertices along the vertex-crossing curve from
   `exists_vertex_crossing_curve`, strictly decreasing the number of vertices of degree `≥ 4`
   while preserving `CycleCover`, `FaceInDisks`, and `ChartEscape`.
3. **Cubic surface graph** (`exists_cubic_surfaceGraph`): iterates `exists_truncate_vertex` from
   `exists_enhanced_surfaceGraph`.
-/

@[expose] public section

noncomputable section

open Set Topology Metric Real TauCeti unitInterval

namespace TopologicalSpace

/-! ### 1. Cyclic Subdivision and Two-Arc Splitting of a Jordan Curve -/

section JordanCurveArcs

private lemma circle_exp_inj_of_abs_sub_lt {x y : ℝ} (hlt : |x - y| < 2 * π)
    (h : Circle.exp x = Circle.exp y) : x = y := by
  have hval : Complex.exp ((x : ℂ) * Complex.I) = Complex.exp ((y : ℂ) * Complex.I) := by
    simpa [Circle.coe_exp] using congrArg Subtype.val h
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp hval
  have him : x = y + (k : ℝ) * (2 * π) := by
    simpa [mul_comm] using congrArg Complex.im hk
  have habs : |(k : ℝ)| * (2 * π) < 2 * π := by
    rw [← abs_of_pos Real.two_pi_pos, ← abs_mul]
    simpa [him] using hlt
  have hk_lt : |(k : ℝ)| < 1 := by nlinarith [Real.two_pi_pos]
  have hk_zero : k = 0 := by
    rw [← Int.cast_abs] at hk_lt
    have hk_int : |k| < 1 := by exact_mod_cast hk_lt
    exact Int.abs_lt_one_iff.mp hk_int
  simp [him, hk_zero]

private lemma exists_cyclic_arcs_of_isJordanCurve
    {S : Type*} [TopologicalSpace S]
    {C : Set S} (hC : IsJordanCurve C)
    (V : Finset S) (hV_sub : (V : Set S) ⊆ C) (hV_card : 2 ≤ V.card) :
    ∃ (vert : Fin V.card ≃ V) (arcs : Fin V.card → C(I, S)),
      (∀ j, Function.Injective (arcs j)) ∧
      (∀ j, arcs j 0 = (vert j).val) ∧
      (∀ j, arcs j 1 = (vert ⟨(j.val + 1) % V.card, Nat.mod_lt _ (by omega)⟩).val) ∧
      (∀ j, ∀ t ∈ Ioo (0 : I) 1, arcs j t ∉ V) ∧
      (∀ j₁ j₂, j₁ ≠ j₂ →
        ∀ t₁ ∈ Ioo (0 : I) 1, ∀ t₂ : I, arcs j₁ t₁ ≠ arcs j₂ t₂) ∧
      (⋃ j, range (arcs j) = C) := by
  classical
  obtain ⟨hCirc⟩ := isJordanCurve_iff.mp hC
  let circToS : Circle → S := fun c ↦ (hCirc.symm c : S)
  have hcirc_cont : Continuous circToS := continuous_subtypeVal.comp hCirc.symm.continuous
  have hcirc_inj : Function.Injective circToS := fun _ _ h ↦ hCirc.symm.injective (Subtype.ext h)
  have hcirc_rng : range circToS = C := by
    ext x; constructor
    · rintro ⟨c, rfl⟩; exact (hCirc.symm c).property
    · intro hx
      exact ⟨hCirc ⟨x, hx⟩, congrArg Subtype.val (hCirc.symm_apply_apply ⟨x, hx⟩)⟩
  let ang : Circle → ℝ := fun c ↦
    if 0 ≤ Complex.arg (c : ℂ) then Complex.arg (c : ℂ) else Complex.arg (c : ℂ) + 2 * π
  have hang_mem : ∀ c : Circle, ang c ∈ Ico (0 : ℝ) (2 * π) := fun c ↦ by
    dsimp only [ang]
    have hlo := Complex.neg_pi_lt_arg (c : ℂ)
    have hhi := Complex.arg_le_pi (c : ℂ)
    split_ifs with h
    · exact ⟨h, by linarith [Real.pi_pos]⟩
    · exact ⟨by linarith, by linarith⟩
  have hang_exp : ∀ c : Circle, Circle.exp (ang c) = c := fun c ↦ by
    dsimp only [ang]
    split_ifs with h
    · exact Circle.exp_arg c
    · rw [Circle.exp_add, Circle.exp_arg, Circle.exp_two_pi, mul_one]
  have hang_inj : Function.Injective ang := fun c₁ c₂ h ↦ by
    rw [← hang_exp c₁, ← hang_exp c₂, h]
  let cOfV : V → Circle := fun v ↦ hCirc ⟨v.val, hV_sub v.property⟩
  have hcOfV : ∀ v : V, circToS (cOfV v) = v.val := fun v ↦
    congrArg Subtype.val (hCirc.symm_apply_apply ⟨v.val, hV_sub v.property⟩)
  have hcOfV_inj : Function.Injective cOfV := fun v₁ v₂ h ↦
    Subtype.ext (by rw [← hcOfV v₁, ← hcOfV v₂, h])
  let Θ : Finset ℝ := V.attach.image fun v ↦ ang (cOfV v)
  have hΘ_card : Θ.card = V.card := by
    change (Finset.image (ang ∘ cOfV) V.attach).card = V.card
    rw [Finset.card_image_of_injective _ (hang_inj.comp hcOfV_inj), Finset.card_attach]
  let m : ℕ := V.card
  let eΘ : Fin m ≃o Θ := Θ.orderIsoOfFin hΘ_card
  let θ : ℕ → ℝ := fun j ↦
    if h : j < m then (eΘ ⟨j, h⟩ : ℝ) else (eΘ ⟨0, by omega⟩ : ℝ) + 2 * π
  have hθ_mem : ∀ j : Fin m, θ j.val ∈ Ico (0 : ℝ) (2 * π) := fun j ↦ by
    have hmem : (eΘ j : ℝ) ∈ Θ := (eΘ j).property
    obtain ⟨v, -, hv⟩ := Finset.mem_image.mp hmem
    have : θ j.val = (eΘ j : ℝ) := by simp [θ, j.isLt]
    rw [this, ← hv]; exact hang_mem _
  have hθ_strict : ∀ i j : ℕ, i < j → j ≤ m → θ i < θ j := fun i j hij hjm ↦ by
    by_cases hj : j < m
    · have hi : i < m := by omega
      simp only [θ, hi, hj, ↓reduceDIte]
      exact eΘ.strictMono (show (⟨i, hi⟩ : Fin m) < ⟨j, hj⟩ from hij)
    · have hi : i < m := by omega
      simp only [θ, hi, hj, ↓reduceDIte]
      have h0 := hθ_mem ⟨0, by omega⟩
      have hi' := hθ_mem ⟨i, hi⟩
      simp only [θ, hi, show 0 < m by omega, ↓reduceDIte] at h0 hi'
      linarith [h0.1, hi'.2]
  have hθ_step_lt : ∀ j : Fin m, θ (j.val + 1) - θ j.val < 2 * π := fun j ↦ by
    by_cases h1 : j.val + 1 < m
    · have h0 := hθ_mem j; have h2 := hθ_mem ⟨j.val + 1, h1⟩
      linarith [h0.1, h2.2]
    · have hjeq : j.val + 1 = m := by omega
      have hjpos : 0 < j.val := by omega
      have hlt0 : θ 0 < θ j.val := hθ_strict 0 j.val hjpos (by omega)
      have hm_eq : θ (j.val + 1) = θ 0 + 2 * π := by
        simp [θ, hjeq, show 0 < m by omega]
      linarith
  have hθ_V_ex : ∀ j : Fin m, ∃ v : V, ang (cOfV v) = θ j.val := fun j ↦ by
    have hmem : (eΘ j : ℝ) ∈ Θ := (eΘ j).property
    obtain ⟨v, -, hv⟩ := Finset.mem_image.mp hmem
    exact ⟨v, by simp [θ, j.isLt, hv]⟩
  let vertFun : Fin m → V := fun j ↦ (hθ_V_ex j).choose
  have hvert_ang : ∀ j : Fin m, ang (cOfV (vertFun j)) = θ j.val :=
    fun j ↦ (hθ_V_ex j).choose_spec
  have hvert_val : ∀ j : Fin m, circToS (Circle.exp (θ j.val)) = (vertFun j).val := fun j ↦ by
    rw [← hvert_ang j, hang_exp, hcOfV]
  have hvert_inj : Function.Injective vertFun := fun j₁ j₂ h ↦ by
    have hθeq : θ j₁.val = θ j₂.val :=
      (hvert_ang j₁).symm.trans ((congrArg (ang ∘ cOfV) h).trans (hvert_ang j₂))
    simp only [θ, j₁.isLt, j₂.isLt, ↓reduceDIte] at hθeq
    exact eΘ.injective (Subtype.ext hθeq)
  have hvert_bij : Function.Bijective vertFun :=
    (Fintype.bijective_iff_injective_and_card vertFun).mpr
      ⟨hvert_inj, by simp [m]⟩
  let vert : Fin m ≃ V := Equiv.ofBijective vertFun hvert_bij
  let lin : Fin m → I → ℝ := fun j t ↦
    (1 - (t : ℝ)) * θ j.val + (t : ℝ) * θ (j.val + 1)
  let arcs : Fin m → C(I, S) := fun j ↦
    ⟨fun t ↦ circToS (Circle.exp (lin j t)),
      hcirc_cont.comp (Circle.exp.continuous.comp
        (((continuous_const.sub continuous_subtypeVal).mul continuous_const).add
          (continuous_subtypeVal.mul continuous_const)))⟩
  have hlin_mono : ∀ j : Fin m, ∀ t₁ t₂ : I, t₁ < t₂ → lin j t₁ < lin j t₂ := by
    intro j t₁ t₂ h
    have hstep : 0 < θ (j.val + 1) - θ j.val := sub_pos.mpr (hθ_strict _ _ (by omega) j.isLt)
    have ht : (t₁ : ℝ) < (t₂ : ℝ) := h
    dsimp only [lin]; nlinarith
  have hlin_Ioo : ∀ j : Fin m, ∀ t ∈ Ioo (0 : I) 1,
      θ j.val < lin j t ∧ lin j t < θ (j.val + 1) := fun j t ht ↦ by
    have hstep : 0 < θ (j.val + 1) - θ j.val := sub_pos.mpr (hθ_strict _ _ (by omega) j.isLt)
    have h0 : (0 : ℝ) < (t : ℝ) := ht.1; have h1 : (t : ℝ) < 1 := ht.2
    dsimp only [lin]; constructor <;> nlinarith
  have hlin_Icc : ∀ j : Fin m, ∀ t : I,
      θ j.val ≤ lin j t ∧ lin j t ≤ θ (j.val + 1) := fun j t ↦ by
    have hstep : 0 ≤ θ (j.val + 1) - θ j.val :=
      (sub_pos.mpr (hθ_strict _ _ (by omega) j.isLt)).le
    have h0 : (0 : ℝ) ≤ (t : ℝ) := t.property.1; have h1 : (t : ℝ) ≤ 1 := t.property.2
    dsimp only [lin]; constructor <;> nlinarith
  have hlin_range : ∀ j : Fin m, ∀ t : I,
      θ 0 ≤ lin j t ∧ lin j t ≤ θ 0 + 2 * π := fun j t ↦ by
    have ⟨hlo, hhi⟩ := hlin_Icc j t
    have h0j : θ 0 ≤ θ j.val := by
      rcases Nat.eq_zero_or_pos j.val with hj0 | hjpos
      · rw [hj0]
      · exact (hθ_strict 0 j.val hjpos (by omega)).le
    have hjm : θ (j.val + 1) ≤ θ 0 + 2 * π := by
      have hm_eq : θ m = θ 0 + 2 * π := by simp [θ, show 0 < m by omega]
      rw [← hm_eq]
      rcases eq_or_lt_of_le (show j.val + 1 ≤ m from j.isLt) with hEq | hLt
      · rw [hEq]
      · exact (hθ_strict _ m hLt le_rfl).le
    exact ⟨h0j.trans hlo, hhi.trans hjm⟩
  have hlin_strict_range : ∀ j : Fin m, ∀ t ∈ Ioo (0 : I) 1,
      θ 0 < lin j t ∧ lin j t < θ 0 + 2 * π := fun j t ht ↦ by
    have ⟨hlo, hhi⟩ := hlin_Ioo j t ht
    have h0j : θ 0 ≤ θ j.val := by
      rcases Nat.eq_zero_or_pos j.val with hj0 | hjpos
      · rw [hj0]
      · exact (hθ_strict 0 j.val hjpos (by omega)).le
    have hjm : θ (j.val + 1) ≤ θ 0 + 2 * π := by
      have hm_eq : θ m = θ 0 + 2 * π := by simp [θ, show 0 < m by omega]
      rw [← hm_eq]
      rcases eq_or_lt_of_le (show j.val + 1 ≤ m from j.isLt) with hEq | hLt
      · rw [hEq]
      · exact (hθ_strict _ m hLt le_rfl).le
    exact ⟨lt_of_le_of_lt h0j hlo, lt_of_lt_of_le hhi hjm⟩
  refine ⟨vert, arcs, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j t₁ t₂ h
    have hexp : Circle.exp (lin j t₁) = Circle.exp (lin j t₂) := hcirc_inj h
    have habs : |lin j t₁ - lin j t₂| < 2 * π := by
      have ⟨h1lo, h1hi⟩ := hlin_Icc j t₁
      have ⟨h2lo, h2hi⟩ := hlin_Icc j t₂
      have hstep := hθ_step_lt j
      rw [abs_lt]; constructor <;> linarith
    have heq := circle_exp_inj_of_abs_sub_lt habs hexp
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact (hlin_mono j t₁ t₂ hlt).ne heq
    · exact (hlin_mono j t₂ t₁ hgt).ne heq.symm
  · intro j
    change circToS (Circle.exp (lin j 0)) = (vertFun j).val
    have : lin j 0 = θ j.val := by dsimp only [lin]; simp
    rw [this, hvert_val]
  · intro j
    change circToS (Circle.exp (lin j 1)) =
      (vertFun ⟨(j.val + 1) % m, Nat.mod_lt _ (by omega)⟩).val
    have h1 : lin j 1 = θ (j.val + 1) := by dsimp only [lin]; simp
    rw [h1]
    by_cases hlt : j.val + 1 < m
    · have hmod : (j.val + 1) % m = j.val + 1 := Nat.mod_eq_of_lt hlt
      have hidx : (⟨(j.val + 1) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = ⟨j.val + 1, hlt⟩ :=
        Fin.ext hmod
      rw [hidx, ← hvert_val ⟨j.val + 1, hlt⟩]
    · have hjeq : j.val + 1 = m := by omega
      have hmod : (j.val + 1) % m = 0 := by rw [hjeq, Nat.mod_self]
      have hidx : (⟨(j.val + 1) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = ⟨0, by omega⟩ :=
        Fin.ext hmod
      have hm_eq : θ (j.val + 1) = θ 0 + 2 * π := by simp [θ, hjeq, show 0 < m by omega]
      rw [hidx, hm_eq, Circle.exp_add, Circle.exp_two_pi, mul_one, ← hvert_val ⟨0, by omega⟩]
  · intro j t ht hV
    have hmemΘ : ang (cOfV ⟨arcs j t, hV⟩) ∈ Θ :=
      Finset.mem_image.mpr ⟨⟨arcs j t, hV⟩, Finset.mem_attach _ _, rfl⟩
    obtain ⟨i, hi⟩ := eΘ.surjective ⟨ang (cOfV ⟨arcs j t, hV⟩), hmemΘ⟩
    have hc_eq : cOfV ⟨arcs j t, hV⟩ = Circle.exp (lin j t) :=
      hcirc_inj (hcOfV ⟨arcs j t, hV⟩)
    have hθi : θ i.val = ang (cOfV ⟨arcs j t, hV⟩) := by
      simp only [θ, i.isLt, ↓reduceDIte]; exact congrArg Subtype.val hi
    have hexp : Circle.exp (θ i.val) = Circle.exp (lin j t) := by
      rw [hθi, hang_exp, hc_eq]
    have h0i : θ 0 ≤ θ i.val := by
      rcases Nat.eq_zero_or_pos i.val with hi0 | hipos
      · rw [hi0]
      · exact (hθ_strict 0 i.val hipos (by omega)).le
    have him : θ i.val < θ 0 + 2 * π := by
      have hm_eq : θ m = θ 0 + 2 * π := by simp [θ, show 0 < m by omega]
      rw [← hm_eq]; exact hθ_strict i.val m i.isLt le_rfl
    have ⟨hlo, hhi⟩ := hlin_strict_range j t ht
    have habs : |θ i.val - lin j t| < 2 * π := by rw [abs_lt]; constructor <;> linarith
    have heq := circle_exp_inj_of_abs_sub_lt habs hexp
    have ⟨hjlo, hjhi⟩ := hlin_Ioo j t ht
    by_cases hij : i.val ≤ j.val
    · have : θ i.val ≤ θ j.val := by
        rcases eq_or_lt_of_le hij with hEq | hLt
        · rw [hEq]
        · exact (hθ_strict _ _ hLt (by omega)).le
      linarith
    · have : θ (j.val + 1) ≤ θ i.val := by
        rcases eq_or_lt_of_le (show j.val + 1 ≤ i.val by omega) with hEq | hLt
        · rw [hEq]
        · exact (hθ_strict _ _ hLt (by omega)).le
      linarith
  · intro j₁ j₂ hne t₁ ht₁ t₂ heq
    have hexp : Circle.exp (lin j₁ t₁) = Circle.exp (lin j₂ t₂) := hcirc_inj heq
    have ⟨h1lo, h1hi⟩ := hlin_strict_range j₁ t₁ ht₁
    have ⟨h2lo, h2hi⟩ := hlin_range j₂ t₂
    have habs : |lin j₁ t₁ - lin j₂ t₂| < 2 * π := by rw [abs_lt]; constructor <;> linarith
    have hlin_eq := circle_exp_inj_of_abs_sub_lt habs hexp
    have ⟨hj1lo, hj1hi⟩ := hlin_Ioo j₁ t₁ ht₁
    have ⟨hj2lo, hj2hi⟩ := hlin_Icc j₂ t₂
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · have : θ (j₁.val + 1) ≤ θ j₂.val := by
        rcases eq_or_lt_of_le (show j₁.val + 1 ≤ j₂.val by omega) with hEq | hLt
        · rw [hEq]
        · exact (hθ_strict _ _ hLt (by omega)).le
      linarith
    · have : θ (j₂.val + 1) ≤ θ j₁.val := by
        rcases eq_or_lt_of_le (show j₂.val + 1 ≤ j₁.val by omega) with hEq | hLt
        · rw [hEq]
        · exact (hθ_strict _ _ hLt (by omega)).le
      linarith
  · rw [← hcirc_rng]
    ext x; simp only [mem_iUnion, mem_range]
    constructor
    · rintro ⟨j, t, rfl⟩; exact ⟨Circle.exp (lin j t), rfl⟩
    · rintro ⟨c, rfl⟩
      let a : ℝ := if θ 0 ≤ ang c then ang c else ang c + 2 * π
      have ha_exp : Circle.exp a = c := by
        dsimp only [a]; split_ifs with h
        · exact hang_exp c
        · rw [Circle.exp_add, hang_exp, Circle.exp_two_pi, mul_one]
      have ha_mem : a ∈ Ico (θ 0) (θ 0 + 2 * π) := by
        have h0 := hθ_mem ⟨0, by omega⟩; have hc := hang_mem c
        dsimp only [a]; split_ifs with h
        · exact ⟨h, by linarith [h0.1, hc.2]⟩
        · exact ⟨by linarith [h0.2, hc.1], by linarith⟩
      have hex_j : ∃ j : Fin m, θ j.val ≤ a ∧ a ≤ θ (j.val + 1) := by
        let S_le : Finset (Fin m) := Finset.univ.filter fun j ↦ θ j.val ≤ a
        have hS_ne : S_le.Nonempty :=
          ⟨⟨0, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha_mem.1⟩⟩
        let j := S_le.max' hS_ne
        have hj_le : θ j.val ≤ a := (Finset.mem_filter.mp (S_le.max'_mem hS_ne)).2
        refine ⟨j, hj_le, ?_⟩
        by_cases hlt : j.val + 1 < m
        · by_contra hgt; push Not at hgt
          have hmem : (⟨j.val + 1, hlt⟩ : Fin m) ∈ S_le :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt.le⟩
          have hle := S_le.le_max' ⟨j.val + 1, hlt⟩ hmem
          exact Nat.not_succ_le_self j.val hle
        · have hjeq : j.val + 1 = m := by omega
          have hm_eq : θ (j.val + 1) = θ 0 + 2 * π := by simp [θ, hjeq, show 0 < m by omega]
          rw [hm_eq]; exact ha_mem.2.le
      obtain ⟨j, hlo, hhi⟩ := hex_j
      have hstep : 0 < θ (j.val + 1) - θ j.val := sub_pos.mpr (hθ_strict _ _ (by omega) j.isLt)
      let t_val : ℝ := (a - θ j.val) / (θ (j.val + 1) - θ j.val)
      have ht_mem : t_val ∈ I :=
        ⟨div_nonneg (by linarith) hstep.le, (div_le_one hstep).mpr (by linarith)⟩
      refine ⟨j, ⟨t_val, ht_mem⟩, ?_⟩
      change circToS (Circle.exp (lin j ⟨t_val, ht_mem⟩)) = circToS c
      have hlin_a : lin j ⟨t_val, ht_mem⟩ = a := by
        dsimp only [lin, t_val]; field_simp [hstep.ne']; ring
      rw [hlin_a, ha_exp]

/-- Split any Jordan curve `C` at two distinct points `p, q ∈ C` into two injective paths
`γ₁, γ₂ : Path p q` whose ranges cover `C` and intersect solely at `{p, q}`. -/
theorem exists_two_arcs_of_isJordanCurve {S : Type*} [TopologicalSpace S]
    {C : Set S} (hC : IsJordanCurve C) {p q : S} (hp : p ∈ C) (hq : q ∈ C) (hpq : p ≠ q) :
    ∃ γ₁ γ₂ : Path p q,
      Function.Injective γ₁ ∧ Function.Injective γ₂ ∧
      range γ₁ ∪ range γ₂ = C ∧ range γ₁ ∩ range γ₂ = {p, q} := by
  classical
  let V : Finset S := {p, q}
  have hV_sub : (V : Set S) ⊆ C := by
    intro x hx; simp only [V, Finset.coe_insert, Finset.coe_singleton, mem_insert_iff,
      mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · exact hp
    · exact hq
  have hV_card : V.card = 2 := Finset.card_pair hpq
  obtain ⟨vert, arcs, hinj, h0, h1, hopen, hdisj, hcov⟩ :=
    exists_cyclic_arcs_of_isJordanCurve hC V hV_sub (by omega)
  let j0 : Fin V.card := ⟨0, by omega⟩
  let j1 : Fin V.card := ⟨1, by omega⟩
  have hj01 : j0 ≠ j1 := by
    intro h; have hv := congrArg Fin.val h; dsimp only [j0, j1] at hv; omega
  have h01_next : (⟨(j0.val + 1) % V.card, Nat.mod_lt _ (by omega)⟩ : Fin V.card) = j1 :=
    Fin.ext (by simp [j0, j1, hV_card])
  have h10_next : (⟨(j1.val + 1) % V.card, Nat.mod_lt _ (by omega)⟩ : Fin V.card) = j0 :=
    Fin.ext (by simp [j0, j1, hV_card])
  have hmem0 : (vert j0).val = p ∨ (vert j0).val = q := by
    have h := (vert j0).property
    simp only [V, Finset.mem_insert, Finset.mem_singleton] at h; exact h
  have hmem1 : (vert j1).val = p ∨ (vert j1).val = q := by
    have h := (vert j1).property
    simp only [V, Finset.mem_insert, Finset.mem_singleton] at h; exact h
  have hne01 : (vert j0).val ≠ (vert j1).val :=
    fun h ↦ hj01 (vert.injective (Subtype.ext h))
  have hmk : ∀ (a₀ a₁ : C(I, S)),
      Function.Injective a₀ → Function.Injective a₁ →
      a₀ 0 = p → a₀ 1 = q → a₁ 0 = q → a₁ 1 = p →
      (∀ t ∈ Ioo (0 : I) 1, ∀ s : I, a₀ t ≠ a₁ s) →
      range a₀ ∪ range a₁ = C →
      ∃ γ₁ γ₂ : Path p q,
        Function.Injective γ₁ ∧ Function.Injective γ₂ ∧
        range γ₁ ∪ range γ₂ = C ∧ range γ₁ ∩ range γ₂ = {p, q} := by
    intro a₀ a₁ ha₀ ha₁ h00 h01 h10 h11 hdis hU
    let γ₁ : Path p q := ⟨a₀, h00, h01⟩
    let γ₂ : Path p q := (⟨a₁, h10, h11⟩ : Path q p).symm
    have hγ₁_inj : Function.Injective γ₁ := ha₀
    have hγ₂_inj : Function.Injective γ₂ := ha₁.comp fun s t h ↦ by
      simpa using congrArg unitInterval.symm h
    have hγ₂_rng : range γ₂ = range a₁ := Path.symm_range _
    refine ⟨γ₁, γ₂, hγ₁_inj, hγ₂_inj, ?_, ?_⟩
    · rw [hγ₂_rng]; exact hU
    · ext x; constructor
      · rintro ⟨⟨t₁, rfl⟩, hx₂⟩
        rw [hγ₂_rng] at hx₂; obtain ⟨t₂, ht₂⟩ := hx₂
        by_cases ht0 : t₁ = 0
        · left; rw [ht0]; exact γ₁.source
        · by_cases ht1 : t₁ = 1
          · right; rw [ht1]; exact γ₁.target
          · exfalso
            exact hdis t₁ ⟨lt_of_le_of_ne t₁.property.1
                (Ne.symm ht0), lt_of_le_of_ne t₁.property.2 ht1⟩
              t₂ ht₂.symm
      · rintro (rfl | rfl)
        · exact ⟨⟨0, γ₁.source⟩, ⟨0, γ₂.source⟩⟩
        · exact ⟨⟨1, γ₁.target⟩, ⟨1, γ₂.target⟩⟩
  have hcov2 : range (arcs j0) ∪ range (arcs j1) = C := by
    rw [← hcov]; ext x; simp only [mem_union, mem_iUnion]
    constructor
    · rintro (h | h)
      · exact ⟨j0, h⟩
      · exact ⟨j1, h⟩
    · rintro ⟨j, hj⟩
      have hcases : j = j0 ∨ j = j1 := by
        have hjlt : j.val < 2 := hV_card ▸ j.isLt
        rcases (show j.val = 0 ∨ j.val = 1 by omega) with hv | hv
        · left; exact Fin.ext hv
        · right; exact Fin.ext hv
      rcases hcases with rfl | rfl
      · exact Or.inl hj
      · exact Or.inr hj
  rcases hmem0 with hv0 | hv0
  · have hv1 : (vert j1).val = q := hmem1.resolve_left (fun h ↦ hne01 (hv0.trans h.symm))
    exact hmk (arcs j0) (arcs j1) (hinj j0) (hinj j1)
      ((h0 j0).trans hv0) ((h1 j0).trans (h01_next ▸ hv1))
      ((h0 j1).trans hv1) ((h1 j1).trans (h10_next ▸ hv0))
      (hdisj j0 j1 hj01) hcov2
  · have hv1 : (vert j1).val = p := hmem1.resolve_right (fun h ↦ hne01 (hv0.trans h.symm))
    exact hmk (arcs j1) (arcs j0) (hinj j1) (hinj j0)
      ((h0 j1).trans hv1) ((h1 j1).trans (h10_next ▸ hv0))
      ((h0 j0).trans hv0) ((h1 j0).trans (h01_next ▸ hv1))
      (hdisj j1 j0 hj01.symm) (by rw [union_comm]; exact hcov2)

end JordanCurveArcs

/-! ### 2. Step 2: Single-Vertex Truncation and Cubic Surface Graph -/

section VertexTruncation

private lemma filledHull_subset_ball_of_sub {C : Set ℂ} (hC : IsJordanCurve C)
    {R : ℝ} (hR : 0 < R) (hsub : C ⊆ ball (0 : ℂ) R) :
    filledHull C ⊆ ball (0 : ℂ) R := by
  have henc : JordanStrictlyEncloses C (sphere (0 : ℂ) R) := by
    rw [jordanStrictlyEncloses_iff, jordanInside_sphere 0 hR.le]
    exact hsub
  have hsub' := henc.filledHull_subset_jordanInside hC (isJordanCurve_sphere 0 hR)
  rwa [jordanInside_sphere 0 hR.le] at hsub'

private lemma isOpenEmbedding_shift_scale {S : Type*} [TopologicalSpace S]
    {φ : ℂ → S} (hφ : IsOpenEmbedding φ) (z₀ : ℂ) {r : ℝ} (hr : 0 < r) :
    IsOpenEmbedding (fun z : ℂ ↦ φ (z₀ + (r : ℂ) * z)) := by
  have h1 : IsOpenEmbedding (fun z : ℂ ↦ (r : ℂ) * z) :=
    (Homeomorph.mulLeft₀ (r : ℂ) (Complex.ofReal_ne_zero.mpr hr.ne')).isOpenEmbedding
  have h2 : IsOpenEmbedding (fun z : ℂ ↦ z₀ + (r : ℂ) * z) :=
    (Homeomorph.addLeft z₀).isOpenEmbedding.comp h1
  exact hφ.comp h2

private lemma frontier_jordanInside_subset_local {S : Type*} [TopologicalSpace S] [T2Space S]
    {ψ : ℂ → S} (hψ : IsOpenEmbedding ψ) {Γ : Set ℂ} (hΓ : IsJordanCurve Γ) :
    closure (ψ '' jordanInside Γ) ⊆ ψ '' filledHull Γ ∧
      frontier (ψ '' jordanInside Γ) ⊆ ψ '' Γ := by
  have hU_open : IsOpen (ψ '' jordanInside Γ) := hψ.isOpenMap _ hΓ.isOpen_jordanInside
  have hK_cl : IsClosed (ψ '' filledHull Γ) :=
    (hΓ.isCompact_filledHull.image hψ.continuous).isClosed
  have hcl_sub : closure (ψ '' jordanInside Γ) ⊆ ψ '' filledHull Γ :=
    closure_minimal (image_mono (jordanInside_subset_filledHull Γ)) hK_cl
  refine ⟨hcl_sub, fun y ⟨hycl, hynot⟩ ↦ ?_⟩
  rw [hU_open.interior_eq] at hynot
  obtain ⟨w, hw_fill, rfl⟩ := hcl_sub hycl
  have hwΓ : w ∈ Γ := by
    by_contra hnot; exact hynot ⟨w, mem_jordanInside_iff.mpr ⟨hw_fill, hnot⟩, rfl⟩
  exact ⟨w, hwΓ, rfl⟩

private lemma subset_jordanInside_or_disjoint_filledHull {S : Type*} [TopologicalSpace S]
    [T2Space S] {ψ : ℂ → S} (hψ : IsOpenEmbedding ψ) {Γ : Set ℂ} (hΓ : IsJordanCurve Γ)
    {A : Set S} (hA_conn : IsPreconnected A) (hA_disj : Disjoint A (ψ '' Γ)) :
    A ⊆ ψ '' jordanInside Γ ∨ Disjoint A (ψ '' filledHull Γ) := by
  let U : Set S := ψ '' jordanInside Γ
  have hU_open : IsOpen U := hψ.isOpenMap _ hΓ.isOpen_jordanInside
  have ⟨_, hfront⟩ := frontier_jordanInside_subset_local hψ hΓ
  have hsub := isPreconnected_iff_subset_of_disjoint_closed.mp hA_conn
    (closure U) Uᶜ isClosed_closure hU_open.isClosed_compl
    (fun y _ ↦ by
      by_cases hyU : y ∈ U
      · exact Or.inl (subset_closure hyU)
      · exact Or.inr hyU)
    (by
      ext y; simp only [mem_inter_iff, mem_compl_iff, mem_empty_iff_false, iff_false, not_and]
      intro hyA hycl hyU
      exact Set.disjoint_left.mp hA_disj hyA (hfront ⟨hycl, by rwa [hU_open.interior_eq]⟩))
  rcases hsub with hle_cl | hle_compl
  · left; intro y hyA; by_contra hyU
    exact Set.disjoint_left.mp hA_disj hyA (hfront ⟨hle_cl hyA, by rwa [hU_open.interior_eq]⟩)
  · right; rw [Set.disjoint_left]; rintro y hyA ⟨w, hw_fill, rfl⟩
    by_cases hwΓ : w ∈ Γ
    · exact Set.disjoint_left.mp hA_disj hyA ⟨w, hwΓ, rfl⟩
    · exact hle_compl hyA ⟨w, mem_jordanInside_iff.mpr ⟨hw_fill, hwΓ⟩, rfl⟩

/-- **Single-vertex truncation**: given an embedded surface graph `G` satisfying `CycleCover`,
`FaceInDisks φ`, and `ChartEscape φ`, and a vertex `v ∈ G.verts` of degree `d ≥ 4`, there
exists an embedded surface graph `G'` preserving all three invariants while strictly decreasing
the number of vertices of degree at least `4` (replacing `v` by a `d`-cycle of degree-`3`
vertices). -/
theorem exists_truncate_vertex
    {S : Type*} [TopologicalSpace S] [T2Space S] [DecidableEq S]
    {N : ℕ} {φ : Fin N → ℂ → S} (hφ_open : ∀ i, IsOpenEmbedding (φ i))
    (hφ_cov : ⋃ i, φ i '' ball (0 : ℂ) 1 = univ)
    (G : EmbeddedSurfaceGraph S)
    (hcc : G.CycleCover) (hfid : G.FaceInDisks φ) (hesc : G.ChartEscape φ)
    {v : S} (hv : v ∈ G.verts) (hd : 4 ≤ (G.incEdges v).card) :
    ∃ G' : EmbeddedSurfaceGraph S,
      G'.CycleCover ∧ G'.FaceInDisks φ ∧ G'.ChartEscape φ ∧
      (G'.verts.filter fun w ↦ 4 ≤ (G'.incEdges w).card).card <
        (G.verts.filter fun w ↦ 4 ≤ (G.incEdges w).card).card := by
  classical
  -- Step 1: Choose a chart `ψ` at `v` lying inside `φ i₀ '' ball 0 3` and avoiding every
  -- `φ i '' closedBall 0 3` that misses `v`.
  have hv_cov : v ∈ ⋃ i : Fin N, φ i '' ball (0 : ℂ) 1 := hφ_cov ▸ mem_univ v
  obtain ⟨i₀, z₀, hz₀, hz₀_eq⟩ := mem_iUnion.mp hv_cov
  let K_esc : Set S :=
    ⋃ (i : Fin N) (_ : v ∉ φ i '' closedBall (0 : ℂ) 3), φ i '' closedBall (0 : ℂ) 3
  have hK_esc_cl : IsClosed K_esc :=
    isClosed_iUnion_of_finite fun i ↦ isClosed_iUnion_of_finite fun _ ↦
      ((isCompact_closedBall (0 : ℂ) 3).image (hφ_open i).continuous).isClosed
  have hv_not_K_esc : v ∉ K_esc := by
    simp only [K_esc, mem_iUnion, not_exists]; intro i hi; exact hi
  let ψ₀ : ℂ → S := fun z ↦ φ i₀ (z₀ + z)
  have hψ₀ : IsOpenEmbedding ψ₀ := by
    simpa [ψ₀] using isOpenEmbedding_shift_scale (hφ_open i₀) z₀ zero_lt_one
  have hopen_esc : IsOpen (ψ₀ ⁻¹' K_escᶜ) :=
    hK_esc_cl.isOpen_compl.preimage hψ₀.continuous
  obtain ⟨ρ₁, hρ₁_pos, hρ₁_sub⟩ := Metric.isOpen_iff.mp hopen_esc 0 (by
    simpa [ψ₀, hz₀_eq] using hv_not_K_esc)
  let ρ : ℝ := min (ρ₁ / 2) 1
  have hρ_pos : 0 < ρ := lt_min (half_pos hρ₁_pos) zero_lt_one
  have hρ_le1 : ρ ≤ 1 := min_le_right _ _
  let ψ : ℂ → S := fun z ↦ φ i₀ (z₀ + (ρ : ℂ) * z)
  have hψ : IsOpenEmbedding ψ := isOpenEmbedding_shift_scale (hφ_open i₀) z₀ hρ_pos
  have hψ0 : ψ 0 = v := by simp [ψ, hz₀_eq]
  have hψ_in_ball3 : ψ '' closedBall (0 : ℂ) 1 ⊆ φ i₀ '' ball (0 : ℂ) 3 := by
    rintro _ ⟨z, hz, rfl⟩
    refine ⟨z₀ + (ρ : ℂ) * z, mem_ball_zero_iff.mpr ?_, rfl⟩
    have hz0n : ‖z₀‖ < 1 := mem_ball_zero_iff.mp hz₀
    have hzn : ‖z‖ ≤ 1 := mem_closedBall_zero_iff.mp hz
    have hmul : ‖(ρ : ℂ) * z‖ ≤ 1 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ_pos.le]; nlinarith
    calc ‖z₀ + (ρ : ℂ) * z‖ ≤ ‖z₀‖ + ‖(ρ : ℂ) * z‖ := norm_add_le _ _
      _ < 3 := by linarith
  have hψ_disj_esc : Disjoint (ψ '' closedBall (0 : ℂ) 1) K_esc := by
    rw [Set.disjoint_left]
    rintro _ ⟨z, hz, rfl⟩ hK
    have hnorm : ‖(ρ : ℂ) * z‖ < ρ₁ := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ_pos.le]
      have hzn : ‖z‖ ≤ 1 := mem_closedBall_zero_iff.mp hz
      have hle : ρ ≤ ρ₁ / 2 := min_le_left _ _
      nlinarith
    exact hρ₁_sub (mem_ball_zero_iff.mpr hnorm) hK
  -- Step 2: Apply `exists_vertex_crossing_curve` at `v`.
  obtain ⟨δ, hδ_pos, hδ_le1, Γ, m, hΓ_J, hΓ_ball, h0_in, hv_avoid, he_avoid, hm_cross⟩ :=
    exists_vertex_crossing_curve G hv hψ hψ0
  let ψ' : ℂ → S := fun z ↦ ψ ((δ : ℂ) * z)
  have hψ' : IsOpenEmbedding ψ' := by
    simpa [ψ'] using isOpenEmbedding_shift_scale hψ 0 hδ_pos
  have hψ'0 : ψ' 0 = v := by simp [ψ', hψ0]
  have hψ'_cb_sub : ψ' '' closedBall (0 : ℂ) 1 ⊆ ψ '' closedBall (0 : ℂ) 1 := by
    rintro _ ⟨z, hz, rfl⟩
    refine ⟨(δ : ℂ) * z, mem_closedBall_zero_iff.mpr ?_, rfl⟩
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hδ_pos.le]
    nlinarith [mem_closedBall_zero_iff.mp hz]
  have hΓ_fill_cb : filledHull Γ ⊆ closedBall (0 : ℂ) 1 :=
    (filledHull_subset_ball_of_sub hΓ_J (by norm_num) hΓ_ball).trans
      (ball_subset_closedBall.trans (closedBall_subset_closedBall (by norm_num)))
  have hfill_in_ball3 : ψ' '' filledHull Γ ⊆ φ i₀ '' ball (0 : ℂ) 3 :=
    (image_mono hΓ_fill_cb).trans (hψ'_cb_sub.trans hψ_in_ball3)
  let C_v : Set S := ψ' '' Γ
  have hCv_J : IsJordanCurve C_v :=
    hΓ_J.image hψ'.continuous.continuousOn hψ'.injective.injOn
  -- Step 3: Crossing points `pPt e` and cyclic subdivision of `C_v`.
  let pPt : G.incEdges v → S := fun e ↦ G.orientFrom v e.val (m e)
  have hpPt_mem_Cv : ∀ e : G.incEdges v, pPt e ∈ C_v := fun e ↦ (hm_cross e).2.1
  have hpPt_notV : ∀ e : G.incEdges v, pPt e ∉ G.verts := fun e ↦ by
    obtain ⟨s, hs, hse⟩ := G.orientFrom_mem_Ioo_iff v e.val (hm_cross e).1
    exact fun hV ↦ G.edge_open_disjoint_verts e.val s hs (hse ▸ hV)
  have hpPt_inj : Function.Injective pPt := fun e₁ e₂ h ↦ by
    by_contra hne
    have hne1 : e₁.val ≠ e₂.val := fun h1 ↦ hne (Subtype.ext h1)
    obtain ⟨s₁, hs₁, hse₁⟩ := G.orientFrom_mem_Ioo_iff v e₁.val (hm_cross e₁).1
    obtain ⟨s₂, hs₂, hse₂⟩ := G.orientFrom_mem_Ioo_iff v e₂.val (hm_cross e₂).1
    exact G.edge_open_disjoint_edge e₁.val e₂.val hne1 s₁ hs₁ s₂
      (hse₁.symm.trans (h.trans hse₂))
  let P : Finset S := Finset.univ.image pPt
  have hP_card : P.card = (G.incEdges v).card := by
    rw [Finset.card_image_of_injective _ hpPt_inj, Finset.card_univ, Fintype.card_coe]
  have hP_ge4 : 4 ≤ P.card := hP_card ▸ hd
  have hP_sub_Cv : (P : Set S) ⊆ C_v := by
    intro x hx; obtain ⟨e, -, rfl⟩ := Finset.mem_image.mp hx; exact hpPt_mem_Cv e
  have hP_disj_V : Disjoint (P : Set S) (G.verts : Set S) := by
    rw [Set.disjoint_left]; intro x hxP hxV
    obtain ⟨e, -, rfl⟩ := Finset.mem_image.mp hxP
    exact hpPt_notV e hxV
  have hG_inter_Cv : G.carrier ∩ C_v = (P : Set S) := by
    ext x; constructor
    · rintro ⟨hxG, hxCv⟩
      have hx_cb : x ∈ ψ' '' closedBall (0 : ℂ) 1 :=
        image_mono (subset_filledHull.trans hΓ_fill_cb) hxCv
      rcases (G.mem_carrier_iff x).mp hxG with hxV | ⟨e, t, rfl⟩
      · by_cases hxv : x = v
        · subst hxv
          obtain ⟨z, hzΓ, hzeq⟩ := hxCv
          have hz0 : z = 0 := hψ'.injective (hzeq.trans hψ'0.symm)
          exact ((mem_jordanInside_iff.mp h0_in).2 (hz0 ▸ hzΓ)).elim
        · exact (hv_avoid x (Finset.mem_erase.mpr ⟨hxv, hxV⟩) hx_cb).elim
      · by_cases he : e ∈ G.incEdges v
        · have hmem : G.edge e t ∈ range (G.orientFrom v e) := by
            rw [G.range_orientFrom]; exact mem_range_self t
          obtain ⟨s, hs⟩ := hmem
          rw [← hs] at hxCv ⊢
          rcases lt_trichotomy s (m ⟨e, he⟩) with hlt | rfl | hgt
          · obtain ⟨z₁, hz₁_in, hz₁eq⟩ := (hm_cross ⟨e, he⟩).2.2.1 s hlt
            obtain ⟨z₂, hz₂_Γ, hz₂eq⟩ := hxCv
            have hz : z₁ = z₂ := hψ'.injective (hz₁eq.trans hz₂eq.symm)
            exact ((mem_jordanInside_iff.mp hz₁_in).2 (hz ▸ hz₂_Γ)).elim
          · exact Finset.mem_image.mpr ⟨⟨e, he⟩, Finset.mem_univ _, rfl⟩
          · exact ((hm_cross ⟨e, he⟩).2.2.2 s hgt
              (image_mono subset_filledHull hxCv)).elim
        · exact (Set.disjoint_left.mp (he_avoid e he) (mem_range_self t) hx_cb).elim
    · intro hxP
      obtain ⟨e, -, rfl⟩ := Finset.mem_image.mp hxP
      have hmem : pPt e ∈ range (G.edge e.val) := by
        rw [← G.range_orientFrom v e.val]; exact mem_range_self (m e)
      obtain ⟨t, ht⟩ := hmem
      exact ⟨(G.mem_carrier_iff _).mpr (Or.inr ⟨e.val, t, ht⟩), hpPt_mem_Cv e⟩
  obtain ⟨vert, arcs, harcs_inj, harcs_0, harcs_1, harcs_open, harcs_disj, harcs_cov⟩ :=
    exists_cyclic_arcs_of_isJordanCurve hCv_J P hP_sub_Cv (by omega)
  -- Step 4: Define truncated edges and build `G' : EmbeddedSurfaceGraph S`.
  let tailParam : G.incEdges v → C(I, I) := fun e ↦
    ⟨fun t ↦ ⟨(1 - (t : ℝ)) * (m e : ℝ) + (t : ℝ),
      ⟨by have h0 : (0 : ℝ) ≤ (t : ℝ) := t.property.1; have h1 : (t : ℝ) ≤ 1 := t.property.2
          nlinarith [(m e).property.1],
       by have h0 : (0 : ℝ) ≤ (t : ℝ) := t.property.1; have h1 : (t : ℝ) ≤ 1 := t.property.2
          nlinarith [(m e).property.2]⟩⟩,
      (((continuous_const.sub continuous_subtypeVal).mul continuous_const).add
        continuous_subtypeVal).subtype_mk _⟩
  have htail_val : ∀ e (t : I),
      (tailParam e t : ℝ) = (1 - (t : ℝ)) * (m e : ℝ) + (t : ℝ) := fun _ _ ↦ rfl
  have htail_0 : ∀ e, tailParam e 0 = m e := fun e ↦ Subtype.ext (by rw [htail_val]; simp)
  have htail_1 : ∀ e, tailParam e 1 = 1 := fun e ↦ Subtype.ext (by rw [htail_val]; simp)
  have htail_inj : ∀ e, Function.Injective (tailParam e) := fun e t₁ t₂ h ↦ by
    have hv' := congrArg Subtype.val h
    rw [htail_val, htail_val] at hv'
    have hm1 : (m e : ℝ) < 1 := (hm_cross e).1.2
    exact Subtype.ext (by nlinarith)
  have htail_open : ∀ e {t : I}, t ∈ Ioo (0 : I) 1 →
      m e < tailParam e t ∧ tailParam e t < 1 := fun e t ht ↦ by
    have h0 : (0 : ℝ) < (t : ℝ) := ht.1; have h1 : (t : ℝ) < 1 := ht.2
    have hm1 : (m e : ℝ) < 1 := (hm_cross e).1.2
    exact ⟨show (m e : ℝ) < _ by rw [htail_val]; nlinarith,
      show _ < (1 : ℝ) by rw [htail_val]; nlinarith⟩
  let truncEdge : Fin G.numEdges → C(I, S) := fun e ↦
    if h : e ∈ G.incEdges v then (G.orientFrom v e).comp (tailParam ⟨e, h⟩) else G.edge e
  have htrunc_sub_range : ∀ e : Fin G.numEdges, range (truncEdge e) ⊆ range (G.edge e) := by
    intro e; dsimp only [truncEdge]; split_ifs with h
    · rw [← G.range_orientFrom v e]
      rintro _ ⟨t, rfl⟩; exact mem_range_self _
    · exact subset_rfl
  have htrunc_open_in_edge : ∀ e : Fin G.numEdges, ∀ t ∈ Ioo (0 : I) 1,
      truncEdge e t ∈ G.edge e '' Ioo (0 : I) 1 ∧ truncEdge e t ∉ ψ' '' filledHull Γ := by
    intro e t ht
    dsimp only [truncEdge]; split_ifs with h
    · obtain ⟨hgt, hlt⟩ := htail_open ⟨e, h⟩ ht
      have ht_Ioo : tailParam ⟨e, h⟩ t ∈ Ioo (0 : I) 1 :=
        ⟨lt_trans (hm_cross ⟨e, h⟩).1.1 hgt, hlt⟩
      obtain ⟨s, hs, hse⟩ := G.orientFrom_mem_Ioo_iff v e ht_Ioo
      exact ⟨⟨s, hs, hse.symm⟩, (hm_cross ⟨e, h⟩).2.2.2 _ hgt⟩
    · exact ⟨⟨t, ht, rfl⟩, fun hfill ↦
        Set.disjoint_left.mp (he_avoid e h) (mem_range_self t) (image_mono hΓ_fill_cb hfill)⟩
  let G' : EmbeddedSurfaceGraph S :=
    { verts := G.verts.erase v ∪ P
      numEdges := G.numEdges + P.card
      edge := fun i ↦ Sum.elim truncEdge arcs (finSumFinEquiv.symm i)
      edge_injective := fun i ↦ by
        cases h : finSumFinEquiv.symm i with
        | inl e =>
          dsimp only [Sum.elim, truncEdge]; split_ifs with he
          · exact (G.orientFrom_injective v e).comp (htail_inj ⟨e, he⟩)
          · exact G.edge_injective e
        | inr j => exact harcs_inj j
      edge_endpoints := fun i ↦ by
        cases h : finSumFinEquiv.symm i with
        | inl e =>
          dsimp only [Sum.elim, truncEdge]; split_ifs with he
          · simp only [ContinuousMap.comp_apply, htail_0, htail_1]
            exact ⟨Finset.mem_union_right _
                (Finset.mem_image.mpr ⟨⟨e, he⟩, Finset.mem_univ _, rfl⟩),
              Finset.mem_union_left _ (G.orientFrom_one_mem_erase he)⟩
          · have h0ne : G.edge e 0 ≠ v :=
              fun h0 ↦ he ((G.mem_incEdges_iff v e).mpr (Or.inl h0))
            have h1ne : G.edge e 1 ≠ v :=
              fun h1 ↦ he ((G.mem_incEdges_iff v e).mpr (Or.inr h1))
            exact ⟨Finset.mem_union_left _
                (Finset.mem_erase.mpr ⟨h0ne, (G.edge_endpoints e).1⟩),
              Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨h1ne, (G.edge_endpoints e).2⟩)⟩
        | inr j =>
          dsimp only [Sum.elim]
          exact ⟨Finset.mem_union_right _ (harcs_0 j ▸ (vert j).property),
            Finset.mem_union_right _ (harcs_1 j ▸ (vert _).property)⟩
      edge_open_disjoint_verts := fun i t ht hV ↦ by
        cases h : finSumFinEquiv.symm i with
        | inl e =>
          rw [h] at hV; dsimp only [Sum.elim] at hV
          obtain ⟨⟨s, hs, hse⟩, hnot_fill⟩ := htrunc_open_in_edge e t ht
          rcases Finset.mem_union.mp hV with hVe | hP
          · exact G.edge_open_disjoint_verts e s hs (hse.symm ▸ (Finset.mem_erase.mp hVe).2)
          · exact hnot_fill (image_mono subset_filledHull (hP_sub_Cv hP))
        | inr j =>
          rw [h] at hV; dsimp only [Sum.elim] at hV
          rcases Finset.mem_union.mp hV with hVe | hP
          · have hmemCv : arcs j t ∈ C_v :=
              harcs_cov ▸ mem_iUnion.mpr ⟨j, mem_range_self t⟩
            have hmemG : arcs j t ∈ G.carrier :=
              (G.mem_carrier_iff _).mpr (Or.inl (Finset.mem_erase.mp hVe).2)
            exact harcs_open j t ht (Finset.mem_coe.mp (hG_inter_Cv ▸ ⟨hmemG, hmemCv⟩))
          · exact harcs_open j t ht hP
      edge_open_disjoint_edge := fun i₁ i₂ hne t₁ ht₁ t₂ heq ↦ by
        have hne' : finSumFinEquiv.symm i₁ ≠ finSumFinEquiv.symm i₂ :=
          fun h ↦ hne (finSumFinEquiv.symm.injective h)
        cases h₁ : finSumFinEquiv.symm i₁ with
        | inl e₁ =>
          cases h₂ : finSumFinEquiv.symm i₂ with
          | inl e₂ =>
            rw [h₁, h₂] at heq hne'; dsimp only [Sum.elim] at heq
            obtain ⟨⟨s₁, hs₁, hse₁⟩, -⟩ := htrunc_open_in_edge e₁ t₁ ht₁
            obtain ⟨s₂, hs₂⟩ := htrunc_sub_range e₂ (mem_range_self t₂)
            exact G.edge_open_disjoint_edge e₁ e₂ (fun h ↦ hne' (congrArg Sum.inl h))
              s₁ hs₁ s₂ (hse₁.trans (heq.trans hs₂.symm))
          | inr j₂ =>
            rw [h₁, h₂] at heq; dsimp only [Sum.elim] at heq
            have hmemCv : arcs j₂ t₂ ∈ C_v :=
              harcs_cov ▸ mem_iUnion.mpr ⟨j₂, mem_range_self t₂⟩
            exact (htrunc_open_in_edge e₁ t₁ ht₁).2
              (heq ▸ image_mono subset_filledHull hmemCv)
        | inr j₁ =>
          cases h₂ : finSumFinEquiv.symm i₂ with
          | inl e₂ =>
            rw [h₁, h₂] at heq; dsimp only [Sum.elim] at heq
            have hmemCv : arcs j₁ t₁ ∈ C_v :=
              harcs_cov ▸ mem_iUnion.mpr ⟨j₁, mem_range_self t₁⟩
            obtain ⟨s₂, hs₂⟩ := htrunc_sub_range e₂ (mem_range_self t₂)
            have hmemG : arcs j₁ t₁ ∈ G.carrier :=
              (G.mem_carrier_iff _).mpr (Or.inr ⟨e₂, s₂, hs₂.trans heq.symm⟩)
            exact harcs_open j₁ t₁ ht₁
              (Finset.mem_coe.mp (hG_inter_Cv ▸ ⟨hmemG, hmemCv⟩))
          | inr j₂ =>
            rw [h₁, h₂] at heq hne'; dsimp only [Sum.elim] at heq
            exact harcs_disj j₁ j₂ (fun h ↦ hne' (congrArg Sum.inr h)) t₁ ht₁ t₂ heq }
  -- Step 5: Exact carrier formula `G'.carrier = (G.carrier \ ψ' '' jordanInside Γ) ∪ C_v`.
  have hG'_car : G'.carrier = (G.carrier \ ψ' '' jordanInside Γ) ∪ C_v := by
    ext x; constructor
    · intro hx
      rcases (G'.mem_carrier_iff x).mp hx with hV | ⟨i, t, rfl⟩
      · rcases Finset.mem_union.mp hV with hVe | hP
        · left; refine ⟨(G.mem_carrier_iff _).mpr (Or.inl (Finset.mem_erase.mp hVe).2), ?_⟩
          intro hin
          exact hv_avoid x hVe
            (image_mono ((jordanInside_subset_filledHull Γ).trans hΓ_fill_cb) hin)
        · exact Or.inr (hP_sub_Cv hP)
      · change Sum.elim truncEdge arcs (finSumFinEquiv.symm i) t ∈ _
        cases h : finSumFinEquiv.symm i with
        | inl e =>
          dsimp only [Sum.elim, truncEdge]; split_ifs with he
          · by_cases ht0 : t = 0
            · right; rw [ht0]; simp only [ContinuousMap.comp_apply, htail_0]
              exact hpPt_mem_Cv ⟨e, he⟩
            · left
              have hmemG : G.orientFrom v e (tailParam ⟨e, he⟩ t) ∈ G.carrier := by
                have hm : G.orientFrom v e (tailParam ⟨e, he⟩ t) ∈ range (G.edge e) := by
                  rw [← G.range_orientFrom v e]; exact mem_range_self _
                obtain ⟨s, hs⟩ := hm; exact (G.mem_carrier_iff _).mpr (Or.inr ⟨e, s, hs⟩)
              refine ⟨hmemG, fun hin ↦ ?_⟩
              have hgt : m ⟨e, he⟩ < tailParam ⟨e, he⟩ t := by
                have htpos : (0 : ℝ) < (t : ℝ) := lt_of_le_of_ne t.property.1 (Ne.symm fun h0 ↦
                  ht0 (Subtype.ext h0))
                have hm1 : (m ⟨e, he⟩ : ℝ) < 1 := (hm_cross ⟨e, he⟩).1.2
                change (m ⟨e, he⟩ : ℝ) < (1 - (t : ℝ)) * (m ⟨e, he⟩ : ℝ) + (t : ℝ)
                nlinarith
              exact (hm_cross ⟨e, he⟩).2.2.2 _ hgt
                (image_mono (jordanInside_subset_filledHull Γ) hin)
          · left; refine ⟨(G.mem_carrier_iff _).mpr (Or.inr ⟨e, t, rfl⟩), fun hin ↦ ?_⟩
            exact Set.disjoint_left.mp (he_avoid e he) (mem_range_self t)
              (image_mono ((jordanInside_subset_filledHull Γ).trans hΓ_fill_cb) hin)
        | inr j =>
          right; exact harcs_cov ▸ mem_iUnion.mpr ⟨j, mem_range_self t⟩
    · rintro (⟨hxG, hx_not_in⟩ | hxCv)
      · rcases (G.mem_carrier_iff x).mp hxG with hxV | ⟨e, t, rfl⟩
        · have hxv : x ≠ v := fun h ↦ hx_not_in (h ▸ ⟨0, h0_in, hψ'0⟩)
          exact (G'.mem_carrier_iff x).mpr
            (Or.inl (Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hxv, hxV⟩)))
        · by_cases he : e ∈ G.incEdges v
          · have hmem : G.edge e t ∈ range (G.orientFrom v e) := by
              rw [G.range_orientFrom]; exact mem_range_self t
            obtain ⟨s, hs⟩ := hmem
            have hle : m ⟨e, he⟩ ≤ s := by
              by_contra hlt; push Not at hlt
              exact hx_not_in (hs ▸ (hm_cross ⟨e, he⟩).2.2.1 s hlt)
            have hm1 : (0 : ℝ) < 1 - (m ⟨e, he⟩ : ℝ) :=
              sub_pos.mpr (hm_cross ⟨e, he⟩).1.2
            let u : I := ⟨((s : ℝ) - (m ⟨e, he⟩ : ℝ)) / (1 - (m ⟨e, he⟩ : ℝ)),
              div_nonneg (sub_nonneg.mpr hle) hm1.le,
              (div_le_one hm1).mpr (by linarith [s.property.2])⟩
            have htu : tailParam ⟨e, he⟩ u = s := Subtype.ext (by
              rw [htail_val]; dsimp only [u]; field_simp [hm1.ne']; ring)
            refine (G'.mem_carrier_iff _).mpr (Or.inr ⟨finSumFinEquiv (Sum.inl e), u, ?_⟩)
            change Sum.elim truncEdge arcs (finSumFinEquiv.symm (finSumFinEquiv (Sum.inl e))) u = _
            simp only [Equiv.symm_apply_apply, Sum.elim_inl, truncEdge, he, ↓reduceDIte,
              ContinuousMap.comp_apply, htu, hs]
          · refine (G'.mem_carrier_iff _).mpr (Or.inr ⟨finSumFinEquiv (Sum.inl e), t, ?_⟩)
            change Sum.elim truncEdge arcs (finSumFinEquiv.symm (finSumFinEquiv (Sum.inl e))) t = _
            simp only [Equiv.symm_apply_apply, Sum.elim_inl, truncEdge, he, ↓reduceDIte]
      · rw [← harcs_cov] at hxCv
        obtain ⟨j, t, rfl⟩ := mem_iUnion.mp hxCv
        refine (G'.mem_carrier_iff _).mpr (Or.inr ⟨finSumFinEquiv (Sum.inr j), t, ?_⟩)
        change Sum.elim truncEdge arcs (finSumFinEquiv.symm (finSumFinEquiv (Sum.inr j))) t = _
        simp only [Equiv.symm_apply_apply, Sum.elim_inr]
  -- Helper: any Jordan curve in `G.carrier` missing `v` avoids `ψ' '' jordanInside Γ`.
  have hdisj_of_notMem : ∀ C : Set S, C ⊆ G.carrier → IsJordanCurve C → v ∉ C →
      Disjoint C (ψ' '' jordanInside Γ) := by
    intro C hCG hC hvC
    rw [Set.disjoint_left]; intro y hyC hy_in
    have hyv : y ≠ v := fun h ↦ hvC (h ▸ hyC)
    have hy_cb : y ∈ ψ' '' closedBall (0 : ℂ) 1 :=
      image_mono ((jordanInside_subset_filledHull Γ).trans hΓ_fill_cb) hy_in
    rcases (G.mem_carrier_iff y).mp (hCG hyC) with hyV | ⟨e, t, rfl⟩
    · exact hv_avoid y (Finset.mem_erase.mpr ⟨hyv, hyV⟩) hy_cb
    · by_cases he : e ∈ G.incEdges v
      · by_cases ht0 : t = 0
        · subst ht0
          have hyV : G.edge e 0 ∈ G.verts := (G.edge_endpoints e).1
          exact hv_avoid _ (Finset.mem_erase.mpr ⟨hyv, hyV⟩) hy_cb
        · by_cases ht1 : t = 1
          · subst ht1
            have hyV : G.edge e 1 ∈ G.verts := (G.edge_endpoints e).2
            exact hv_avoid _ (Finset.mem_erase.mpr ⟨hyv, hyV⟩) hy_cb
          · have hsub := range_edge_subset_of_mem_isJordanCurve G hCG hC e
              ⟨lt_of_le_of_ne t.property.1 (Ne.symm ht0), lt_of_le_of_ne t.property.2 ht1⟩ hyC
            rcases (G.mem_incEdges_iff v e).mp he with h0 | h1
            · exact hvC (hsub ⟨0, h0⟩)
            · exact hvC (hsub ⟨1, h1⟩)
      · exact Set.disjoint_left.mp (he_avoid e he) (mem_range_self t) hy_cb
  -- Step 6: Verify all four properties of `G'`.
  refine ⟨G', ?_, ?_, ?_, ?_⟩
  · -- (1) `G'.CycleCover`
    intro x hx
    rw [hG'_car] at hx
    by_cases hxCv : x ∈ C_v
    · exact ⟨C_v, hG'_car ▸ subset_union_right, hCv_J, hxCv⟩
    · rcases hx with ⟨hxG, hx_not_in⟩ | hxCv'
      · have hx_not_fill : x ∉ ψ' '' filledHull Γ := fun hfill ↦ by
          obtain ⟨z, hz_fill, rfl⟩ := hfill
          by_cases hzΓ : z ∈ Γ
          · exact hxCv ⟨z, hzΓ, rfl⟩
          · exact hx_not_in ⟨z, mem_jordanInside_iff.mpr ⟨hz_fill, hzΓ⟩, rfl⟩
        obtain ⟨C, hCG, hC, hxC⟩ := hcc x hxG
        by_cases hvC : v ∈ C
        · obtain ⟨e₁, he₁, e₂, he₂, hne12, hsub₁, hsub₂, hdisj_other⟩ :=
            exists_two_incEdges_of_mem_isJordanCurve G hCG hC hv hvC
          let p₁ : S := pPt ⟨e₁, he₁⟩
          let p₂ : S := pPt ⟨e₂, he₂⟩
          have hp12 : p₁ ≠ p₂ := fun h ↦ hne12 (congrArg Subtype.val (hpPt_inj h))
          have hp₁C : p₁ ∈ C := by
            have hm : p₁ ∈ range (G.edge e₁) := by
              rw [← G.range_orientFrom v e₁]; exact mem_range_self _
            exact hsub₁ hm
          have hp₂C : p₂ ∈ C := by
            have hm : p₂ ∈ range (G.edge e₂) := by
              rw [← G.range_orientFrom v e₂]; exact mem_range_self _
            exact hsub₂ hm
          obtain ⟨γA₀, γB₀, hγA₀_inj, hγB₀_inj, hAB_U, hAB_I⟩ :=
            exists_two_arcs_of_isJordanCurve hC hp₁C hp₂C hp12
          have hv_not_pair : v ∉ ({p₁, p₂} : Set S) := by
            intro h; simp only [mem_insert_iff, mem_singleton_iff] at h
            rcases h with h1 | h2
            · exact hpPt_notV ⟨e₁, he₁⟩ (by change p₁ ∈ G.verts; rw [← h1]; exact hv)
            · exact hpPt_notV ⟨e₂, he₂⟩ (by change p₂ ∈ G.verts; rw [← h2]; exact hv)
          have hv_AB : v ∈ range γA₀ ∨ v ∈ range γB₀ := by
            rw [← mem_union, hAB_U]; exact hvC
          -- Orient `(γA, γB)` so `v ∈ range γA`.
          have hreroute : ∀ (γA γB : Path p₁ p₂),
              Function.Injective γA → Function.Injective γB →
              range γA ∪ range γB = C → range γA ∩ range γB = {p₁, p₂} →
              v ∈ range γA →
              ∃ C' ⊆ G'.carrier, IsJordanCurve C' ∧ x ∈ C' := by
            intro γA γB hγA_inj hγB_inj hU hI hvA
            let W₁ : Set S := G.orientFrom v e₁ '' Icc 0 (m ⟨e₁, he₁⟩)
            let W₂ : Set S := G.orientFrom v e₂ '' Icc 0 (m ⟨e₂, he₂⟩)
            let W : Set S := W₁ ∪ W₂
            have hW_sub_C : W ⊆ C := by
              rintro y (⟨t, _, rfl⟩ | ⟨t, _, rfl⟩)
              · exact hsub₁ (by rw [← G.range_orientFrom v e₁]; exact mem_range_self t)
              · exact hsub₂ (by rw [← G.range_orientFrom v e₂]; exact mem_range_self t)
            have hW_sub_fill : W ⊆ ψ' '' filledHull Γ := by
              rintro y (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩)
              · rcases eq_or_lt_of_le ht.2 with rfl | hlt
                · exact image_mono subset_filledHull (hpPt_mem_Cv ⟨e₁, he₁⟩)
                · exact image_mono (jordanInside_subset_filledHull Γ)
                    ((hm_cross ⟨e₁, he₁⟩).2.2.1 t hlt)
              · rcases eq_or_lt_of_le ht.2 with rfl | hlt
                · exact image_mono subset_filledHull (hpPt_mem_Cv ⟨e₂, he₂⟩)
                · exact image_mono (jordanInside_subset_filledHull Γ)
                    ((hm_cross ⟨e₂, he₂⟩).2.2.1 t hlt)
            have hW_conn : IsConnected W := by
              have hI1 : IsConnected (Icc (0 : I) (m ⟨e₁, he₁⟩)) :=
                ⟨⟨0, le_rfl, (m ⟨e₁, he₁⟩).property.1⟩, isPreconnected_Icc⟩
              have hI2 : IsConnected (Icc (0 : I) (m ⟨e₂, he₂⟩)) :=
                ⟨⟨0, le_rfl, (m ⟨e₂, he₂⟩).property.1⟩, isPreconnected_Icc⟩
              have h1 : IsConnected W₁ :=
                hI1.image _ (G.orientFrom v e₁).continuous.continuousOn
              have h2 : IsConnected W₂ :=
                hI2.image _ (G.orientFrom v e₂).continuous.continuousOn
              have hv1 : v ∈ W₁ :=
                ⟨0, ⟨le_rfl, (m ⟨e₁, he₁⟩).property.1⟩, G.orientFrom_zero he₁⟩
              have hv2 : v ∈ W₂ :=
                ⟨0, ⟨le_rfl, (m ⟨e₂, he₂⟩).property.1⟩, G.orientFrom_zero he₂⟩
              exact IsConnected.union (H := ⟨v, hv1, hv2⟩) h1 h2
            have hW_diff_conn : IsConnected (W \ {p₁, p₂}) := by
              have hW1' :
                  W₁ \ {p₁, p₂} = G.orientFrom v e₁ '' Ico 0 (m ⟨e₁, he₁⟩) := by
                ext y; constructor
                · rintro ⟨⟨t, ht, rfl⟩, hnot⟩
                  refine ⟨t, ⟨ht.1, lt_of_le_of_ne ht.2 ?_⟩, rfl⟩
                  intro htm; exact hnot (Or.inl (htm ▸ rfl))
                · rintro ⟨t, ht, rfl⟩
                  refine ⟨⟨t, ⟨ht.1, ht.2.le⟩, rfl⟩, ?_⟩
                  intro hp; simp only [mem_insert_iff, mem_singleton_iff] at hp
                  rcases hp with h1 | h2
                  · exact ht.2.ne (G.orientFrom_injective v e₁ h1)
                  · by_cases ht0 : t = 0
                    · exact hpPt_notV ⟨e₂, he₂⟩ (by
                        change p₂ ∈ G.verts
                        rw [← h2, ht0, G.orientFrom_zero he₁]; exact hv)
                    · have htIoo : t ∈ Ioo (0 : I) 1 :=
                        ⟨lt_of_le_of_ne t.property.1 (Ne.symm ht0),
                          lt_trans ht.2 (hm_cross ⟨e₁, he₁⟩).1.2⟩
                      obtain ⟨s₁, hs₁, hse₁⟩ := G.orientFrom_mem_Ioo_iff v e₁ htIoo
                      obtain ⟨s₂, -, hse₂⟩ :=
                        G.orientFrom_mem_Ioo_iff v e₂ (hm_cross ⟨e₂, he₂⟩).1
                      exact G.edge_open_disjoint_edge e₁ e₂ hne12 s₁ hs₁ s₂
                        (hse₁.symm.trans (h2.trans hse₂))
              have hW2' :
                  W₂ \ {p₁, p₂} = G.orientFrom v e₂ '' Ico 0 (m ⟨e₂, he₂⟩) := by
                ext y; constructor
                · rintro ⟨⟨t, ht, rfl⟩, hnot⟩
                  refine ⟨t, ⟨ht.1, lt_of_le_of_ne ht.2 ?_⟩, rfl⟩
                  intro htm; exact hnot (Or.inr (htm ▸ rfl))
                · rintro ⟨t, ht, rfl⟩
                  refine ⟨⟨t, ⟨ht.1, ht.2.le⟩, rfl⟩, ?_⟩
                  intro hp; simp only [mem_insert_iff, mem_singleton_iff] at hp
                  rcases hp with h1 | h2
                  · by_cases ht0 : t = 0
                    · exact hpPt_notV ⟨e₁, he₁⟩ (by
                        change p₁ ∈ G.verts
                        rw [← h1, ht0, G.orientFrom_zero he₂]; exact hv)
                    · have htIoo : t ∈ Ioo (0 : I) 1 :=
                        ⟨lt_of_le_of_ne t.property.1 (Ne.symm ht0),
                          lt_trans ht.2 (hm_cross ⟨e₂, he₂⟩).1.2⟩
                      obtain ⟨s₂, hs₂, hse₂⟩ := G.orientFrom_mem_Ioo_iff v e₂ htIoo
                      obtain ⟨s₁, -, hse₁⟩ :=
                        G.orientFrom_mem_Ioo_iff v e₁ (hm_cross ⟨e₁, he₁⟩).1
                      exact G.edge_open_disjoint_edge e₂ e₁ hne12.symm s₂ hs₂ s₁
                        (hse₂.symm.trans (h1.trans hse₁))
                  · exact ht.2.ne (G.orientFrom_injective v e₂ h2)
              have hsplit : W \ {p₁, p₂} = (W₁ \ {p₁, p₂}) ∪ (W₂ \ {p₁, p₂}) :=
                union_sdiff_distrib
              rw [hsplit, hW1', hW2']
              have hI1 : IsConnected (Ico (0 : I) (m ⟨e₁, he₁⟩)) :=
                ⟨⟨0, le_rfl, (hm_cross ⟨e₁, he₁⟩).1.1⟩, isPreconnected_Ico⟩
              have hI2 : IsConnected (Ico (0 : I) (m ⟨e₂, he₂⟩)) :=
                ⟨⟨0, le_rfl, (hm_cross ⟨e₂, he₂⟩).1.1⟩, isPreconnected_Ico⟩
              have h1 : IsConnected (G.orientFrom v e₁ '' Ico 0 (m ⟨e₁, he₁⟩)) :=
                hI1.image _ (G.orientFrom v e₁).continuous.continuousOn
              have h2 : IsConnected (G.orientFrom v e₂ '' Ico 0 (m ⟨e₂, he₂⟩)) :=
                hI2.image _ (G.orientFrom v e₂).continuous.continuousOn
              have hv1 : v ∈ G.orientFrom v e₁ '' Ico 0 (m ⟨e₁, he₁⟩) :=
                ⟨0, ⟨le_rfl, (hm_cross ⟨e₁, he₁⟩).1.1⟩, G.orientFrom_zero he₁⟩
              have hv2 : v ∈ G.orientFrom v e₂ '' Ico 0 (m ⟨e₂, he₂⟩) :=
                ⟨0, ⟨le_rfl, (hm_cross ⟨e₂, he₂⟩).1.1⟩, G.orientFrom_zero he₂⟩
              exact IsConnected.union (H := ⟨v, hv1, hv2⟩) h1 h2
            have hW_sub_γA : W ⊆ range γA := by
              have hsub_diff := isPreconnected_iff_subset_of_disjoint_closed.mp
                hW_diff_conn.isPreconnected (range γA) (range γB)
                (isCompact_range γA.continuous).isClosed
                (isCompact_range γB.continuous).isClosed
                (fun y hy ↦ by rw [hU]; exact hW_sub_C hy.1)
                (by
                  ext y
                  simp only [mem_inter_iff, mem_sdiff, mem_empty_iff_false, iff_false]
                  rintro ⟨⟨_, hynot⟩, hyA, hyB⟩
                  exact hynot (hI ▸ ⟨hyA, hyB⟩))
              have hv_in_Wdiff : v ∈ W \ {p₁, p₂} :=
                ⟨Or.inl ⟨0, ⟨le_rfl, (m ⟨e₁, he₁⟩).property.1⟩, G.orientFrom_zero he₁⟩,
                  hv_not_pair⟩
              have hv_notB : v ∉ range γB := fun hvB ↦ hv_not_pair (hI ▸ ⟨hvA, hvB⟩)
              have hdiff_sub : W \ {p₁, p₂} ⊆ range γA :=
                hsub_diff.resolve_right (fun hB ↦ hv_notB (hB hv_in_Wdiff))
              intro y hyW
              by_cases hyp : y ∈ ({p₁, p₂} : Set S)
              · rcases hyp with rfl | rfl
                · exact ⟨0, γA.source⟩
                · exact ⟨1, γA.target⟩
              · exact hdiff_sub ⟨hyW, hyp⟩
            have hγA_eq_W : range γA = W := by
              refine subset_antisymm ?_ hW_sub_γA
              let γAHomeo : I ≃ₜ range γA :=
                Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective
                  (fun t ↦ (⟨γA t, mem_range_self t⟩ : range γA))
                  ⟨fun _ _ h ↦ hγA_inj (congrArg Subtype.val h),
                    fun ⟨_, t, ht⟩ ↦ ⟨t, Subtype.ext ht⟩⟩)
                  (γA.continuous.subtype_mk _)
              let T : Set I := γA ⁻¹' W
              have hT_conn : IsPreconnected T := by
                have hW_sub_rng : W ⊆ range γA := hW_sub_γA
                let Wsub : Set (range γA) := Subtype.val ⁻¹' W
                have hWsub_conn : IsPreconnected Wsub := by
                  have : Subtype.val '' Wsub = W := Subtype.image_preimage_coe _ _ |> fun h ↦
                    h.trans (inter_eq_self_of_subset_right hW_sub_rng)
                  have hemb : Topology.IsEmbedding (Subtype.val : range γA → S) :=
                    Topology.IsEmbedding.subtypeVal
                  rw [← hemb.isInducing.isPreconnected_image, this]
                  exact hW_conn.isPreconnected
                have hT_eq : T = γAHomeo.symm '' Wsub := by
                  ext t; constructor
                  · intro ht
                    exact ⟨⟨γA t, mem_range_self t⟩, ht, γAHomeo.symm_apply_apply t⟩
                  · rintro ⟨⟨y, hyA⟩, hyW, rfl⟩
                    change γA (γAHomeo.symm ⟨y, hyA⟩) ∈ W
                    have : γA (γAHomeo.symm ⟨y, hyA⟩) = y :=
                      congrArg Subtype.val (γAHomeo.apply_symm_apply ⟨y, hyA⟩)
                    rw [this]; exact hyW
                rw [hT_eq]
                exact hWsub_conn.image _ γAHomeo.symm.continuous.continuousOn
              have h0T : (0 : I) ∈ T := by
                change γA 0 ∈ W; rw [γA.source]
                exact Or.inl ⟨m ⟨e₁, he₁⟩, ⟨(m ⟨e₁, he₁⟩).property.1, le_rfl⟩, rfl⟩
              have h1T : (1 : I) ∈ T := by
                change γA 1 ∈ W; rw [γA.target]
                exact Or.inr ⟨m ⟨e₂, he₂⟩, ⟨(m ⟨e₂, he₂⟩).property.1, le_rfl⟩, rfl⟩
              rintro _ ⟨t, rfl⟩
              exact hT_conn.Icc_subset h0T h1T ⟨t.property.1, t.property.2⟩
            have hxB : x ∈ range γB := by
              have hxU : x ∈ range γA ∪ range γB := hU ▸ hxC
              exact hxU.resolve_left (fun hxA ↦ hx_not_fill (hW_sub_fill (hγA_eq_W ▸ hxA)))
            have hB_inter_fill : range γB ∩ ψ' '' filledHull Γ = {p₁, p₂} := by
              ext y; constructor
              · rintro ⟨hyB, hy_fill⟩
                have hyC : y ∈ C := hU ▸ Or.inr hyB
                have hyG : y ∈ G.carrier := hCG hyC
                have hyv : y ≠ v := fun h ↦ hv_not_pair (hI ▸ ⟨hvA, h ▸ hyB⟩)
                have hy_cb : y ∈ ψ' '' closedBall (0 : ℂ) 1 := image_mono hΓ_fill_cb hy_fill
                rcases (G.mem_carrier_iff y).mp hyG with hyV | ⟨e, t, rfl⟩
                · exact (hv_avoid y (Finset.mem_erase.mpr ⟨hyv, hyV⟩) hy_cb).elim
                · by_cases he : e ∈ G.incEdges v
                  · have hm : G.edge e t ∈ range (G.orientFrom v e) := by
                      rw [G.range_orientFrom]; exact mem_range_self t
                    obtain ⟨s, hs⟩ := hm
                    have hs_le : s ≤ m ⟨e, he⟩ := by
                      by_contra hgt; push Not at hgt
                      exact (hm_cross ⟨e, he⟩).2.2.2 s hgt (hs ▸ hy_fill)
                    have hs_pos : (0 : I) < s := lt_of_le_of_ne s.property.1 (Ne.symm fun h0 ↦
                      hyv (hs.symm.trans (h0 ▸ G.orientFrom_zero he)))
                    have hs_lt1 : s < 1 := lt_of_le_of_lt hs_le (hm_cross ⟨e, he⟩).1.2
                    obtain ⟨u, hu, hsu⟩ := G.orientFrom_mem_Ioo_iff v e ⟨hs_pos, hs_lt1⟩
                    have hee : e = e₁ ∨ e = e₂ := by
                      by_contra hnot; push Not at hnot
                      exact Set.disjoint_left.mp (hdisj_other e he hnot.1 hnot.2) hyC
                        ⟨u, hu, hsu.symm.trans hs⟩
                    have hyW : G.edge e t ∈ W := by
                      rcases hee with rfl | rfl
                      · exact Or.inl ⟨s, ⟨s.property.1, hs_le⟩, hs⟩
                      · exact Or.inr ⟨s, ⟨s.property.1, hs_le⟩, hs⟩
                    exact hI ▸ ⟨hγA_eq_W.symm ▸ hyW, hyB⟩
                  · exact (Set.disjoint_left.mp (he_avoid e he) (mem_range_self t) hy_cb).elim
              · rintro (rfl | rfl)
                · exact ⟨⟨0, γB.source⟩,
                    image_mono subset_filledHull (hpPt_mem_Cv ⟨e₁, he₁⟩)⟩
                · exact ⟨⟨1, γB.target⟩,
                    image_mono subset_filledHull (hpPt_mem_Cv ⟨e₂, he₂⟩)⟩
            obtain ⟨η, _, hη_inj, _, hη_U, _⟩ :=
              exists_two_arcs_of_isJordanCurve hCv_J (hpPt_mem_Cv ⟨e₁, he₁⟩)
                (hpPt_mem_Cv ⟨e₂, he₂⟩) hp12
            have hη_sub_Cv : range η ⊆ C_v := subset_union_left.trans (le_of_eq hη_U)
            have hmeet : range γB ∩ range η = {p₁, p₂} := by
              ext y; constructor
              · rintro ⟨hyB, hyη⟩
                exact hB_inter_fill ▸
                  ⟨hyB, image_mono subset_filledHull (hη_sub_Cv hyη)⟩
              · rintro (rfl | rfl)
                · exact ⟨⟨0, γB.source⟩, ⟨0, η.source⟩⟩
                · exact ⟨⟨1, γB.target⟩, ⟨1, η.target⟩⟩
            refine ⟨range γB ∪ range η, ?_,
              isJordanCurve_range_union_range_of_inter_eq_pair hγB_inj hη_inj hmeet, Or.inl hxB⟩
            rw [hG'_car]
            rintro y (hyB | hyη)
            · by_cases hyCv : y ∈ C_v
              · exact Or.inr hyCv
              · left; refine ⟨hCG (hU ▸ Or.inr hyB), fun hy_in ↦ ?_⟩
                have hyp : y ∈ ({p₁, p₂} : Set S) :=
                  hB_inter_fill ▸ ⟨hyB, image_mono (jordanInside_subset_filledHull Γ) hy_in⟩
                rcases hyp with rfl | rfl
                · exact hyCv (hpPt_mem_Cv ⟨e₁, he₁⟩)
                · exact hyCv (hpPt_mem_Cv ⟨e₂, he₂⟩)
            · exact Or.inr (hη_sub_Cv hyη)
          rcases hv_AB with hvA | hvB
          · exact hreroute γA₀ γB₀ hγA₀_inj hγB₀_inj hAB_U hAB_I hvA
          · exact hreroute γB₀ γA₀ hγB₀_inj hγA₀_inj (by rw [union_comm]; exact hAB_U)
              (by rw [inter_comm]; exact hAB_I) hvB
        · refine ⟨C, ?_, hC, hxC⟩
          rw [hG'_car]
          intro y hyC
          exact Or.inl ⟨hCG hyC, Set.disjoint_left.mp (hdisj_of_notMem C hCG hC hvC) hyC⟩
      · exact (hxCv hxCv').elim
  · -- (2) `G'.FaceInDisks φ`
    intro x hx
    have hx_not_Cv : x ∉ C_v := fun h ↦ hx (hG'_car ▸ Or.inr h)
    have hcomp_disj_Cv : Disjoint (connectedComponentIn G'.carrierᶜ x) C_v := by
      rw [Set.disjoint_left]; intro y hy hyCv
      exact (connectedComponentIn_subset G'.carrierᶜ x hy) (hG'_car ▸ Or.inr hyCv)
    have hbranch := subset_jordanInside_or_disjoint_filledHull hψ' hΓ_J
      isPreconnected_connectedComponentIn hcomp_disj_Cv
    rcases hbranch with hin | hout
    · refine ⟨i₀, ?_⟩
      exact (closure_mono hin).trans
        ((frontier_jordanInside_subset_local hψ' hΓ_J).1.trans hfill_in_ball3)
    · have hx_notG : x ∉ G.carrier := fun hxG ↦ by
        have hx_not_in : x ∉ ψ' '' jordanInside Γ := fun hx_in ↦
          Set.disjoint_left.mp hout (mem_connectedComponentIn hx)
            (image_mono (jordanInside_subset_filledHull Γ) hx_in)
        exact hx (hG'_car ▸ Or.inl ⟨hxG, hx_not_in⟩)
      have hsub_compl : connectedComponentIn G'.carrierᶜ x ⊆ G.carrierᶜ := by
        intro y hy hyG
        have hy_not_in : y ∉ ψ' '' jordanInside Γ := fun hy_in ↦
          Set.disjoint_left.mp hout hy (image_mono (jordanInside_subset_filledHull Γ) hy_in)
        exact (connectedComponentIn_subset G'.carrierᶜ x hy)
          (hG'_car ▸ Or.inl ⟨hyG, hy_not_in⟩)
      have hsub_cc : connectedComponentIn G'.carrierᶜ x ⊆ connectedComponentIn G.carrierᶜ x :=
        isPreconnected_connectedComponentIn.subset_connectedComponentIn
          (mem_connectedComponentIn hx) hsub_compl
      obtain ⟨i, hi⟩ := hfid x hx_notG
      exact ⟨i, (closure_mono hsub_cc).trans hi⟩
  · -- (3) `G'.ChartEscape φ`
    intro i
    obtain ⟨C, hCG, hC, hdisj⟩ := hesc i
    by_cases hvC : v ∈ C
    · have hv_not_cb : v ∉ φ i '' closedBall (0 : ℂ) 3 :=
        Set.disjoint_left.mp hdisj hvC
      refine ⟨C_v, hG'_car ▸ subset_union_right, hCv_J, ?_⟩
      rw [Set.disjoint_left]; intro y hyCv hy_cb
      have hy_psi : y ∈ ψ '' closedBall (0 : ℂ) 1 :=
        hψ'_cb_sub (image_mono (subset_filledHull.trans hΓ_fill_cb) hyCv)
      exact Set.disjoint_left.mp hψ_disj_esc hy_psi
        (mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨hv_not_cb, hy_cb⟩⟩)
    · refine ⟨C, ?_, hC, hdisj⟩
      rw [hG'_car]; intro y hyC
      exact Or.inl ⟨hCG hyC, Set.disjoint_left.mp (hdisj_of_notMem C hCG hC hvC) hyC⟩
  · -- (4) Strict decrease of vertices of degree `≥ 4`.
    have hdeg_old : ∀ w ∈ G.verts.erase v, (G'.incEdges w).card = (G.incEdges w).card := by
      intro w hw
      have hw_ne_v : w ≠ v := (Finset.mem_erase.mp hw).1
      have hw_V : w ∈ G.verts := (Finset.mem_erase.mp hw).2
      have hw_not_P : w ∉ P := fun hwP ↦ Set.disjoint_left.mp hP_disj_V hwP hw_V
      let f : Fin G.numEdges → Fin G'.numEdges := fun e ↦ finSumFinEquiv (Sum.inl e)
      refine (Finset.card_bij (fun e _ ↦ f e) ?_ ?_ ?_).symm
      · intro e he
        rw [EmbeddedSurfaceGraph.mem_incEdges_iff] at he ⊢
        change Sum.elim truncEdge arcs (finSumFinEquiv.symm (finSumFinEquiv (Sum.inl e))) 0 = w ∨
          Sum.elim truncEdge arcs (finSumFinEquiv.symm (finSumFinEquiv (Sum.inl e))) 1 = w
        simp only [Equiv.symm_apply_apply, Sum.elim_inl, truncEdge]
        split_ifs with hev
        · right; simp only [ContinuousMap.comp_apply, htail_1]
          have hw_rng : w ∈ range (G.orientFrom v e) := by
            rw [G.range_orientFrom]
            rcases he with h0 | h1
            · exact ⟨0, h0⟩
            · exact ⟨1, h1⟩
          obtain ⟨t, ht⟩ := hw_rng
          have ht0 : t ≠ 0 := fun h0 ↦ hw_ne_v (ht.symm.trans (h0 ▸ G.orientFrom_zero hev))
          have ht1 : t = 1 := by
            by_contra h1
            obtain ⟨s, hs, hse⟩ := G.orientFrom_mem_Ioo_iff v e
              ⟨lt_of_le_of_ne t.property.1 (Ne.symm ht0), lt_of_le_of_ne t.property.2 h1⟩
            exact G.edge_open_disjoint_verts e s hs (hse.symm.trans ht ▸ hw_V)
          exact ht1 ▸ ht
        · exact he
      · intro e₁ _ e₂ _ hfeq; exact Sum.inl.inj (finSumFinEquiv.injective hfeq)
      · intro i hi
        rw [EmbeddedSurfaceGraph.mem_incEdges_iff] at hi
        change Sum.elim truncEdge arcs (finSumFinEquiv.symm i) 0 = w ∨
          Sum.elim truncEdge arcs (finSumFinEquiv.symm i) 1 = w at hi
        cases h : finSumFinEquiv.symm i with
        | inl e =>
          rw [h] at hi; simp only [Sum.elim_inl, truncEdge] at hi
          refine ⟨e, ?_, by simp only [f, ← h, Equiv.apply_symm_apply]⟩
          rw [EmbeddedSurfaceGraph.mem_incEdges_iff]
          split_ifs at hi with hev
          · simp only [ContinuousMap.comp_apply, htail_0, htail_1] at hi
            have h1 : G.orientFrom v e 1 = w :=
              hi.resolve_left (fun h0 ↦ hw_not_P (h0 ▸ Finset.mem_image.mpr
                ⟨⟨e, hev⟩, Finset.mem_univ _, rfl⟩))
            have hw_rng : w ∈ range (G.edge e) := by
              rw [← G.range_orientFrom v e]; exact ⟨1, h1⟩
            obtain ⟨s, hs⟩ := hw_rng
            by_cases hs0 : s = 0
            · exact Or.inl (hs0 ▸ hs)
            · by_cases hs1 : s = 1
              · exact Or.inr (hs1 ▸ hs)
              · exfalso
                exact G.edge_open_disjoint_verts e s
                  ⟨lt_of_le_of_ne s.property.1 (Ne.symm hs0), lt_of_le_of_ne s.property.2 hs1⟩
                      (hs ▸ hw_V)
          · exact hi
        | inr j =>
          rw [h] at hi; simp only [Sum.elim_inr] at hi
          rcases hi with h0 | h1
          · exact (hw_not_P (h0 ▸ harcs_0 j ▸ (vert j).property)).elim
          · exact (hw_not_P (h1 ▸ harcs_1 j ▸ (vert _).property)).elim
    have hdeg_new : ∀ w ∈ P, (G'.incEdges w).card = 3 := by
      intro w hwP
      obtain ⟨e_w, -, rfl⟩ := Finset.mem_image.mp hwP
      let k : Fin P.card := vert.symm ⟨pPt e_w, hwP⟩
      have hk_val : (vert k).val = pPt e_w := congrArg Subtype.val (vert.apply_symm_apply _)
      let kPrev : Fin P.card := ⟨(k.val + P.card - 1) % P.card, Nat.mod_lt _ (by omega)⟩
      have hkPrev_next :
          (⟨(kPrev.val + 1) % P.card, Nat.mod_lt _ (by omega)⟩ : Fin P.card) = k := by
        apply Fin.ext; dsimp only [kPrev]
        have hklt : k.val < P.card := k.isLt
        by_cases hk0 : k.val = 0
        · rw [hk0, zero_add]
          rw [Nat.mod_eq_of_lt (show P.card - 1 < P.card by omega)]
          rw [Nat.sub_add_cancel (by omega), Nat.mod_self]
        · have hsub : k.val + P.card - 1 = (k.val - 1) + P.card := by omega
          rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt (show k.val - 1 < P.card by omega),
            Nat.sub_add_cancel (by omega), Nat.mod_eq_of_lt hklt]
      have hk_ne_prev : k ≠ kPrev := by
        intro h; have hv' := congrArg Fin.val h
        dsimp only [kPrev] at hv'
        have hklt : k.val < P.card := k.isLt
        by_cases hk0 : k.val = 0
        · rw [hk0, zero_add, Nat.mod_eq_of_lt (by omega)] at hv'; omega
        · have hsub : k.val + P.card - 1 = (k.val - 1) + P.card := by omega
          rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hv'; omega
      let iE : Fin G'.numEdges := finSumFinEquiv (Sum.inl e_w.val)
      let iOut : Fin G'.numEdges := finSumFinEquiv (Sum.inr k)
      let iIn : Fin G'.numEdges := finSumFinEquiv (Sum.inr kPrev)
      have heq_set : G'.incEdges (pPt e_w) = {iE, iOut, iIn} := by
        ext i; rw [EmbeddedSurfaceGraph.mem_incEdges_iff, Finset.mem_insert, Finset.mem_insert,
          Finset.mem_singleton]
        constructor
        · intro hi
          change Sum.elim truncEdge arcs (finSumFinEquiv.symm i) 0 = pPt e_w ∨
            Sum.elim truncEdge arcs (finSumFinEquiv.symm i) 1 = pPt e_w at hi
          cases h : finSumFinEquiv.symm i with
          | inl e =>
            rw [h] at hi; simp only [Sum.elim_inl, truncEdge] at hi
            split_ifs at hi with hev
            · simp only [ContinuousMap.comp_apply, htail_0, htail_1] at hi
              rcases hi with h0 | h1
              · have he_eq : (⟨e, hev⟩ : G.incEdges v) = e_w := hpPt_inj h0
                left; dsimp only [iE]; rw [← congrArg Subtype.val he_eq]
                exact (Equiv.symm_apply_eq _).mp h
              · exact (hpPt_notV e_w (h1 ▸ (Finset.mem_erase.mp
                  (G.orientFrom_one_mem_erase hev)).2)).elim
            · rcases hi with h0 | h1
              · exact (hpPt_notV e_w (h0 ▸ (G.edge_endpoints e).1)).elim
              · exact (hpPt_notV e_w (h1 ▸ (G.edge_endpoints e).2)).elim
          | inr j =>
            rw [h] at hi; simp only [Sum.elim_inr] at hi
            rcases hi with h0 | h1
            · have hj : j = k := vert.injective (Subtype.ext ((harcs_0 j).symm.trans
                (h0.trans hk_val.symm)))
              right; left; dsimp only [iOut]; rw [← hj]; exact (Equiv.symm_apply_eq _).mp h
            · have hnext :
                  (⟨(j.val + 1) % P.card, Nat.mod_lt _ (by omega)⟩ : Fin P.card) = k :=
                vert.injective (Subtype.ext ((harcs_1 j).symm.trans (h1.trans hk_val.symm)))
              have hj : j = kPrev := by
                apply Fin.ext
                have hv' : (j.val + 1) % P.card = k.val := congrArg Fin.val hnext
                dsimp only [kPrev]
                have hjlt : j.val < P.card := j.isLt
                by_cases hj_last : j.val + 1 = P.card
                · rw [hj_last, Nat.mod_self] at hv'
                  rw [← hv', zero_add, Nat.mod_eq_of_lt (show P.card - 1 < P.card by omega)]
                  omega
                · rw [Nat.mod_eq_of_lt (show j.val + 1 < P.card by omega)] at hv'
                  have hsub : k.val + P.card - 1 = j.val + P.card := by omega
                  rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt hjlt]
              right; right; dsimp only [iIn]; rw [← hj]; exact (Equiv.symm_apply_eq _).mp h
        · rintro (rfl | rfl | rfl)
          · left
            change Sum.elim truncEdge arcs (finSumFinEquiv.symm (finSumFinEquiv
                (Sum.inl e_w.val))) 0
              = pPt e_w
            simp only [Equiv.symm_apply_apply, Sum.elim_inl, truncEdge, e_w.property, ↓reduceDIte,
              ContinuousMap.comp_apply, htail_0]
            rfl
          · left
            change Sum.elim truncEdge arcs (finSumFinEquiv.symm (finSumFinEquiv (Sum.inr k))) 0
              = pPt e_w
            simp only [Equiv.symm_apply_apply, Sum.elim_inr]
            exact (harcs_0 k).trans hk_val
          · right
            change Sum.elim truncEdge arcs (finSumFinEquiv.symm (finSumFinEquiv (Sum.inr kPrev))) 1
              = pPt e_w
            simp only [Equiv.symm_apply_apply, Sum.elim_inr]
            exact (harcs_1 kPrev).trans (by rw [hkPrev_next, hk_val])
      rw [heq_set]
      have hne1 : iE ≠ iOut := fun h ↦ Sum.inl_ne_inr (finSumFinEquiv.injective h)
      have hne2 : iE ≠ iIn := fun h ↦ Sum.inl_ne_inr (finSumFinEquiv.injective h)
      have hne3 : iOut ≠ iIn := fun h ↦ hk_ne_prev (Sum.inr.inj (finSumFinEquiv.injective h))
      rw [Finset.card_insert_of_notMem (by simp [hne1, hne2]), Finset.card_pair hne3]
    have hfilt_eq : (G'.verts.filter fun w ↦ 4 ≤ (G'.incEdges w).card) =
        (G.verts.filter fun w ↦ 4 ≤ (G.incEdges w).card).erase v := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_erase]
      constructor
      · rintro ⟨hw', h4⟩
        rcases Finset.mem_union.mp hw' with hVe | hwP
        · rw [hdeg_old w hVe] at h4
          exact ⟨(Finset.mem_erase.mp hVe).1, (Finset.mem_erase.mp hVe).2, h4⟩
        · rw [hdeg_new w hwP] at h4; omega
      · rintro ⟨hw_ne, hwV, h4⟩
        have hVe : w ∈ G.verts.erase v := Finset.mem_erase.mpr ⟨hw_ne, hwV⟩
        exact ⟨Finset.mem_union_left _ hVe, by rw [hdeg_old w hVe]; exact h4⟩
    rw [hfilt_eq]
    exact Finset.card_erase_lt_of_mem (Finset.mem_filter.mpr ⟨hv, hd⟩)

/-- **Cubic surface graph theorem**: every compact Hausdorff 2-manifold `S` admits a finite atlas
`φ : Fin N → ℂ → S` and an embedded surface graph `G : EmbeddedSurfaceGraph S` satisfying
`CycleCover`, `FaceInDisks φ`, `ChartEscape φ`, and `2 ≤ (G.incEdges v).card ≤ 3` for every
vertex `v ∈ G.verts`. -/
theorem exists_cubic_surfaceGraph
    {S E : Type*} [TopologicalSpace S] [T2Space S] [CompactSpace S] [DecidableEq S]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E S]
    (hE : Module.finrank ℝ E = 2) :
    ∃ (N : ℕ) (φ : Fin N → ℂ → S) (G : EmbeddedSurfaceGraph S),
      (∀ i, IsOpenEmbedding (φ i)) ∧
      (⋃ i, φ i '' ball (0 : ℂ) 1 = univ) ∧
      G.CycleCover ∧ G.FaceInDisks φ ∧ G.ChartEscape φ ∧
      ∀ v ∈ G.verts, 2 ≤ (G.incEdges v).card ∧ (G.incEdges v).card ≤ 3 := by
  classical
  obtain ⟨N, φ, G₀, hφ_open, hφ_cov, hcc₀, hfid₀, hesc₀⟩ :=
    exists_enhanced_surfaceGraph (S := S) hE
  have hind : ∀ k : ℕ, ∀ G : EmbeddedSurfaceGraph S,
      G.CycleCover → G.FaceInDisks φ → G.ChartEscape φ →
      (G.verts.filter fun w ↦ 4 ≤ (G.incEdges w).card).card = k →
      ∃ G' : EmbeddedSurfaceGraph S,
        G'.CycleCover ∧ G'.FaceInDisks φ ∧ G'.ChartEscape φ ∧
        ∀ v ∈ G'.verts, 2 ≤ (G'.incEdges v).card ∧ (G'.incEdges v).card ≤ 3 := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro G hcc hfid hesc hk
      by_cases hk0 : k = 0
      · subst hk0
        refine ⟨G, hcc, hfid, hesc, fun v hv ↦
          ⟨two_le_card_incEdges_of_cycleCover G hcc hv, ?_⟩⟩
        by_contra hgt; push Not at hgt
        have hmem : v ∈ G.verts.filter fun w ↦ 4 ≤ (G.incEdges w).card :=
          Finset.mem_filter.mpr ⟨hv, hgt⟩
        have hpos : 0 < (G.verts.filter fun w ↦ 4 ≤ (G.incEdges w).card).card :=
          Finset.card_pos.mpr ⟨v, hmem⟩
        omega
      · have hne : (G.verts.filter fun w ↦ 4 ≤ (G.incEdges w).card).Nonempty :=
          Finset.card_pos.mp (by omega)
        obtain ⟨v, hv_filt⟩ := hne
        obtain ⟨hv, hd⟩ := Finset.mem_filter.mp hv_filt
        obtain ⟨G₁, hcc₁, hfid₁, hesc₁, hlt⟩ :=
          exists_truncate_vertex hφ_open hφ_cov G hcc hfid hesc hv hd
        exact ih _ (hk ▸ hlt) G₁ hcc₁ hfid₁ hesc₁ rfl
  obtain ⟨G, hcc, hfid, hesc, hdeg⟩ := hind _ G₀ hcc₀ hfid₀ hesc₀ rfl
  exact ⟨N, φ, G, hφ_open, hφ_cov, hcc, hfid, hesc, hdeg⟩

end VertexTruncation

end TopologicalSpace
