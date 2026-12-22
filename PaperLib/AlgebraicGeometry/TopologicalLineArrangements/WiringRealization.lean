module

public import PaperLib.AlgebraicGeometry.TopologicalLineArrangements.Crossing
public import PaperLib.AlgebraicGeometry.TopologicalLineArrangements.Incidence
public import PaperLib.AlgebraicGeometry.TopologicalLineArrangements.Pseudoline
public import PaperLib.AlgebraicGeometry.TopologicalLineArrangements.WiringDiagram

/-!
# Projective Crossing Pseudoline Realization of Wiring Diagrams

This module embeds any combinatorial `LineArrangement.WiringDiagram n` as a finite non-pencil
crossing pseudoline arrangement in $\mathbb{P}_{\mathbb{R}}(\mathbb{R}^3)$ via compactly-supported
projective shear homeomorphisms, and establishes exact point–line incidence bijections on lines and
vertices.

## Main declarations

- `TopologicalSpace.CrossesAt.congr_nhds`: locality of transverse crossings under agreement on an
  open neighborhood.
- `LineArrangement.infinityLine`, `LineArrangement.WiringDiagram.wireLine`,
  `LineArrangement.WiringDiagram.lineOf`, `LineArrangement.WiringDiagram.arrangement`: projective
  pseudoline family realizing a wiring diagram.
- `LineArrangement.WiringDiagram.finite_arrangement`,
  `LineArrangement.WiringDiagram.isCrossingPseudolineArrangement`,
  `LineArrangement.WiringDiagram.not_isPencil_arrangement`: finiteness, transverse crossing
  pseudoline property, and non-pencil property of `W.arrangement`.
- `LineArrangement.WiringDiagram.lineEquiv`, `LineArrangement.WiringDiagram.VertexIndex`,
  `LineArrangement.WiringDiagram.vertexPt`, `LineArrangement.WiringDiagram.vertexEquiv`,
  `LineArrangement.WiringDiagram.mem_vertexEquiv_iff`: canonical line and vertex bijections with
  complete incidence characterization.
- `LineArrangement.isCrossingPseudolineArrangement_triangleWiringDiagram`: concrete `3`-pseudoline
  non-vacuity witness.

## References

* Lamar Chidiac, Winfried Hochstättler, *Independent Hyperplanes in Oriented Paving Matroids*,
  arXiv:2101.12290 (2021) (source licensed under CC BY 4.0).
-/

public section

open Set Topology
open scoped LinearAlgebra.Projectivization

namespace TopologicalSpace

section CrossesAtLocality

private noncomputable def openIntervalHomeoReal (r : ℝ) (hr : 0 < r) :
    {t : ℝ // |t| < r} ≃ₜ ℝ where
  toFun t := t.val / (r - |t.val|)
  invFun y := ⟨r * y / (1 + |y|), by
    have hden : 0 < 1 + |y| := by positivity
    rw [abs_div, abs_mul, abs_of_pos hr, abs_of_pos hden, div_lt_iff₀ hden]
    nlinarith [abs_nonneg y]⟩
  left_inv t := Subtype.ext (by
    dsimp only
    have hsub : 0 < r - |t.val| := sub_pos.mpr t.property
    have hden : 0 < 1 + |t.val / (r - |t.val|)| := by positivity
    rw [abs_div, abs_of_pos hsub]
    field_simp [hsub.ne', hden.ne']
    ring)
  right_inv y := by
    dsimp only
    have hden : 0 < 1 + |y| := by positivity
    have hsub : r - |r * y / (1 + |y|)| = r / (1 + |y|) := by
      rw [abs_div, abs_mul, abs_of_pos hr, abs_of_pos hden]
      field_simp [hden.ne']
      ring
    rw [hsub]
    field_simp [hr.ne', hden.ne']
  continuous_toFun := by
    refine continuous_subtypeVal.div ?_ fun t ↦ (sub_pos.mpr t.property).ne'
    exact continuous_const.sub (continuous_abs.comp continuous_subtypeVal)
  continuous_invFun := by
    refine Continuous.subtype_mk ?_ _
    refine (continuous_const.mul continuous_id).div ?_ fun y ↦ by positivity
    exact continuous_const.add continuous_abs

private lemma openIntervalHomeoReal_eq_zero_iff {r : ℝ} (hr : 0 < r)
    (t : {t : ℝ // |t| < r}) :
    openIntervalHomeoReal r hr t = 0 ↔ t.val = 0 := by
  change t.val / (r - |t.val|) = 0 ↔ t.val = 0
  rw [div_eq_zero_iff]
  exact ⟨fun h ↦ h.resolve_right (sub_pos.mpr t.property).ne', fun h ↦ Or.inl h⟩

private noncomputable def openBoxHomeoPlane (r : ℝ) (hr : 0 < r) :
    {v : Fin 2 → ℝ // ∀ i, |v i| < r} ≃ₜ (Fin 2 → ℝ) where
  toFun v i := openIntervalHomeoReal r hr ⟨v.val i, v.property i⟩
  invFun y := ⟨fun i ↦ ((openIntervalHomeoReal r hr).symm (y i)).val,
    fun i ↦ ((openIntervalHomeoReal r hr).symm (y i)).property⟩
  left_inv v := Subtype.ext (funext fun i ↦
    congrArg Subtype.val ((openIntervalHomeoReal r hr).left_inv ⟨v.val i, v.property i⟩))
  right_inv y := funext fun i ↦ (openIntervalHomeoReal r hr).right_inv (y i)
  continuous_toFun := continuous_pi fun i ↦
    (openIntervalHomeoReal r hr).continuous.comp
      (((continuous_apply i).comp
        (continuous_subtypeVal (p := fun v : Fin 2 → ℝ ↦ ∀ j, |v j| < r))).subtype_mk
        fun v ↦ v.property i)
  continuous_invFun := Continuous.subtype_mk (continuous_pi fun i ↦
    continuous_subtypeVal.comp
      ((openIntervalHomeoReal r hr).symm.continuous.comp (continuous_apply i))) _

/-- Locality of transverse crossings: if `M₁` and `M₂` cross transversely at `p`, and `L₁, L₂`
agree with `M₁, M₂` on an open neighborhood `W` of `p`, then `L₁` and `L₂` cross transversely
at `p`. -/
theorem CrossesAt.congr_nhds {X : Type*} [TopologicalSpace X]
    {M₁ M₂ L₁ L₂ : Set X} {p : X} (hM : CrossesAt M₁ M₂ p)
    {W : Set X} (hW : IsOpen W) (hpW : p ∈ W)
    (h₁ : ∀ q ∈ W, q ∈ L₁ ↔ q ∈ M₁) (h₂ : ∀ q ∈ W, q ∈ L₂ ↔ q ∈ M₂) :
    CrossesAt L₁ L₂ p := by
  rw [crossesAt_iff] at hM ⊢
  obtain ⟨U, hU, hpU, φ, hφ0, hM₁, hM₂⟩ := hM
  let V₀ : Set ↥U := {u : ↥U | u.val ∈ W}
  have himg_open : IsOpen (φ '' V₀) := φ.isOpen_image.mpr (hW.preimage continuous_subtypeVal)
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp himg_open 0 ⟨⟨p, hpU⟩, hpW, hφ0⟩
  let B : Set (Fin 2 → ℝ) := {v : Fin 2 → ℝ | ∀ i, |v i| < r}
  have hB_eq : B = Metric.ball (0 : Fin 2 → ℝ) r := by
    ext v
    rw [Metric.mem_ball, dist_pi_lt_iff hr]
    simp [B]
  let Usub : Set ↥U := φ ⁻¹' B
  have hUsub_open : IsOpen Usub := (hB_eq ▸ Metric.isOpen_ball).preimage φ.continuous
  let U' : Set X := Subtype.val '' Usub
  have hU'_open : IsOpen U' := hU.isOpenMap_subtypeVal Usub hUsub_open
  have hpU' : p ∈ U' := ⟨⟨p, hpU⟩, by simp [Usub, B, hφ0, hr], rfl⟩
  have hU'_sub_U : U' ⊆ U := fun _ ⟨u, _, hux⟩ ↦ hux ▸ u.property
  have hU'_sub_W : U' ⊆ W := by
    rintro _ ⟨u, huB, rfl⟩
    have hu_ball : φ u ∈ Metric.ball (0 : Fin 2 → ℝ) r := hB_eq ▸ (show φ u ∈ B from huB)
    obtain ⟨u', hu'W, hφeq⟩ := hball hu_ball
    have hu_eq : u' = u := φ.injective hφeq
    exact hu_eq ▸ hu'W
  have hψ₁_mem : ∀ q : ↥U', φ ⟨q.val, hU'_sub_U q.property⟩ ∈ B := fun q ↦ by
    obtain ⟨u, huB, hux⟩ := q.property
    exact (show (⟨q.val, hU'_sub_U q.property⟩ : ↥U) = u from Subtype.ext hux.symm) ▸ huB
  have hψ₁_inv : ∀ v : ↥B, (φ.symm v.val).val ∈ U' := fun v ↦
    ⟨φ.symm v.val, by simp [Usub, v.property], rfl⟩
  let ψ₁ : ↥U' ≃ₜ ↥B :=
    { toFun := fun q ↦ ⟨φ ⟨q.val, hU'_sub_U q.property⟩, hψ₁_mem q⟩
      invFun := fun v ↦ ⟨(φ.symm v.val).val, hψ₁_inv v⟩
      left_inv := fun q ↦ Subtype.ext (by simp)
      right_inv := fun v ↦ Subtype.ext (by simp)
      continuous_toFun := (φ.continuous.comp
        ((continuous_subtypeVal (p := (· ∈ U'))).subtype_mk
          fun q ↦ hU'_sub_U q.property)).subtype_mk hψ₁_mem
      continuous_invFun := (continuous_subtypeVal.comp
        (φ.symm.continuous.comp
          (continuous_subtypeVal (p := (· ∈ B))))).subtype_mk hψ₁_inv }
  let ψ : ↥U' ≃ₜ (Fin 2 → ℝ) := ψ₁.trans (openBoxHomeoPlane r hr)
  refine ⟨U', hU'_open, hpU', ψ, ?_, ?_, ?_⟩
  · ext i
    have hp0 : (φ ⟨p, hpU⟩) i = 0 := congrFun hφ0 i
    exact (openIntervalHomeoReal_eq_zero_iff hr _).mpr hp0
  · intro q
    rw [h₁ q.val (hU'_sub_W q.property), hM₁ ⟨q.val, hU'_sub_U q.property⟩]
    exact (openIntervalHomeoReal_eq_zero_iff hr ⟨(φ ⟨q.val, hU'_sub_U q.property⟩) 1, _⟩).symm
  · intro q
    rw [h₂ q.val (hU'_sub_W q.property), hM₂ ⟨q.val, hU'_sub_U q.property⟩]
    exact (openIntervalHomeoReal_eq_zero_iff hr ⟨(φ ⟨q.val, hU'_sub_U q.property⟩) 0, _⟩).symm

end CrossesAtLocality

end TopologicalSpace

namespace LineArrangement

section CompactSupportShear

private noncomputable def shearVec (δ : ℝ → ℝ) (v : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![v 0, v 1 + v 2 * δ (v 0 / v 2), v 2]

private lemma shearVec_neg_comp (δ : ℝ → ℝ) (v : Fin 3 → ℝ) :
    shearVec (-δ) (shearVec δ v) = v := by
  ext i
  fin_cases i <;> simp [shearVec]

private lemma shearVec_ne_zero (δ : ℝ → ℝ) {v : Fin 3 → ℝ} (hv : v ≠ 0) :
    shearVec δ v ≠ 0 := by
  intro h0
  apply hv
  have h := congrArg (shearVec (-δ)) h0
  rw [shearVec_neg_comp] at h
  have hz : shearVec (-δ) 0 = 0 := by ext i; fin_cases i <;> simp [shearVec]
  exact h.trans hz

private lemma shearVec_smul (δ : ℝ → ℝ) (a : ℝˣ) (v : Fin 3 → ℝ) :
    shearVec δ ((a : ℝ) • v) = (a : ℝ) • shearVec δ v := by
  ext i
  fin_cases i
  · simp [shearVec]
  · change (a : ℝ) * v 1 + (a : ℝ) * v 2 * δ ((a : ℝ) * v 0 / ((a : ℝ) * v 2)) =
      (a : ℝ) * (v 1 + v 2 * δ (v 0 / v 2))
    rw [mul_div_mul_left (v 0) (v 2) a.ne_zero]
    ring
  · simp [shearVec]

private lemma continuous_shearVec {δ : ℝ → ℝ} (hcont : Continuous δ)
    (hbdd : ∃ B : ℝ, ∀ t : ℝ, |δ t| ≤ B) :
    Continuous (shearVec δ) := by
  obtain ⟨B, hB⟩ := hbdd
  refine continuous_pi fun i ↦ ?_
  fin_cases i
  · exact continuous_apply 0
  · refine (continuous_apply 1).add (continuous_iff_continuousAt.mpr fun v ↦ ?_)
    by_cases hv2 : v 2 = 0
    · rw [Metric.continuousAt_iff]
      intro ε hε
      have hBpos : 0 < max B 1 := lt_of_lt_of_le zero_lt_one (le_max_right B 1)
      refine ⟨ε / max B 1, div_pos hε hBpos, fun w hw ↦ ?_⟩
      have hw2 : |w 2| < ε / max B 1 := by
        have hd := dist_le_pi_dist w v 2
        rw [Real.dist_eq, hv2, sub_zero] at hd
        exact lt_of_le_of_lt hd hw
      simp only [hv2, zero_mul, Real.dist_eq, sub_zero, abs_mul]
      have hδle : |δ (w 0 / w 2)| ≤ max B 1 := (hB _).trans (le_max_left B 1)
      calc |w 2| * |δ (w 0 / w 2)|
          ≤ |w 2| * max B 1 := mul_le_mul_of_nonneg_left hδle (abs_nonneg _)
        _ < (ε / max B 1) * max B 1 := mul_lt_mul_of_pos_right hw2 hBpos
        _ = ε := div_mul_cancel₀ ε hBpos.ne'
    · exact (continuous_apply 2).continuousAt.mul
        (hcont.continuousAt.comp
          ((continuous_apply 0).continuousAt.div (continuous_apply 2).continuousAt hv2))
  · exact continuous_apply 2

private noncomputable def shearMap (δ : ℝ → ℝ) (p : ℙ ℝ (Fin 3 → ℝ)) : ℙ ℝ (Fin 3 → ℝ) :=
  Projectivization.mk ℝ (shearVec δ p.rep) (shearVec_ne_zero δ p.rep_ne_zero)

private lemma shearMap_mk (δ : ℝ → ℝ) {v : Fin 3 → ℝ} (hv : v ≠ 0) :
    shearMap δ (Projectivization.mk ℝ v hv) =
      Projectivization.mk ℝ (shearVec δ v) (shearVec_ne_zero δ hv) := by
  dsimp only [shearMap]
  have hmk : Projectivization.mk ℝ (Projectivization.mk ℝ v hv).rep
      (Projectivization.mk ℝ v hv).rep_ne_zero = Projectivization.mk ℝ v hv :=
    Projectivization.mk_rep _
  obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff ℝ _ _ _ hv).mp hmk
  rw [Projectivization.mk_eq_mk_iff]
  exact ⟨a, (congrArg (shearVec δ) ha.symm).trans (shearVec_smul δ a _) |>.symm⟩

private lemma continuous_shearMap {δ : ℝ → ℝ} (hcont : Continuous δ)
    (hbdd : ∃ B : ℝ, ∀ t : ℝ, |δ t| ≤ B) :
    Continuous (shearMap δ) := by
  rw [Projectivization.isQuotientMap_mk'.continuous_iff]
  have hcomp : shearMap δ ∘ Projectivization.mk' ℝ =
      fun v : {v : Fin 3 → ℝ // v ≠ 0} ↦
        Projectivization.mk ℝ (shearVec δ v.val) (shearVec_ne_zero δ v.property) := by
    ext v
    rw [Function.comp_apply, Projectivization.mk'_eq_mk, shearMap_mk]
  rw [hcomp]
  exact Projectivization.continuous_mk
    ((continuous_shearVec hcont hbdd).comp continuous_subtypeVal)
    (fun v ↦ shearVec_ne_zero δ v.property)

private noncomputable def shearHomeomorph {δ : ℝ → ℝ} (hcont : Continuous δ)
    (hbdd : ∃ B : ℝ, ∀ t : ℝ, |δ t| ≤ B) :
    ℙ ℝ (Fin 3 → ℝ) ≃ₜ ℙ ℝ (Fin 3 → ℝ) where
  toFun := shearMap δ
  invFun := shearMap (-δ)
  left_inv p := by
    induction p using Projectivization.ind with | h v hv =>
    rw [shearMap_mk, shearMap_mk]
    congr 1
    exact shearVec_neg_comp δ v
  right_inv p := by
    induction p using Projectivization.ind with | h v hv =>
    rw [shearMap_mk, shearMap_mk]
    congr 1
    simpa using shearVec_neg_comp (-δ) v
  continuous_toFun := continuous_shearMap hcont hbdd
  continuous_invFun := continuous_shearMap hcont.neg
    (let ⟨B, hB⟩ := hbdd; ⟨B, fun t ↦ by simpa using hB t⟩)

end CompactSupportShear

section ProjectiveRealization

private noncomputable def lineDualPt (m b : ℝ) : ℙ ℝ (Fin 3 → ℝ) :=
  Projectivization.mk ℝ ![-m, 1, -b] (fun h ↦ by
    have h1 := congrFun h 1; norm_num at h1)

private noncomputable def affineStraightLine (m b : ℝ) : Set (ℙ ℝ (Fin 3 → ℝ)) :=
  Projectivization.orthogonalLine (lineDualPt m b)

private lemma mem_affineStraightLine_mk {m b : ℝ} {v : Fin 3 → ℝ} (hv : v ≠ 0) :
    Projectivization.mk ℝ v hv ∈ affineStraightLine m b ↔ v 1 = m * v 0 + b * v 2 := by
  rw [affineStraightLine, Projectivization.mem_orthogonalLine_iff, lineDualPt,
    Projectivization.orthogonal_mk, dotProduct, Fin.sum_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  constructor <;> intro h <;> linarith

private lemma smul_vec3_eq {a x y z : ℝ} {v : Fin 3 → ℝ} (ha : a • ![x, y, z] = v) :
    a * x = v 0 ∧ a * y = v 1 ∧ a * z = v 2 :=
  ⟨by simpa using congrFun ha 0,
    by simpa using congrFun ha 1,
    by simpa using congrFun ha 2⟩

private lemma smul_vec3_eq_vec3 {a x₁ y₁ z₁ x₂ y₂ z₂ : ℝ}
    (ha : a • ![x₁, y₁, z₁] = ![x₂, y₂, z₂]) :
    a * x₁ = x₂ ∧ a * y₁ = y₂ ∧ a * z₁ = z₂ := by
  obtain ⟨h0, h1, h2⟩ := smul_vec3_eq ha
  exact ⟨by simpa using h0, by simpa using h1, by simpa using h2⟩

private lemma lineDualPt_ne_of_ne {m₁ b₁ m₂ b₂ : ℝ} (hne : m₁ ≠ m₂ ∨ b₁ ≠ b₂) :
    lineDualPt m₁ b₁ ≠ lineDualPt m₂ b₂ := by
  intro heq
  obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff' ℝ _ _ _ _).mp heq
  obtain ⟨h0, h1, h2⟩ := smul_vec3_eq_vec3 ha
  rw [mul_one] at h1
  rw [h1, one_mul] at h0 h2
  rcases hne with hm | hb
  · exact hm (by linarith)
  · exact hb (by linarith)

/-- The projective line at infinity $\{[x : y : 0]\}$ in $\mathbb{P}_{\mathbb{R}}(\mathbb{R}^3)$. -/
noncomputable def infinityLine : Set (ℙ ℝ (Fin 3 → ℝ)) :=
  Projectivization.orthogonalLine (Projectivization.mk ℝ (![0, 0, 1] : Fin 3 → ℝ) (by simp))

private lemma mem_infinityLine_mk {v : Fin 3 → ℝ} (hv : v ≠ 0) :
    Projectivization.mk ℝ v hv ∈ infinityLine ↔ v 2 = 0 := by
  rw [infinityLine, Projectivization.mem_orthogonalLine_iff, Projectivization.orthogonal_mk,
    dotProduct, Fin.sum_univ_three]
  simp

private noncomputable def infVertexPt (s : ℤ) : ℙ ℝ (Fin 3 → ℝ) :=
  Projectivization.mk ℝ ![1, (s : ℝ), 0] (fun h ↦ one_ne_zero (congrFun h 0))

private lemma infVertexPt_mem_infinityLine (s : ℤ) : infVertexPt s ∈ infinityLine :=
  (mem_infinityLine_mk _).mpr rfl

private noncomputable def affinePt (x y : ℝ) : ℙ ℝ (Fin 3 → ℝ) :=
  Projectivization.mk ℝ ![x, y, 1] (fun h ↦ one_ne_zero (congrFun h 2))

private lemma infVertexPt_injective : Function.Injective infVertexPt := by
  intro s₁ s₂ h
  obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff' ℝ _ _ _ _).mp h
  have h0 := congrFun ha 0
  have h1 := congrFun ha 1
  simp only [Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
    mul_one] at h0 h1
  rw [h0, one_mul] at h1
  exact_mod_cast h1.symm

private lemma affinePt_eq_iff {x₁ y₁ x₂ y₂ : ℝ} :
    affinePt x₁ y₁ = affinePt x₂ y₂ ↔ x₁ = x₂ ∧ y₁ = y₂ := by
  refine ⟨fun h ↦ ?_, fun ⟨hx, hy⟩ ↦ by rw [hx, hy]⟩
  obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff' ℝ _ _ _ _).mp h
  obtain ⟨h0, h1, h2⟩ := smul_vec3_eq_vec3 ha
  rw [mul_one] at h2
  rw [h2, one_mul] at h0 h1
  exact ⟨h0.symm, h1.symm⟩

private lemma affinePt_ne_infVertexPt (x y : ℝ) (s : ℤ) :
    affinePt x y ≠ infVertexPt s := by
  intro h
  obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff' ℝ _ _ _ _).mp h
  have h2 := congrFun ha 2
  simp only [Pi.smul_apply, smul_eq_mul, Matrix.cons_val, mul_zero] at h2
  exact one_ne_zero h2.symm

private lemma crossesAt_of_eq_orthogonalLine_on_nhds
    {u₁ u₂ p : ℙ ℝ (Fin 3 → ℝ)} (hu_ne : u₁ ≠ u₂)
    (hp₁ : p ∈ Projectivization.orthogonalLine u₁)
    (hp₂ : p ∈ Projectivization.orthogonalLine u₂)
    {L₁ L₂ U : Set (ℙ ℝ (Fin 3 → ℝ))} (hU : IsOpen U) (hpU : p ∈ U)
    (h₁ : ∀ q ∈ U, q ∈ L₁ ↔ q ∈ Projectivization.orthogonalLine u₁)
    (h₂ : ∀ q ∈ U, q ∈ L₂ ↔ q ∈ Projectivization.orthogonalLine u₂) :
    TopologicalSpace.CrossesAt L₁ L₂ p := by
  obtain ⟨_, _, hq_uniq⟩ := Projectivization.existsUnique_mem_orthogonalLine_inter hu_ne
  have hcr_mem : Projectivization.cross u₁ u₂ ∈ Projectivization.orthogonalLine u₁ ∧
      Projectivization.cross u₁ u₂ ∈ Projectivization.orthogonalLine u₂ :=
    ⟨Projectivization.mem_orthogonalLine_iff.mpr (Projectivization.cross_orthogonal_left hu_ne),
      Projectivization.mem_orthogonalLine_iff.mpr (Projectivization.cross_orthogonal_right hu_ne)⟩
  have hcross_eq : Projectivization.cross u₁ u₂ = p :=
    (hq_uniq _ hcr_mem).trans (hq_uniq _ ⟨hp₁, hp₂⟩).symm
  exact (hcross_eq ▸ Projectivization.crossesAt_orthogonalLine hu_ne).congr_nhds hU hpU h₁ h₂

namespace WiringDiagram

variable {n : ℕ} (W : WiringDiagram n)

/-- The projective pseudoline in $\mathbb{P}_{\mathbb{R}}(\mathbb{R}^3)$ associated with wire `i`
of `W`. -/
noncomputable def wireLine (i : Fin n) : Set (ℙ ℝ (Fin 3 → ℝ)) :=
  shearHomeomorph (W.continuous_wireDelta i).neg
    (let ⟨B, hB⟩ := W.wireDelta_bdd i; ⟨B, fun t ↦ by simpa using hB t⟩) ⁻¹'
    affineStraightLine (W.slope i : ℝ) (wireOffset n i)

private lemma isPseudoline_wireLine (i : Fin n) :
    TopologicalSpace.IsPseudoline (W.wireLine i) := by
  unfold wireLine
  rw [Homeomorph.isPseudoline_preimage_iff]
  exact Projectivization.isPseudoline_orthogonalLine _

private lemma mem_wireLine_mk (i : Fin n) {v : Fin 3 → ℝ} (hv : v ≠ 0) :
    Projectivization.mk ℝ v hv ∈ W.wireLine i ↔
      v 1 - v 2 * W.wireDelta i (v 0 / v 2) =
        (W.slope i : ℝ) * v 0 + wireOffset n i * v 2 := by
  change shearMap (-W.wireDelta i) (Projectivization.mk ℝ v hv) ∈
    affineStraightLine (W.slope i : ℝ) (wireOffset n i) ↔ _
  rw [shearMap_mk, mem_affineStraightLine_mk]
  simp only [shearVec, Pi.neg_apply, mul_neg, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  constructor <;> intro h <;> linarith

private lemma mem_wireLine_iff_cases (i : Fin n) (p : ℙ ℝ (Fin 3 → ℝ)) :
    p ∈ W.wireLine i ↔
      p = infVertexPt (W.slope i) ∨ ∃ x : ℝ, p = affinePt x (W.wireFun i x) := by
  induction p using Projectivization.ind with | h v hv =>
  rw [W.mem_wireLine_mk i hv]
  constructor
  · intro hmem
    by_cases hv2 : v 2 = 0
    · left
      rw [hv2, zero_mul, sub_zero, mul_zero, add_zero] at hmem
      have hv0 : v 0 ≠ 0 := fun h0 ↦ hv (by
        ext k; fin_cases k
        · exact h0
        · simp [hmem, h0]
        · exact hv2)
      rw [infVertexPt, Projectivization.mk_eq_mk_iff']
      refine ⟨v 0, ?_⟩
      ext k; fin_cases k
      · simp
      · simp [hmem, mul_comm]
      · simp [hv2]
    · right
      refine ⟨v 0 / v 2, ?_⟩
      rw [affinePt, Projectivization.mk_eq_mk_iff']
      refine ⟨v 2, ?_⟩
      ext k; fin_cases k
      · simp [mul_div_cancel₀ _ hv2]
      · change v 2 * W.wireFun i (v 0 / v 2) = v 1
        rw [W.wireFun_eq]
        have hmul : v 2 * ((W.slope i : ℝ) * (v 0 / v 2) + wireOffset n i +
            W.wireDelta i (v 0 / v 2)) =
            (W.slope i : ℝ) * v 0 + wireOffset n i * v 2 +
              v 2 * W.wireDelta i (v 0 / v 2) := by
          field_simp [hv2]
        linarith
      · simp
  · rintro (heq | ⟨x, heq⟩)
    · obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff' ℝ _ _ _ _).mp heq
      obtain ⟨h0, h1, h2⟩ := smul_vec3_eq ha
      rw [mul_one] at h0
      rw [mul_zero] at h2
      rw [← h0, ← h1, ← h2]
      ring
    · obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff' ℝ _ _ _ _).mp heq
      have ha_ne : a ≠ 0 := fun h0 ↦ hv (by rw [← ha, h0, zero_smul])
      obtain ⟨h0, h1, h2⟩ := smul_vec3_eq ha
      rw [mul_one] at h2
      rw [← h0, ← h1, ← h2, mul_div_cancel_left₀ x ha_ne, W.wireFun_eq]
      ring

private noncomputable def eventVertexPt (t : Fin W.numEvents) : ℙ ℝ (Fin 3 → ℝ) :=
  affinePt ((t.val : ℝ) + 1 / 2) (((W.leftIdx t : ℝ) + (W.rightIdx t : ℝ)) / 2)

/-- Indexed family of the `n + 1` projective pseudolines of `W`: `Fin.castSucc i` maps to
`W.wireLine i` and `Fin.last n` maps to `infinityLine`. -/
noncomputable def lineOf : Fin (n + 1) → Set (ℙ ℝ (Fin 3 → ℝ)) :=
  Fin.lastCases infinityLine W.wireLine

@[simp]
lemma lineOf_castSucc (i : Fin n) : W.lineOf i.castSucc = W.wireLine i :=
  Fin.lastCases_castSucc i

@[simp]
lemma lineOf_last : W.lineOf (Fin.last n) = infinityLine :=
  Fin.lastCases_last

private lemma wireLine_ne_infinityLine (i : Fin n) : W.wireLine i ≠ infinityLine := by
  intro hEq
  let q : ℙ ℝ (Fin 3 → ℝ) := Projectivization.mk ℝ (![0, 1, 0] : Fin 3 → ℝ) (by simp)
  have hq_wire : q ∈ W.wireLine i := hEq.symm ▸ (mem_infinityLine_mk _).mpr rfl
  rw [W.mem_wireLine_mk i] at hq_wire
  norm_num at hq_wire

private lemma lineOf_injective : Function.Injective W.lineOf := by
  intro a b hab
  cases a using Fin.lastCases with
  | last =>
    cases b using Fin.lastCases with
    | last => rfl
    | cast j =>
      rw [lineOf_last, lineOf_castSucc] at hab
      exact False.elim (W.wireLine_ne_infinityLine j hab.symm)
  | cast i =>
    cases b using Fin.lastCases with
    | last =>
      rw [lineOf_castSucc, lineOf_last] at hab
      exact False.elim (W.wireLine_ne_infinityLine i hab)
    | cast j =>
      rw [lineOf_castSucc, lineOf_castSucc] at hab
      by_contra hne
      have hp : affinePt (-1) (W.wireFun i (-1)) ∈ W.wireLine j := by
        rw [← hab, W.mem_wireLine_iff_cases]; exact Or.inr ⟨-1, rfl⟩
      rw [W.mem_wireLine_iff_cases] at hp
      rcases hp with hinf | ⟨x, haff⟩
      · exact False.elim (affinePt_ne_infVertexPt _ _ _ hinf)
      · obtain ⟨rfl, hy⟩ := affinePt_eq_iff.mp haff
        rw [W.wireFun_eq_asymp_of_le_neg_one i le_rfl,
          W.wireFun_eq_asymp_of_le_neg_one j le_rfl] at hy
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact (W.asympFun_lt_of_le_neg_one hlt le_rfl).ne hy
        · exact (W.asympFun_lt_of_le_neg_one hgt le_rfl).ne hy.symm

/-- The crossing pseudoline arrangement $\mathcal{A}(W) \subseteq
\mathcal{P}(\mathbb{P}_{\mathbb{R}}(\mathbb{R}^3))$ realized by `W`. -/
noncomputable def arrangement : Set (Set (ℙ ℝ (Fin 3 → ℝ))) :=
  Set.range W.lineOf

/-- The realized arrangement `W.arrangement` is finite. -/
theorem finite_arrangement : W.arrangement.Finite :=
  Set.finite_range W.lineOf

/-- Canonical bijection `Fin (n + 1) ≃ ↥W.arrangement`. -/
noncomputable def lineEquiv : Fin (n + 1) ≃ ↥W.arrangement :=
  Equiv.ofInjective W.lineOf W.lineOf_injective

@[simp]
lemma coe_lineEquiv (a : Fin (n + 1)) : (W.lineEquiv a).val = W.lineOf a := by
  unfold lineEquiv; rfl

private def openInf : Set (ℙ ℝ (Fin 3 → ℝ)) :=
  {p | ((W.numEvents : ℝ) + 1) * |p.rep 2| < |p.rep 0|}

private lemma mem_openInf_mk {v : Fin 3 → ℝ} (hv : v ≠ 0) :
    Projectivization.mk ℝ v hv ∈ W.openInf ↔
      ((W.numEvents : ℝ) + 1) * |v 2| < |v 0| := by
  unfold openInf
  rw [Set.mem_ofPred_eq]
  have hmk : Projectivization.mk ℝ (Projectivization.mk ℝ v hv).rep
      (Projectivization.mk ℝ v hv).rep_ne_zero = Projectivization.mk ℝ v hv :=
    Projectivization.mk_rep _
  obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff ℝ _ _ _ hv).mp hmk
  have h0 : (Projectivization.mk ℝ v hv).rep 0 = (a : ℝ) * v 0 := by
    simpa [Units.smul_def, smul_eq_mul] using congrFun ha.symm 0
  have h2 : (Projectivization.mk ℝ v hv).rep 2 = (a : ℝ) * v 2 := by
    simpa [Units.smul_def, smul_eq_mul] using congrFun ha.symm 2
  rw [h0, h2, abs_mul, abs_mul, mul_left_comm ((W.numEvents : ℝ) + 1) |(a : ℝ)| |v 2|]
  have hapos : 0 < |(a : ℝ)| := abs_pos.mpr a.ne_zero
  exact ⟨fun h ↦ lt_of_mul_lt_mul_left h hapos.le, fun h ↦ mul_lt_mul_of_pos_left h hapos⟩

private lemma isOpen_openInf : IsOpen W.openInf := by
  rw [← Projectivization.isQuotientMap_mk'.isOpen_preimage]
  have hpre : Projectivization.mk' ℝ ⁻¹' W.openInf =
      {v : {v : Fin 3 → ℝ // v ≠ 0} | ((W.numEvents : ℝ) + 1) * |v.val 2| < |v.val 0|} := by
    ext v
    rw [Set.mem_preimage, Projectivization.mk'_eq_mk, W.mem_openInf_mk v.property]
    rfl
  rw [hpre]
  exact isOpen_lt
    (continuous_const.mul (continuous_abs.comp ((continuous_apply 2).comp continuous_subtypeVal)))
    (continuous_abs.comp ((continuous_apply 0).comp continuous_subtypeVal))

private lemma infVertexPt_mem_openInf (s : ℤ) : infVertexPt s ∈ W.openInf := by
  rw [infVertexPt, W.mem_openInf_mk]; simp

private lemma wireLine_eq_straight_on_openInf (i : Fin n) {q : ℙ ℝ (Fin 3 → ℝ)}
    (hq : q ∈ W.openInf) :
    q ∈ W.wireLine i ↔ q ∈ affineStraightLine (W.slope i : ℝ) (wireOffset n i) := by
  induction q using Projectivization.ind with | h v hv =>
  rw [W.mem_openInf_mk hv] at hq
  rw [W.mem_wireLine_mk i hv, mem_affineStraightLine_mk hv]
  have hzero : v 2 * W.wireDelta i (v 0 / v 2) = 0 := by
    by_cases hv2 : v 2 = 0
    · simp [hv2]
    · have hdiv : (W.numEvents : ℝ) + 1 < |v 0 / v 2| := by
        rw [abs_div, lt_div_iff₀ (abs_pos.mpr hv2)]; exact hq
      rcases lt_abs.mp hdiv with hgt | hlt
      · rw [W.wireDelta_eq_zero_of_ge_end i hgt.le, mul_zero]
      · have hle1 : v 0 / v 2 ≤ -1 := by
          linarith [show (0 : ℝ) ≤ (W.numEvents : ℝ) from Nat.cast_nonneg _]
        rw [W.wireDelta_eq_zero_of_le_neg_one i hle1, mul_zero]
  rw [hzero, sub_zero]

private def openEventStrip (t : Fin W.numEvents) : Set (ℙ ℝ (Fin 3 → ℝ)) :=
  {q : ℙ ℝ (Fin 3 → ℝ) | ∃ _hq : q ∈ Projectivization.affineOpen (K := ℝ) (2 : Fin 3),
    (t.val : ℝ) < Projectivization.affineChart (K := ℝ) (2 : Fin 3) q 0 ∧
      Projectivization.affineChart (K := ℝ) (2 : Fin 3) q 0 < (t.val : ℝ) + 1}

private lemma isOpen_openEventStrip (t : Fin W.numEvents) : IsOpen (W.openEventStrip t) := by
  let U₂ := Projectivization.affineOpen (K := ℝ) (2 : Fin 3)
  have hU₂ : IsOpen U₂ := Projectivization.isOpen_affineOpen (K := ℝ) (2 : Fin 3)
  let S : Set ↥U₂ :=
    {u : ↥U₂ | (t.val : ℝ) < Projectivization.affineChart (K := ℝ) (2 : Fin 3) u.val 0 ∧
      Projectivization.affineChart (K := ℝ) (2 : Fin 3) u.val 0 < (t.val : ℝ) + 1}
  have hchart_cont : Continuous fun u : ↥U₂ ↦
      Projectivization.affineChart (K := ℝ) (2 : Fin 3) u.val 0 :=
    (continuous_apply 0).comp
      ((Projectivization.continuousOn_affineChart (K := ℝ) (2 : Fin 3)).comp_continuous
        continuous_subtypeVal fun u ↦ u.property)
  have hS_open : IsOpen S :=
    (isOpen_lt continuous_const hchart_cont).inter (isOpen_lt hchart_cont continuous_const)
  have heq : W.openEventStrip t = Subtype.val '' S := by
    ext q
    simp only [openEventStrip, S, U₂, Set.mem_ofPred_eq, Set.mem_image, Subtype.exists]
    exact ⟨fun ⟨hq, h1, h2⟩ ↦ ⟨q, hq, ⟨h1, h2⟩, rfl⟩,
      fun ⟨_, hq, ⟨h1, h2⟩, hEq⟩ ↦ hEq ▸ ⟨hq, h1, h2⟩⟩
  rw [heq]
  exact hU₂.isOpenMap_subtypeVal S hS_open

private lemma eventVertexPt_mem_openEventStrip (t : Fin W.numEvents) :
    W.eventVertexPt t ∈ W.openEventStrip t := by
  unfold eventVertexPt affinePt openEventStrip
  have haff : Projectivization.mk ℝ
      ![(t.val : ℝ) + 1 / 2, ((W.leftIdx t : ℝ) + (W.rightIdx t : ℝ)) / 2, 1]
      (fun h ↦ one_ne_zero (congrFun h 2)) ∈
      Projectivization.affineOpen (K := ℝ) (2 : Fin 3) := by
    rw [Projectivization.mk_mem_affineOpen_iff]; exact one_ne_zero
  have hsucc : ((2 : Fin 3).succAbove 0 : Fin 3) = 0 := rfl
  refine ⟨haff, ?_, ?_⟩ <;>
    (rw [Projectivization.affineChart_mk]; dsimp only; rw [hsucc];
      simp only [Matrix.cons_val_zero, Matrix.cons_val, div_one]; linarith)

private lemma wireLine_eq_event_straight_on_strip (t : Fin W.numEvents) (i : Fin n) :
    let p_i : ℝ := ((W.permAt t.val i).val : ℝ)
    let p_i' : ℝ := ((W.permAt (t.val + 1) i).val : ℝ)
    let m_i : ℝ := p_i' - p_i
    let b_i : ℝ := p_i - m_i * (t.val : ℝ)
    ∀ q ∈ W.openEventStrip t, q ∈ W.wireLine i ↔ q ∈ affineStraightLine m_i b_i := by
  intro p_i p_i' m_i b_i q ⟨hq_aff, hgt, hlt⟩
  induction q using Projectivization.ind with | h v hv =>
  rw [Projectivization.mk_mem_affineOpen_iff] at hq_aff
  rw [Projectivization.affineChart_mk] at hgt hlt
  dsimp only at hgt hlt
  have hsucc : ((2 : Fin 3).succAbove 0 : Fin 3) = 0 := rfl
  rw [hsucc] at hgt hlt
  let x : ℝ := v 0 / v 2
  have hq_eq : Projectivization.mk ℝ v hv = affinePt x (v 1 / v 2) := by
    rw [affinePt, Projectivization.mk_eq_mk_iff']
    refine ⟨v 2, ?_⟩
    ext k; fin_cases k
    · simp [x, mul_div_cancel₀ _ hq_aff]
    · simp [mul_div_cancel₀ _ hq_aff]
    · simp
  rw [hq_eq, W.mem_wireLine_iff_cases i]
  conv_rhs => rw [affinePt, mem_affineStraightLine_mk]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, mul_one]
  have hw_lin : W.wireFun i x = m_i * x + b_i := by
    rw [W.wireFun_on_event i t hgt.le hlt.le]
    dsimp only [p_i, p_i', m_i, b_i]; ring
  refine ⟨?_, fun hy ↦ Or.inr ⟨x, by rw [hy, hw_lin]⟩⟩
  rintro (hinf | ⟨x', haff⟩)
  · exact False.elim (affinePt_ne_infVertexPt _ _ _ hinf)
  · obtain ⟨rfl, hy⟩ := affinePt_eq_iff.mp haff
    rw [hy, hw_lin]

private lemma wireLine_inter_infinityLine (i : Fin n) :
    W.wireLine i ∩ infinityLine = {infVertexPt (W.slope i)} ∧
      TopologicalSpace.CrossesAt (W.wireLine i) infinityLine (infVertexPt (W.slope i)) := by
  have hinter : W.wireLine i ∩ infinityLine = {infVertexPt (W.slope i)} := by
    ext p
    simp only [Set.mem_inter_iff, Set.mem_singleton_iff]
    refine ⟨?_, fun h ↦ h ▸ ⟨(W.mem_wireLine_iff_cases i _).mpr (Or.inl rfl),
      infVertexPt_mem_infinityLine _⟩⟩
    rintro ⟨hpw, hpinf⟩
    rcases (W.mem_wireLine_iff_cases i p).mp hpw with rfl | ⟨x, rfl⟩
    · rfl
    · rw [affinePt, mem_infinityLine_mk] at hpinf
      exact False.elim (one_ne_zero hpinf)
  refine ⟨hinter, ?_⟩
  let u₁ := lineDualPt (W.slope i : ℝ) (wireOffset n i)
  let u₂ : ℙ ℝ (Fin 3 → ℝ) := Projectivization.mk ℝ (![0, 0, 1] : Fin 3 → ℝ) (by simp)
  have hu_ne : u₁ ≠ u₂ := by
    intro h
    obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff' ℝ _ _ _ _).mp h
    have h1 := congrFun ha 1
    simp only [Pi.smul_apply, smul_eq_mul, Matrix.cons_val_one, Matrix.cons_val_zero,
      mul_zero] at h1
    exact one_ne_zero h1.symm
  refine crossesAt_of_eq_orthogonalLine_on_nhds hu_ne ?_ (infVertexPt_mem_infinityLine _)
    W.isOpen_openInf (W.infVertexPt_mem_openInf _)
    (fun q hq ↦ W.wireLine_eq_straight_on_openInf i hq) (fun _ _ ↦ Iff.rfl)
  change infVertexPt (W.slope i) ∈ affineStraightLine (W.slope i : ℝ) (wireOffset n i)
  rw [infVertexPt, mem_affineStraightLine_mk]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring

private lemma wireLine_inter_parallel {i j : Fin n} (hij : i < j) (hsl : W.slope i = W.slope j) :
    W.wireLine i ∩ W.wireLine j = {infVertexPt (W.slope i)} ∧
      TopologicalSpace.CrossesAt (W.wireLine i) (W.wireLine j) (infVertexPt (W.slope i)) := by
  have hinter : W.wireLine i ∩ W.wireLine j = {infVertexPt (W.slope i)} := by
    ext p
    simp only [Set.mem_inter_iff, Set.mem_singleton_iff]
    refine ⟨?_, fun h ↦ h ▸ ⟨(W.mem_wireLine_iff_cases i _).mpr (Or.inl rfl),
      hsl ▸ (W.mem_wireLine_iff_cases j _).mpr (Or.inl rfl)⟩⟩
    rintro ⟨hpi, hpj⟩
    rcases (W.mem_wireLine_iff_cases i p).mp hpi with rfl | ⟨x, rfl⟩
    · rfl
    · rcases (W.mem_wireLine_iff_cases j _).mp hpj with hinf | ⟨x', haff⟩
      · exact False.elim (affinePt_ne_infVertexPt _ _ _ hinf)
      · obtain ⟨rfl, hy⟩ := affinePt_eq_iff.mp haff
        exact False.elim ((W.wireFun_lt_of_parallel hij hsl x).ne hy)
  refine ⟨hinter, ?_⟩
  have hu_ne := lineDualPt_ne_of_ne
    (m₁ := (W.slope i : ℝ)) (m₂ := (W.slope j : ℝ))
    (Or.inr (wireOffset_strictMono n hij).ne)
  refine crossesAt_of_eq_orthogonalLine_on_nhds hu_ne ?_ ?_
    W.isOpen_openInf (W.infVertexPt_mem_openInf _)
    (fun q hq ↦ W.wireLine_eq_straight_on_openInf i hq)
    (fun q hq ↦ W.wireLine_eq_straight_on_openInf j hq)
  · change infVertexPt (W.slope i) ∈ affineStraightLine (W.slope i : ℝ) (wireOffset n i)
    rw [infVertexPt, mem_affineStraightLine_mk]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
  · change infVertexPt (W.slope i) ∈ affineStraightLine (W.slope j : ℝ) (wireOffset n j)
    rw [infVertexPt, mem_affineStraightLine_mk, ← hsl]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring

private lemma wireLine_inter_crossing {i j : Fin n} (hij : i < j) (hne : W.slope i ≠ W.slope j)
    {t₀ : Fin W.numEvents}
    (huniq : ∀ t : Fin W.numEvents, W.inEvent t i ∧ W.inEvent t j ↔ t = t₀) :
    W.wireLine i ∩ W.wireLine j = {W.eventVertexPt t₀} ∧
      TopologicalSpace.CrossesAt (W.wireLine i) (W.wireLine j) (W.eventVertexPt t₀) := by
  obtain ⟨hi_ev, hj_ev⟩ := (huniq t₀).mpr rfl
  have hinter : W.wireLine i ∩ W.wireLine j = {W.eventVertexPt t₀} := by
    ext p
    simp only [Set.mem_inter_iff, Set.mem_singleton_iff]
    refine ⟨?_, fun h ↦ h ▸
      ⟨(W.mem_wireLine_iff_cases i _).mpr (Or.inr ⟨_, by rw [W.wireFun_event_midpoint hi_ev]; rfl⟩),
       (W.mem_wireLine_iff_cases j _).mpr
         (Or.inr ⟨_, by rw [W.wireFun_event_midpoint hj_ev]; rfl⟩)⟩⟩
    rintro ⟨hpi, hpj⟩
    rcases (W.mem_wireLine_iff_cases i p).mp hpi with rfl | ⟨x, rfl⟩
    · rcases (W.mem_wireLine_iff_cases j _).mp hpj with hinf | ⟨x', haff⟩
      · exact False.elim (hne (infVertexPt_injective hinf))
      · exact False.elim (affinePt_ne_infVertexPt _ _ _ haff.symm)
    · rcases (W.mem_wireLine_iff_cases j _).mp hpj with hinf | ⟨x', haff⟩
      · exact False.elim (affinePt_ne_infVertexPt _ _ _ hinf)
      · obtain ⟨rfl, hy⟩ := affinePt_eq_iff.mp haff
        obtain ⟨hx, hval⟩ := (W.wireFun_eq_iff_of_not_parallel hij hne huniq x).mp hy
        rw [hval, hx]; rfl
  refine ⟨hinter, ?_⟩
  let p_i : ℝ := ((W.permAt t₀.val i).val : ℝ)
  let p_i' : ℝ := ((W.permAt (t₀.val + 1) i).val : ℝ)
  let m_i : ℝ := p_i' - p_i
  let b_i : ℝ := p_i - m_i * (t₀.val : ℝ)
  let p_j : ℝ := ((W.permAt t₀.val j).val : ℝ)
  let p_j' : ℝ := ((W.permAt (t₀.val + 1) j).val : ℝ)
  let m_j : ℝ := p_j' - p_j
  let b_j : ℝ := p_j - m_j * (t₀.val : ℝ)
  have hp_lt : p_i < p_j := by
    dsimp only [p_i, p_j]
    exact_mod_cast W.permAt_lt_before_crossing hij huniq t₀.val le_rfl
  have hpi' : p_i' = (W.leftIdx t₀ : ℝ) + (W.rightIdx t₀ : ℝ) - p_i := by
    dsimp only [p_i', p_i]
    rw [W.permAt_succ_val_of_inEvent hi_ev, Nat.cast_sub (by have := hi_ev.2; omega), Nat.cast_add]
  have hpj' : p_j' = (W.leftIdx t₀ : ℝ) + (W.rightIdx t₀ : ℝ) - p_j := by
    dsimp only [p_j', p_j]
    rw [W.permAt_succ_val_of_inEvent hj_ev, Nat.cast_sub (by have := hj_ev.2; omega), Nat.cast_add]
  have hm_ne : m_i ≠ m_j := by dsimp only [m_i, m_j]; linarith
  refine crossesAt_of_eq_orthogonalLine_on_nhds
    (lineDualPt_ne_of_ne (b₁ := b_i) (b₂ := b_j) (Or.inl hm_ne)) ?_ ?_
    (W.isOpen_openEventStrip t₀) (W.eventVertexPt_mem_openEventStrip t₀)
    (W.wireLine_eq_event_straight_on_strip t₀ i)
    (W.wireLine_eq_event_straight_on_strip t₀ j)
  · change W.eventVertexPt t₀ ∈ affineStraightLine m_i b_i
    rw [eventVertexPt, affinePt, mem_affineStraightLine_mk]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, m_i, b_i, hpi']; ring
  · change W.eventVertexPt t₀ ∈ affineStraightLine m_j b_j
    rw [eventVertexPt, affinePt, mem_affineStraightLine_mk]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, m_j, b_j, hpj']; ring

/-! ### Vertex Enumeration and Point-Line Incidence -/

/-- Parameter type for the vertices of `W.arrangement`: `Sum.inl t` represents affine crossing
event `t : Fin W.numEvents`, while `Sum.inr s` represents the point `[1 : s : 0]` on `infinityLine`
for each realized asymptotic slope `s ∈ Set.range W.slope`. -/
@[expose] def VertexIndex : Type :=
  Fin W.numEvents ⊕ ↥(Set.range W.slope)

/-- Point in $\mathbb{P}_{\mathbb{R}}(\mathbb{R}^3)$ associated with a `VertexIndex` of `W`. -/
noncomputable def vertexPt : W.VertexIndex → ℙ ℝ (Fin 3 → ℝ)
  | Sum.inl t => W.eventVertexPt t
  | Sum.inr s => infVertexPt s.val

private lemma vertexPt_injective : Function.Injective W.vertexPt := by
  rintro (t₁ | s₁) (t₂ | s₂) h
  · obtain ⟨hx, -⟩ := affinePt_eq_iff.mp h
    have hval : (t₁.val : ℝ) = (t₂.val : ℝ) := by linarith
    exact congrArg Sum.inl (Fin.ext (by exact_mod_cast hval))
  · exact False.elim (affinePt_ne_infVertexPt _ _ _ h)
  · exact False.elim (affinePt_ne_infVertexPt _ _ _ h.symm)
  · exact congrArg Sum.inr (Subtype.ext (infVertexPt_injective h))

private lemma pair_inter_and_crossesAt {a b : Fin (n + 1)} (hab : a ≠ b) :
    ∃ v : W.VertexIndex,
      W.lineOf a ∩ W.lineOf b = {W.vertexPt v} ∧
        TopologicalSpace.CrossesAt (W.lineOf a) (W.lineOf b) (W.vertexPt v) := by
  cases a using Fin.lastCases with
  | last =>
    cases b using Fin.lastCases with
    | last => exact False.elim (hab rfl)
    | cast j =>
      rw [lineOf_last, lineOf_castSucc, Set.inter_comm]
      obtain ⟨hinter, hcr⟩ := W.wireLine_inter_infinityLine j
      exact ⟨Sum.inr ⟨W.slope j, ⟨j, rfl⟩⟩, hinter, hcr.symm⟩
  | cast i =>
    cases b using Fin.lastCases with
    | last =>
      rw [lineOf_castSucc, lineOf_last]
      exact ⟨Sum.inr ⟨W.slope i, ⟨i, rfl⟩⟩, W.wireLine_inter_infinityLine i⟩
    | cast j =>
      rw [lineOf_castSucc, lineOf_castSucc]
      have hij_ne : i ≠ j := fun h ↦ hab (congrArg Fin.castSucc h)
      rcases lt_or_gt_of_ne hij_ne with hij | hji
      · by_cases hsl : W.slope i = W.slope j
        · exact ⟨Sum.inr ⟨W.slope i, ⟨i, rfl⟩⟩, W.wireLine_inter_parallel hij hsl⟩
        · obtain ⟨t₀, ht₀, huniq⟩ := W.existsUnique_crossing i j hsl
          exact ⟨Sum.inl t₀, W.wireLine_inter_crossing hij hsl
            (fun t ↦ ⟨fun h ↦ huniq t h, fun h ↦ h ▸ ht₀⟩)⟩
      · rw [Set.inter_comm]
        by_cases hsl : W.slope j = W.slope i
        · obtain ⟨hinter, hcr⟩ := W.wireLine_inter_parallel hji hsl
          exact ⟨Sum.inr ⟨W.slope j, ⟨j, rfl⟩⟩, hinter, hcr.symm⟩
        · obtain ⟨t₀, ht₀, huniq⟩ := W.existsUnique_crossing j i hsl
          obtain ⟨hinter, hcr⟩ := W.wireLine_inter_crossing hji hsl
            (fun t ↦ ⟨fun h ↦ huniq t h, fun h ↦ h ▸ ht₀⟩)
          exact ⟨Sum.inl t₀, hinter, hcr.symm⟩

/-- Every projective wiring diagram realizes a crossing pseudoline arrangement in
$\mathbb{P}_{\mathbb{R}}(\mathbb{R}^3)$. -/
theorem isCrossingPseudolineArrangement :
    TopologicalSpace.IsCrossingPseudolineArrangement W.arrangement := by
  rw [TopologicalSpace.isCrossingPseudolineArrangement_def,
    TopologicalSpace.isTopologicalLineArrangement_iff]
  refine ⟨⟨Homeomorph.refl _⟩, ⟨?_, ?_⟩, ?_⟩
  · rintro _ ⟨a, rfl⟩
    cases a using Fin.lastCases with
    | last => rw [lineOf_last]; exact Projectivization.isPseudoline_orthogonalLine _
    | cast i => rw [lineOf_castSucc]; exact W.isPseudoline_wireLine i
  · rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ hne
    obtain ⟨v, hinter, -⟩ := W.pair_inter_and_crossesAt (fun h ↦ hne (congrArg W.lineOf h))
    have hp : W.vertexPt v ∈ W.lineOf a ∩ W.lineOf b := hinter.symm ▸ Set.mem_singleton _
    exact ⟨W.vertexPt v, hp, fun q hq ↦ Set.mem_singleton_iff.mp (hinter ▸ hq)⟩
  · rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ hne q hqa hqb
    obtain ⟨v, hinter, hcr⟩ := W.pair_inter_and_crossesAt (fun h ↦ hne (congrArg W.lineOf h))
    have hmem : q ∈ W.lineOf a ∩ W.lineOf b := ⟨hqa, hqb⟩
    exact Set.mem_singleton_iff.mp (hinter ▸ hmem) ▸ hcr

private lemma eventVertexPt_mem_wireLine_iff (t : Fin W.numEvents) (i : Fin n) :
    W.eventVertexPt t ∈ W.wireLine i ↔ W.inEvent t i := by
  rw [W.mem_wireLine_iff_cases]
  refine ⟨?_, fun hev ↦ Or.inr ⟨_, by rw [W.wireFun_event_midpoint hev]; rfl⟩⟩
  rintro (hinf | ⟨x, haff⟩)
  · exact False.elim (affinePt_ne_infVertexPt _ _ _ hinf)
  · obtain ⟨hx, hy⟩ := affinePt_eq_iff.mp haff
    rw [← hx, W.wireFun_on_event i t (by linarith) (by linarith)] at hy
    by_contra hnot
    have hfix : W.permAt (t.val + 1) i = W.permAt t.val i := by
      rw [W.permAt_succ_of_lt t.isLt]
      exact reverseIntervalPerm_apply_of_not_mem (W.rightIdx_lt t) hnot
    rw [hfix, sub_self, zero_mul, add_zero] at hy
    have hp_nat : 2 * (W.permAt t.val i).val = W.leftIdx t + W.rightIdx t := by
      exact_mod_cast (show 2 * ((W.permAt t.val i).val : ℝ) =
        (W.leftIdx t : ℝ) + (W.rightIdx t : ℝ) by linarith)
    have hlt := W.lt_idx t
    exact hnot ⟨by omega, by omega⟩

private lemma infVertexPt_mem_wireLine_iff (s : ℤ) (i : Fin n) :
    infVertexPt s ∈ W.wireLine i ↔ W.slope i = s := by
  rw [W.mem_wireLine_iff_cases]
  refine ⟨?_, fun h ↦ h ▸ Or.inl rfl⟩
  rintro (hinf | ⟨x, haff⟩)
  · exact (infVertexPt_injective hinf).symm
  · exact False.elim (affinePt_ne_infVertexPt _ _ _ haff.symm)

private lemma vertices_arrangement_eq_range :
    vertices W.arrangement = Set.range W.vertexPt := by
  ext p
  rw [mem_vertices_iff, Set.mem_range]
  constructor
  · rintro ⟨_, ⟨a, rfl⟩, _, ⟨b, rfl⟩, hne, hpa, hpb⟩
    obtain ⟨v, hinter, -⟩ := W.pair_inter_and_crossesAt (fun h ↦ hne (congrArg W.lineOf h))
    exact ⟨v, (Set.mem_singleton_iff.mp (hinter ▸ ⟨hpa, hpb⟩)).symm⟩
  · rintro ⟨v, rfl⟩
    rcases v with t | ⟨s, ⟨i, rfl⟩⟩
    · have hlt := W.lt_idx t
      have hr := W.rightIdx_lt t
      let u₁ : Fin n := (W.permAt t.val).symm ⟨W.leftIdx t, lt_trans hlt hr⟩
      let u₂ : Fin n := (W.permAt t.val).symm ⟨W.rightIdx t, hr⟩
      have hu_ne : u₁ ≠ u₂ := fun h ↦ by
        have hv := congrArg (fun u ↦ (W.permAt t.val u).val) h
        simp only [u₁, u₂, Equiv.apply_symm_apply] at hv; omega
      have hu₁_ev : W.inEvent t u₁ := by simp [W.inEvent_iff, u₁, Equiv.apply_symm_apply, hlt.le]
      have hu₂_ev : W.inEvent t u₂ := by simp [W.inEvent_iff, u₂, Equiv.apply_symm_apply, hlt.le]
      exact ⟨W.wireLine u₁, ⟨u₁.castSucc, W.lineOf_castSucc u₁⟩,
        W.wireLine u₂, ⟨u₂.castSucc, W.lineOf_castSucc u₂⟩,
        fun h ↦ hu_ne (Fin.castSucc_injective n (W.lineOf_injective
          ((W.lineOf_castSucc u₁).trans (h.trans (W.lineOf_castSucc u₂).symm)))),
        (W.eventVertexPt_mem_wireLine_iff t u₁).mpr hu₁_ev,
        (W.eventVertexPt_mem_wireLine_iff t u₂).mpr hu₂_ev⟩
    · exact ⟨W.wireLine i, ⟨i.castSucc, W.lineOf_castSucc i⟩,
        infinityLine, ⟨Fin.last n, W.lineOf_last⟩,
        W.wireLine_ne_infinityLine i,
        (W.infVertexPt_mem_wireLine_iff _ i).mpr rfl,
        infVertexPt_mem_infinityLine _⟩

/-- Canonical bijection `W.VertexIndex ≃ ↥(vertices W.arrangement)`. -/
noncomputable def vertexEquiv : W.VertexIndex ≃ ↥(vertices W.arrangement) :=
  (Equiv.ofInjective W.vertexPt W.vertexPt_injective).trans
    (Set.equivOfEq W.vertices_arrangement_eq_range.symm)

@[simp]
lemma coe_vertexEquiv (v : W.VertexIndex) : (W.vertexEquiv v).val = W.vertexPt v := by
  unfold vertexEquiv; rfl

/-- Exact point-line incidence characterization between `W.vertexEquiv` and `W.lineEquiv`. -/
theorem mem_vertexEquiv_iff (v : W.VertexIndex) (a : Fin (n + 1)) :
    (W.vertexEquiv v).val ∈ (W.lineEquiv a).val ↔
      match v with
      | Sum.inl t => ∃ i : Fin n, a = i.castSucc ∧ W.inEvent t i
      | Sum.inr s => a = Fin.last n ∨ ∃ i : Fin n, a = i.castSucc ∧ W.slope i = s.val := by
  rw [coe_vertexEquiv, coe_lineEquiv]
  rcases v with t | s
  · cases a using Fin.lastCases with
    | last =>
      rw [vertexPt, lineOf_last, eventVertexPt, affinePt, mem_infinityLine_mk]
      simp only [Matrix.cons_val, one_ne_zero, false_iff, not_exists, not_and]
      intro i hi _
      exact (Fin.castSucc_lt_last i).ne hi.symm
    | cast i =>
      rw [vertexPt, lineOf_castSucc, W.eventVertexPt_mem_wireLine_iff]
      exact ⟨fun h ↦ ⟨i, rfl, h⟩, fun ⟨j, hj, h⟩ ↦ Fin.castSucc_injective n hj ▸ h⟩
  · cases a using Fin.lastCases with
    | last =>
      rw [vertexPt, lineOf_last]
      exact ⟨fun _ ↦ Or.inl rfl, fun _ ↦ infVertexPt_mem_infinityLine s.val⟩
    | cast i =>
      rw [vertexPt, lineOf_castSucc, W.infVertexPt_mem_wireLine_iff]
      refine ⟨fun h ↦ Or.inr ⟨i, rfl, h⟩, ?_⟩
      rintro (hlast | ⟨j, hj, h⟩)
      · exact False.elim ((Fin.castSucc_lt_last i).ne hlast)
      · exact Fin.castSucc_injective n hj ▸ h

/-- No realized wiring diagram arrangement is a concurrent pencil. -/
theorem not_isPencil_arrangement : ¬ IsPencil W.arrangement := by
  rw [isPencil_iff]
  rintro ⟨p, hp⟩
  have hpinf : p ∈ infinityLine := hp infinityLine ⟨Fin.last n, W.lineOf_last⟩
  let t₀ : Fin W.numEvents := ⟨0, W.pos_numEvents⟩
  have hlt := W.lt_idx t₀
  have hr := W.rightIdx_lt t₀
  let u₁ : Fin n := (W.permAt 0).symm ⟨W.leftIdx t₀, lt_trans hlt hr⟩
  let u₂ : Fin n := (W.permAt 0).symm ⟨W.rightIdx t₀, hr⟩
  have hu_ne : u₁ ≠ u₂ := fun h ↦ by
    have hv := congrArg (fun u ↦ (W.permAt 0 u).val) h
    simp only [u₁, u₂, Equiv.apply_symm_apply] at hv; omega
  have hu₁_ev : W.inEvent t₀ u₁ := by simp [W.inEvent_iff, t₀, u₁, Equiv.apply_symm_apply, hlt.le]
  have hu₂_ev : W.inEvent t₀ u₂ := by simp [W.inEvent_iff, t₀, u₂, Equiv.apply_symm_apply, hlt.le]
  have hsl_ne : W.slope u₁ ≠ W.slope u₂ :=
    fun hsl ↦ hu_ne (W.parallel_disjoint t₀ u₁ u₂ hsl hu₁_ev hu₂_ev)
  have hp₁ : p = infVertexPt (W.slope u₁) :=
    Set.mem_singleton_iff.mp ((W.wireLine_inter_infinityLine u₁).1 ▸
      ⟨hp _ ⟨u₁.castSucc, W.lineOf_castSucc u₁⟩, hpinf⟩)
  have hp₂ : p = infVertexPt (W.slope u₂) :=
    Set.mem_singleton_iff.mp ((W.wireLine_inter_infinityLine u₂).1 ▸
      ⟨hp _ ⟨u₂.castSucc, W.lineOf_castSucc u₂⟩, hpinf⟩)
  exact hsl_ne (infVertexPt_injective (hp₁.symm.trans hp₂))

end WiringDiagram

section NonVacuityWitness

/-- Non-vacuity witness: `triangleWiringDiagram` produces a finite non-pencil crossing pseudoline
arrangement of `3` lines in $\mathbb{P}_{\mathbb{R}}(\mathbb{R}^3)$. -/
theorem isCrossingPseudolineArrangement_triangleWiringDiagram :
    triangleWiringDiagram.arrangement.Finite ∧
      TopologicalSpace.IsCrossingPseudolineArrangement triangleWiringDiagram.arrangement ∧
      ¬ IsPencil triangleWiringDiagram.arrangement ∧
      triangleWiringDiagram.arrangement.ncard = 3 := by
  refine ⟨triangleWiringDiagram.finite_arrangement,
    triangleWiringDiagram.isCrossingPseudolineArrangement,
    triangleWiringDiagram.not_isPencil_arrangement, ?_⟩
  rw [← Nat.card_coe_set_eq, ← Nat.card_congr triangleWiringDiagram.lineEquiv,
    Nat.card_eq_fintype_card, Fintype.card_fin]

end NonVacuityWitness

end ProjectiveRealization

end LineArrangement

end
