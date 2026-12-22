module

public import PaperLib.Geometry.Incidence.CircleGeometry.Basic

/-!
# Circle Equipotence and Unified Finite-Order Counting for Circle Geometries

This module proves that any two circles in a circle geometry are equipotent, establishes that every
finite circle geometry has a unique order $q \ge 2$ (`CircleGeometry.HasOrder`), and derives the
unified Benz counting formulas in terms of $q$ and the number $\rho \in \{0, 1, 2\}$ of parallel
relations:
* residue order: $q$ (`Configuration.AffinePlane.order` on the residue at $p$);
* parallel class count: $|\Pi_i(\mathcal{G})| = q + 1$;
* parallel class size: $|s| = q + \rho - 1$;
* circles through two non-parallel points: $q + 1 - \rho$;
* circles through one point: $q(q + 1 - \rho) = q^2 + (1 - \rho)q$;
* point count: $(q + 1 - \rho)|P| = (q^2 + 1 - \rho)(q + 1)$, specializing to $q^2 + 1$
  ($\rho = 0$), $q(q + 1)$ ($\rho = 1$), and $(q + 1)^2$ ($\rho = 2$);
* circle count: $|C| = q(q^2 + 1 - \rho) = q^3 + (1 - \rho)q$;
* tangent circles: $q - 1$ circles tangent to $c$ at $p \in c$, and $q^2 - 1$ circles tangent to
  $c$ in total.

## Main declarations

* `CircleGeometry.circleSetEquiv`: equipotence of any two circles in a circle geometry.
* `CircleGeometry.HasOrder`, `CircleGeometry.IsIso.card_circleSet_inter`,
  `CircleGeometry.IsIso.hasOrder_iff`, `LaguerrePlane.toCircleGeometry_hasOrder_iff`,
  `CircleGeometry.toLaguerrePlane_hasOrder_iff`,
  `CircleGeometry.HasOrder.finite_derivedPoint`, `CircleGeometry.HasOrder.finite_derivedLine`,
  `CircleGeometry.HasOrder.affineOrder_derived`, `CircleGeometry.HasOrder.card_derivedLineSet`,
  `CircleGeometry.IsCircleGeometry.existsUnique_hasOrder`: finite order of a circle geometry,
  residue affine order, and uniqueness.
* `CircleGeometry.HasOrder.card_parallelClass_type`, `CircleGeometry.HasOrder.card_parallelClass`,
  `CircleGeometry.IsCircleGeometry.card_circles_through_triple`,
  `CircleGeometry.HasOrder.card_circles_through_pair`,
  `CircleGeometry.HasOrder.card_circles_through_point`,
  `CircleGeometry.HasOrder.intCast_card_circles_through_point`,
  `CircleGeometry.HasOrder.card_point_zero`, `CircleGeometry.HasOrder.card_point_one`,
  `CircleGeometry.HasOrder.card_point_two`, `CircleGeometry.HasOrder.mul_card_point`,
  `CircleGeometry.HasOrder.card_point`, `CircleGeometry.HasOrder.ratCast_card_point`,
  `CircleGeometry.HasOrder.card_circle`, `CircleGeometry.HasOrder.intCast_card_circle`,
  `CircleGeometry.HasOrder.card_tangentAt`, `CircleGeometry.HasOrder.card_tangent_circles`:
  unified finite-order counting formulas.

## References

* Christoph Capellaro, *Design of Ciphers based on the Geometric Structure of the M\"obius
  Plane*, arXiv:2102.10321 (2021) (source licensed under CC BY 4.0).
-/

public section

section CircleGeometryCounting
namespace CircleGeometry
variable {ρ : ℕ} {P C : Type*} (CG : CircleGeometry ρ P C)
/-- A circle geometry has finite order $q$ if $2 \le q$ and every circle contains $q + 1$ points. -/
@[expose] def HasOrder (q : ℕ) : Prop := (∀ c : C, Nat.card (CG.circleSet c) = q + 1) ∧ 2 ≤ q

lemma hasOrder_def (q : ℕ) :
    CG.HasOrder q = ((∀ c : C, Nat.card (CG.circleSet c) = q + 1) ∧ 2 ≤ q) := rfl

/-- Characterization of `CircleGeometry.HasOrder` by uniform circle cardinality and $2 \le q$. -/
@[grind =] lemma hasOrder_iff {q : ℕ} :
    CG.HasOrder q ↔ (∀ c : C, Nat.card (CG.circleSet c) = q + 1) ∧ 2 ≤ q := Iff.rfl
variable {CG}
/-- Circle geometry isomorphisms preserve the cardinality of the intersection of any two circles. -/
theorem IsIso.card_circleSet_inter {P₁ C₁ P₂ C₂ : Type*} {CG₁ : CircleGeometry ρ P₁ C₁}
    {CG₂ : CircleGeometry ρ P₂ C₂} {f : CG₁.Iso CG₂} (hf : CG₁.IsIso CG₂ f) (c₁ c₂ : C₁) :
    Nat.card ↑(CG₂.circleSet (f.circleEquiv c₁) ∩ CG₂.circleSet (f.circleEquiv c₂)) =
      Nat.card ↑(CG₁.circleSet c₁ ∩ CG₁.circleSet c₂) :=
  Nat.card_congr (f.pointEquiv.subtypeEquiv fun p ↦
    (and_congr (hf.mem_circleSet_iff p c₁) (hf.mem_circleSet_iff p c₂)).symm).symm

/-- Having finite order $q$ is invariant under circle geometry isomorphisms. -/
theorem IsIso.hasOrder_iff {P₁ C₁ P₂ C₂ : Type*} {CG₁ : CircleGeometry ρ P₁ C₁}
    {CG₂ : CircleGeometry ρ P₂ C₂} {f : CG₁.Iso CG₂} (hf : CG₁.IsIso CG₂ f) {q : ℕ} :
    CG₁.HasOrder q ↔ CG₂.HasOrder q := by
  have hcard (c : C₁) :
      Nat.card (CG₁.circleSet c) = Nat.card (CG₂.circleSet (f.circleEquiv c)) :=
    Nat.card_congr (f.pointEquiv.subtypeEquiv fun p ↦ (hf.mem_circleSet_iff p c).symm)
  exact ⟨fun ⟨h, hq⟩ ↦ ⟨fun c₂ ↦ by
      simpa using (hcard (f.circleEquiv.symm c₂)).symm.trans (h _), hq⟩,
    fun ⟨h, hq⟩ ↦ ⟨fun c₁ ↦ (hcard c₁).trans (h _), hq⟩⟩

/-- Compatibility of finite order with `LaguerrePlane.toCircleGeometry`. -/
@[grind =] theorem _root_.LaguerrePlane.toCircleGeometry_hasOrder_iff {P L C : Type*}
    (LP : LaguerrePlane P L C) {q : ℕ} :
    LP.toCircleGeometry.HasOrder q ↔ LP.HasOrder q := by
  simp [hasOrder_iff, LaguerrePlane.hasOrder_iff]

/-- Compatibility of finite order with `CircleGeometry.toLaguerrePlane`. -/
@[grind =] theorem toLaguerrePlane_hasOrder_iff {P C : Type*} (CG₁ : CircleGeometry 1 P C) {q : ℕ} :
    CG₁.toLaguerrePlane.HasOrder q ↔ CG₁.HasOrder q := by
  simp [hasOrder_iff, LaguerrePlane.hasOrder_iff]

/-- Every finite order $q$ of a circle geometry satisfies $2 \le q$. -/
lemma HasOrder.two_le {q : ℕ} (hq : CG.HasOrder q) : 2 ≤ q := hq.2

/-- Every circle in a circle geometry of order $q$ has cardinality $q + 1$. -/
lemma HasOrder.card_circleSet {q : ℕ} (hq : CG.HasOrder q) (c : C) :
    Nat.card (CG.circleSet c) = q + 1 := hq.1 c

/-- Bijection between a circle-type derived line at $p$ and $\kappa(c) \setminus \{p\}$. -/
@[expose] def derivedLineSetInrEquiv (hCG : CG.IsCircleGeometry) {p : P}
    (c : { c : C // p ∈ CG.circleSet c }) :
    CG.derivedLineSet p (Sum.inr c) ≃ { x : CG.circleSet c.val // x ≠ ⟨p, c.property⟩ } where
  toFun q := ⟨⟨q.val.val, q.property⟩,
    fun h ↦ q.val.property (congrArg Subtype.val h ▸ CG.parallel_self p)⟩
  invFun x := ⟨⟨x.val.val, hCG.not_parallel_of_mem_circleSet c.property x.val.property
    (fun h ↦ x.property (Subtype.ext h.symm))⟩, x.val.property⟩
  left_inv _ := Subtype.ext (Subtype.ext rfl)
  right_inv _ := Subtype.ext (Subtype.ext rfl)

lemma derivedLineSetInrEquiv_def (hCG : CG.IsCircleGeometry) {p : P}
    (c : { c : C // p ∈ CG.circleSet c }) :
    derivedLineSetInrEquiv hCG c =
      { toFun := fun q ↦
          ⟨⟨q.val.val, q.property⟩,
            fun h ↦ q.val.property (congrArg Subtype.val h ▸ CG.parallel_self p)⟩
        invFun := fun x ↦ ⟨⟨x.val.val, hCG.not_parallel_of_mem_circleSet c.property x.val.property
          (fun h ↦ x.property (Subtype.ext h.symm))⟩, x.val.property⟩
        left_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl)
        right_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl) } := rfl

@[simp, grind =] lemma coe_derivedLineSetInrEquiv_apply (hCG : CG.IsCircleGeometry) {p : P}
    (c : { c : C // p ∈ CG.circleSet c }) (q : CG.derivedLineSet p (Sum.inr c)) :
    (derivedLineSetInrEquiv hCG c q).val.val = q.val.val := rfl

@[simp, grind =] lemma coe_derivedLineSetInrEquiv_symm_apply (hCG : CG.IsCircleGeometry) {p : P}
    (c : { c : C // p ∈ CG.circleSet c }) (x : { x : CG.circleSet c.val // x ≠ ⟨p, c.property⟩ }) :
    ((derivedLineSetInrEquiv hCG c).symm x).val.val = x.val.val := rfl

/-- For a finite circle $c$ through $p$, the derived line of $c$ at $p$ has one fewer point than
$c$. -/
lemma card_derivedLineSet_inr_add_one (hCG : CG.IsCircleGeometry) {p : P}
    (c : { c : C // p ∈ CG.circleSet c }) [Finite (CG.circleSet c.val)] :
    Nat.card (CG.derivedLineSet p (Sum.inr c)) + 1 = Nat.card (CG.circleSet c.val) := by
  rw [Nat.card_congr (derivedLineSetInrEquiv hCG c)]
  classical
  exact Finite.card_option.symm.trans
    (Nat.card_congr (Equiv.optionSubtypeNe (⟨p, c.property⟩ : CG.circleSet c.val)))

/-- Any two circles meeting at a common point have equipotent point sets. -/
@[expose] noncomputable def circleSetEquivOfInter (hCG : CG.IsCircleGeometry) {c₁ c₂ : C} {p : P}
    (hp₁ : p ∈ CG.circleSet c₁) (hp₂ : p ∈ CG.circleSet c₂) :
    CG.circleSet c₁ ≃ CG.circleSet c₂ := by
  classical
  let _ := affinePlane_derived hCG p
  let e_line : CG.derivedLineSet p (Sum.inr ⟨c₁, hp₁⟩) ≃ CG.derivedLineSet p (Sum.inr ⟨c₂, hp₂⟩) :=
    Configuration.AffinePlane.pointsOnEquiv (P := CG.DerivedPoint p) (L := CG.DerivedLine p)
      (Sum.inr ⟨c₁, hp₁⟩) (Sum.inr ⟨c₂, hp₂⟩)
  let e_ne := (derivedLineSetInrEquiv hCG ⟨c₁, hp₁⟩).symm.trans
    (e_line.trans (derivedLineSetInrEquiv hCG ⟨c₂, hp₂⟩))
  exact (Equiv.optionSubtypeNe (⟨p, hp₁⟩ : CG.circleSet c₁)).symm.trans
    ((Equiv.optionCongr e_ne).trans (Equiv.optionSubtypeNe (⟨p, hp₂⟩ : CG.circleSet c₂)))

lemma circleSetEquivOfInter_def (hCG : CG.IsCircleGeometry) {c₁ c₂ : C} {p : P}
    (hp₁ : p ∈ CG.circleSet c₁) (hp₂ : p ∈ CG.circleSet c₂) :
    circleSetEquivOfInter hCG hp₁ hp₂ = by
      classical
      let _ := affinePlane_derived hCG p
      exact (Equiv.optionSubtypeNe (⟨p, hp₁⟩ : CG.circleSet c₁)).symm.trans
        ((Equiv.optionCongr
          ((derivedLineSetInrEquiv hCG ⟨c₁, hp₁⟩).symm.trans
            ((Configuration.AffinePlane.pointsOnEquiv (P := CG.DerivedPoint p)
              (L := CG.DerivedLine p) (Sum.inr ⟨c₁, hp₁⟩) (Sum.inr ⟨c₂, hp₂⟩)).trans
              (derivedLineSetInrEquiv hCG ⟨c₂, hp₂⟩)))).trans
          (Equiv.optionSubtypeNe (⟨p, hp₂⟩ : CG.circleSet c₂))) := rfl

@[simp, grind =] lemma circleSetEquivOfInter_base (hCG : CG.IsCircleGeometry) {c₁ c₂ : C} {p : P}
    (hp₁ : p ∈ CG.circleSet c₁) (hp₂ : p ∈ CG.circleSet c₂) :
    circleSetEquivOfInter hCG hp₁ hp₂ ⟨p, hp₁⟩ = ⟨p, hp₂⟩ := by
  simp only [circleSetEquivOfInter, Equiv.trans_apply, Equiv.optionSubtypeNe_symm_self,
    Equiv.optionCongr_apply, Option.map_none, Equiv.optionSubtypeNe_none]

@[simp, grind =] lemma circleSetEquivOfInter_symm_base (hCG : CG.IsCircleGeometry) {c₁ c₂ : C}
    {p : P} (hp₁ : p ∈ CG.circleSet c₁) (hp₂ : p ∈ CG.circleSet c₂) :
    (circleSetEquivOfInter hCG hp₁ hp₂).symm ⟨p, hp₂⟩ = ⟨p, hp₁⟩ :=
  (circleSetEquivOfInter hCG hp₁ hp₂).symm_apply_eq.mpr
    (circleSetEquivOfInter_base hCG hp₁ hp₂).symm

/-- Any two circles in a circle geometry have equipotent point sets. -/
@[expose] noncomputable def circleSetEquiv (hCG : CG.IsCircleGeometry) (c₁ c₂ : C) :
    CG.circleSet c₁ ≃ CG.circleSet c₂ := by
  classical
  exact if hρ : 1 ≤ ρ then
    (CG.circleEquivParallelClass hCG c₁ ⟨0, hρ⟩).trans
      (CG.circleEquivParallelClass hCG c₂ ⟨0, hρ⟩).symm
  else
    have hρ0 : ρ = 0 := by omega
    if hne : (CG.circleSet c₁ ∩ CG.circleSet c₂).Nonempty then
      circleSetEquivOfInter hCG hne.choose_spec.1 hne.choose_spec.2
    else
      let p₁ := (hCG.exists_three_mem_circleSet c₁).choose
      have hp₁ : p₁ ∈ CG.circleSet c₁ :=
        (hCG.exists_three_mem_circleSet c₁).choose_spec.choose_spec.choose_spec.1
      let p₂ := (hCG.exists_three_mem_circleSet c₂).choose
      have hp₂ : p₂ ∈ CG.circleSet c₂ :=
        (hCG.exists_three_mem_circleSet c₂).choose_spec.choose_spec.choose_spec.1
      have hp₂_not : p₂ ∉ CG.circleSet c₁ := fun h ↦ hne ⟨p₂, h, hp₂⟩
      have hnp : ¬ CG.Parallel p₁ p₂ := by
        cases hρ0; exact (parallel_zero_iff CG).not.mpr fun h ↦ hp₂_not (h ▸ hp₁)
      (circleSetEquivOfInter hCG hp₁ (CG.point_mem_tangentCircle hCG hp₁ hnp hp₂_not)).trans
        (circleSetEquivOfInter hCG (CG.other_mem_tangentCircle hCG hp₁ hnp hp₂_not) hp₂)

lemma circleSetEquiv_def (hCG : CG.IsCircleGeometry) (c₁ c₂ : C) :
    circleSetEquiv hCG c₁ c₂ = by
      classical
      exact if hρ : 1 ≤ ρ then
        (CG.circleEquivParallelClass hCG c₁ ⟨0, hρ⟩).trans
          (CG.circleEquivParallelClass hCG c₂ ⟨0, hρ⟩).symm
      else
        have hρ0 : ρ = 0 := by omega
        if hne : (CG.circleSet c₁ ∩ CG.circleSet c₂).Nonempty then
          circleSetEquivOfInter hCG hne.choose_spec.1 hne.choose_spec.2
        else
          let p₁ := (hCG.exists_three_mem_circleSet c₁).choose
          have hp₁ : p₁ ∈ CG.circleSet c₁ :=
            (hCG.exists_three_mem_circleSet c₁).choose_spec.choose_spec.choose_spec.1
          let p₂ := (hCG.exists_three_mem_circleSet c₂).choose
          have hp₂ : p₂ ∈ CG.circleSet c₂ :=
            (hCG.exists_three_mem_circleSet c₂).choose_spec.choose_spec.choose_spec.1
          have hp₂_not : p₂ ∉ CG.circleSet c₁ := fun h ↦ hne ⟨p₂, h, hp₂⟩
          have hnp : ¬ CG.Parallel p₁ p₂ := by
            cases hρ0; exact (parallel_zero_iff CG).not.mpr fun h ↦ hp₂_not (h ▸ hp₁)
          (circleSetEquivOfInter hCG hp₁ (CG.point_mem_tangentCircle hCG hp₁ hnp hp₂_not)).trans
            (circleSetEquivOfInter hCG (CG.other_mem_tangentCircle hCG hp₁ hnp hp₂_not) hp₂) := rfl

@[simp, grind =] lemma circleSetEquiv_self (hCG : CG.IsCircleGeometry) (c : C)
    (x : CG.circleSet c) (hρ : 1 ≤ ρ) : circleSetEquiv hCG c c x = x := by simp [circleSetEquiv, hρ]

/-- When $\rho \ge 1$, `CircleGeometry.circleSetEquiv` factors through the $0$-th parallel-class
bijections. -/
lemma circleSetEquiv_of_one_le (hCG : CG.IsCircleGeometry) (c₁ c₂ : C) (hρ : 1 ≤ ρ) :
    circleSetEquiv hCG c₁ c₂ =
      (CG.circleEquivParallelClass hCG c₁ ⟨0, hρ⟩).trans
        (CG.circleEquivParallelClass hCG c₂ ⟨0, hρ⟩).symm := by simp [circleSetEquiv, hρ]

private lemma HasOrder.exists_finite_derivedLineSet {q : ℕ} (hq : CG.HasOrder q)
    (hCG : CG.IsCircleGeometry) (p : P) :
    ∃ m₀ : CG.DerivedLine p,
      Finite { r : CG.DerivedPoint p // r ∈ m₀ } ∧ Nat.card (CG.derivedLineSet p m₀) = q := by
  obtain ⟨c₀, hpc₀⟩ := hCG.exists_circle_containing p
  have : Finite (CG.circleSet c₀) :=
    Nat.finite_of_card_ne_zero (by rw [hq.card_circleSet c₀]; omega)
  let m₀ : CG.DerivedLine p := Sum.inr ⟨c₀, hpc₀⟩
  have hcard : Nat.card (CG.derivedLineSet p m₀) = q := by
    have h1 := card_derivedLineSet_inr_add_one hCG ⟨c₀, hpc₀⟩
    rw [hq.card_circleSet c₀] at h1; exact Nat.add_right_cancel h1
  have hfin : Finite { r : CG.DerivedPoint p // r ∈ m₀ } :=
    Nat.finite_of_card_ne_zero (by
      change Nat.card (CG.derivedLineSet p m₀) ≠ 0
      rw [hcard]; have := hq.two_le; omega)
  exact ⟨m₀, hfin, hcard⟩

/-- In a circle geometry of order $q$, the residue at every point $p \in P$ has finitely many
points. -/
lemma HasOrder.finite_derivedPoint {q : ℕ} (hq : CG.HasOrder q)
    (hCG : CG.IsCircleGeometry) (p : P) : Finite (CG.DerivedPoint p) := by
  let _ := affinePlane_derived hCG p
  obtain ⟨m₀, hfin, _⟩ := hq.exists_finite_derivedLineSet hCG p
  exact Configuration.AffinePlane.finite_points_of_finite_pointsOn (l₀ := m₀) hfin

/-- In a circle geometry of order $q$, the residue at every point $p \in P$ has finitely many
lines. -/
lemma HasOrder.finite_derivedLine {q : ℕ} (hq : CG.HasOrder q)
    (hCG : CG.IsCircleGeometry) (p : P) : Finite (CG.DerivedLine p) := by
  let _ := affinePlane_derived hCG p
  obtain ⟨m₀, hfin, _⟩ := hq.exists_finite_derivedLineSet hCG p
  exact Configuration.AffinePlane.finite_lines_of_finite_pointsOn (l₀ := m₀) hfin

/-- In a circle geometry of order $q$, the residue at every point $p \in P$ is a combinatorial
affine plane of order $q$. -/
theorem HasOrder.affineOrder_derived {q : ℕ} (hq : CG.HasOrder q)
    (hCG : CG.IsCircleGeometry) (p : P) :
    @Configuration.AffinePlane.order (CG.DerivedPoint p) (CG.DerivedLine p) _
      (affinePlane_derived hCG p) = q := by
  let _ := affinePlane_derived hCG p
  have : Finite (CG.DerivedLine p) := hq.finite_derivedLine hCG p
  obtain ⟨m₀, _, hcard⟩ := hq.exists_finite_derivedLineSet hCG p
  rw [Configuration.AffinePlane.order_eq_pointCount m₀, Configuration.pointCount]
  exact hcard

/-- In a circle geometry of order $q$, every derived line at $p \in P$ contains $q$ points. -/
theorem HasOrder.card_derivedLineSet {q : ℕ} (hq : CG.HasOrder q)
    (hCG : CG.IsCircleGeometry) (p : P) (m : CG.DerivedLine p) :
    Nat.card (CG.derivedLineSet p m) = q := by
  let _ := affinePlane_derived hCG p
  have : Finite (CG.DerivedLine p) := hq.finite_derivedLine hCG p
  simpa only [Configuration.pointCount, mem_derivedLine_iff, hq.affineOrder_derived hCG p] using
    Configuration.AffinePlane.pointCount_eq (P := CG.DerivedPoint p) m

/-- Every finite circle geometry has a unique order $q \ge 2$. -/
theorem IsCircleGeometry.existsUnique_hasOrder (hCG : CG.IsCircleGeometry) [Finite P] :
    ∃! q : ℕ, CG.HasOrder q := by
  obtain ⟨c₀⟩ := hCG.nonempty_circle
  obtain ⟨p₁, p₂, p₃, hp₁, hp₂, hp₃, h₁₂, h₁₃, h₂₃⟩ := hCG.exists_three_mem_circleSet c₀
  classical
  cases nonempty_fintype P
  have hcard3 : 3 ≤ Nat.card (CG.circleSet c₀) := by
    rw [Nat.card_eq_fintype_card]
    have hsub : ({⟨p₁, hp₁⟩, ⟨p₂, hp₂⟩, ⟨p₃, hp₃⟩} : Finset (CG.circleSet c₀)).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [Subtype.ext_iff, h₁₂, h₁₃]),
        Finset.card_insert_of_notMem (by simp [Subtype.ext_iff, h₂₃]), Finset.card_singleton]
    exact hsub ▸ Finset.card_le_univ _
  exact ⟨Nat.card (CG.circleSet c₀) - 1,
    ⟨fun c ↦ (Nat.card_congr (circleSetEquiv hCG c c₀)).trans (by omega), by omega⟩,
    fun _ ⟨hq', _⟩ ↦ by have := hq' c₀; omega⟩

/-- In a circle geometry of order $q$, the number of $i$-th parallel classes is $q + 1$. -/
theorem HasOrder.card_parallelClass_type {q : ℕ} (hq : CG.HasOrder q)
    (hCG : CG.IsCircleGeometry) (i : Fin ρ) : Nat.card (CG.ParallelClass i) = q + 1 := by
  obtain ⟨c⟩ := hCG.nonempty_circle
  exact (Nat.card_congr (CG.circleEquivParallelClass hCG c i).symm).trans (hq.card_circleSet c)

/-- In a circle geometry of order $q$, every $i$-th parallel class contains $q + \rho - 1$
points. -/
theorem HasOrder.card_parallelClass {q : ℕ} (hq : CG.HasOrder q)
    (hCG : CG.IsCircleGeometry) (i : Fin ρ) (s : CG.ParallelClass i) :
    Nat.card s.val = q + ρ - 1 := by
  obtain ⟨c₀⟩ := hCG.nonempty_circle
  obtain ⟨a, b, _, ha, hb, _, hab, _, _⟩ := hCG.exists_three_mem_circleSet c₀
  obtain ⟨x, hxs⟩ : ∃ x : P, x ∉ s.val := by
    by_cases has : a ∉ s.val; · exact ⟨a, has⟩
    exact ⟨b, fun hbs ↦ hab ((CG.eq_circleClassInter_of_mem hCG ha
      (Classical.not_not.mp has)).trans (CG.eq_circleClassInter_of_mem hCG hb hbs).symm)⟩
  let m : CG.DerivedLine x := Sum.inl ⟨i, ⟨s, hxs⟩⟩
  have hm_card : Nat.card { r : s.val // ¬ CG.Parallel x r.val } = q := by
    let heq : { r : s.val // ¬ CG.Parallel x r.val } ≃ CG.derivedLineSet x m :=
      { toFun := fun r ↦ ⟨⟨r.val.val, r.property⟩, r.val.property⟩
        invFun := fun y ↦ ⟨⟨y.val.val, y.property⟩, y.val.property⟩
        left_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl)
        right_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl) }
    exact (Nat.card_congr heq).trans (hq.card_derivedLineSet hCG x m)
  have hρ := hCG.rho_le_two; have := i.isLt; have := hq.2
  rcases (by omega : ρ = 1 ∨ ρ = 2) with rfl | rfl
  · have h_all (r : s.val) : ¬ CG.Parallel x r.val := by
      rw [hCG.parallel_iff_exists_rel le_rfl]; rintro ⟨j, hj⟩
      obtain rfl : j = 0 := Subsingleton.elim j 0; obtain rfl : i = 0 := Subsingleton.elim i 0
      exact hxs (hCG.mem_parallelClass_of_rel r.property (hCG.rel_symm hj))
    let heq : s.val ≃ { r : s.val // ¬ CG.Parallel x r.val } :=
      ⟨fun r ↦ ⟨r, h_all r⟩, Subtype.val, fun _ ↦ rfl, fun _ ↦ rfl⟩
    rw [Nat.card_congr heq, hm_card]; omega
  · let j : Fin 2 := if i = 0 then 1 else 0
    have hij : i ≠ j := by fin_cases i <;> decide
    let r₀ := CG.classInter hCG hij s (CG.mkParallelClass j x)
    have hr₀_s : r₀ ∈ s.val := CG.classInter_mem_left hCG hij s (CG.mkParallelClass j x)
    have hr₀_j : CG.Rel j x r₀ := by
      simpa using CG.classInter_mem_right hCG hij s (CG.mkParallelClass j x)
    have h_iff (r : s.val) : ¬ CG.Parallel x r.val ↔ r ≠ ⟨r₀, hr₀_s⟩ := by
      rw [hCG.parallel_iff_exists_rel (by decide)]
      refine ⟨fun h heq ↦ h ⟨j, congrArg Subtype.val heq ▸ hr₀_j⟩, fun hne ⟨k, hk⟩ ↦ ?_⟩
      have hij' : i.val ≠ j.val := fun h ↦ hij (Fin.ext h)
      rcases (by omega : k.val = i.val ∨ k.val = j.val).imp Fin.ext Fin.ext with rfl | rfl
      · exact hxs (hCG.mem_parallelClass_of_rel r.property (hCG.rel_symm hk))
      · exact hne (Subtype.ext (CG.eq_classInter_of_mem hCG hij r.property (by simpa using hk)))
    have : Finite { r : s.val // ¬ CG.Parallel x r.val } :=
      Nat.finite_of_card_ne_zero (by rw [hm_card]; omega)
    have : Finite { r : s.val // r ≠ ⟨r₀, hr₀_s⟩ } :=
      Finite.of_equiv _ (Equiv.subtypeEquivRight h_iff)
    classical
    have : Finite s.val := Finite.of_equiv _ (Equiv.optionSubtypeNe (⟨r₀, hr₀_s⟩ : s.val))
    have h1 : Nat.card { r : s.val // r ≠ ⟨r₀, hr₀_s⟩ } + 1 = Nat.card s.val :=
      Finite.card_option.symm.trans (Nat.card_congr (Equiv.optionSubtypeNe (⟨r₀, hr₀_s⟩ : s.val)))
    rw [← Nat.card_congr (Equiv.subtypeEquivRight h_iff), hm_card] at h1
    exact h1.symm

/-- In a circle geometry of finite order $q$, every $i$-th parallel class is finite. -/
lemma HasOrder.finite_parallelClass {q : ℕ} (hq : CG.HasOrder q)
    (hCG : CG.IsCircleGeometry) (i : Fin ρ) (s : CG.ParallelClass i) : Finite s.val := by
  have := hq.2; have := hCG.rho_le_two
  exact Nat.finite_of_card_ne_zero (by rw [hq.card_parallelClass hCG i s]; omega)

/-- Every circle geometry of finite order $q$ has a finite point set $P$. -/
theorem HasOrder.finite_point {q : ℕ} (hq : CG.HasOrder q)
    (hCG : CG.IsCircleGeometry) : Finite P := by
  obtain ⟨c₀⟩ := hCG.nonempty_circle
  obtain ⟨p, _, _, _, _, _, _, _, _⟩ := hCG.exists_three_mem_circleSet c₀
  have hfin_np : Finite (CG.DerivedPoint p) := hq.finite_derivedPoint hCG p
  rw [CG.derivedPoint_def] at hfin_np
  have hfin_p : Finite { x : P // CG.Parallel p x } := by
    have hρ := hCG.rho_le_two
    rcases (by omega : ρ = 0 ∨ 1 ≤ ρ) with rfl | hρ1
    · exact Finite.of_injective (fun _ : { x : P // CG.Parallel p x } ↦ ())
        fun x y _ ↦ Subtype.ext (((parallel_zero_iff CG).mp x.property).symm.trans
          ((parallel_zero_iff CG).mp y.property))
    · classical
      have (i : Fin ρ) : Fintype (CG.mkParallelClass i p).val :=
        @Fintype.ofFinite _ (hq.finite_parallelClass hCG i (CG.mkParallelClass i p))
      refine Finite.of_surjective (fun ix : (Σ i : Fin ρ, (CG.mkParallelClass i p).val) ↦
        (⟨ix.2.val, Or.inr ⟨ix.1, ix.2.property⟩⟩ : { x : P // CG.Parallel p x })) fun ⟨x, hx⟩ ↦ ?_
      obtain ⟨i, hi⟩ := (hCG.parallel_iff_exists_rel hρ1).mp hx
      exact ⟨⟨i, ⟨x, by simpa using hi⟩⟩, rfl⟩
  classical
  let _ : Fintype { x : P // CG.Parallel p x } := Fintype.ofFinite _
  let _ : Fintype { x : P // ¬ CG.Parallel p x } := Fintype.ofFinite _
  exact Finite.of_equiv _ (Equiv.sumCompl (CG.Parallel p))

/-- Every circle geometry of finite order $q$ has a finite circle set $C$. -/
theorem HasOrder.finite_circle {q : ℕ} (hq : CG.HasOrder q)
    (hCG : CG.IsCircleGeometry) : Finite C := by
  have := hq.finite_point hCG; exact Finite.of_injective CG.circleSet hCG.circleSet_injective

/-- In any circle geometry, any three pairwise non-parallel points lie on $1$ common circle. -/
theorem IsCircleGeometry.card_circles_through_triple (hCG : CG.IsCircleGeometry)
    {p₁ p₂ p₃ : P} (h₁₂ : ¬ CG.Parallel p₁ p₂) (h₁₃ : ¬ CG.Parallel p₁ p₃)
    (h₂₃ : ¬ CG.Parallel p₂ p₃) :
    Nat.card { c : C // p₁ ∈ CG.circleSet c ∧ p₂ ∈ CG.circleSet c ∧ p₃ ∈ CG.circleSet c } = 1 := by
  have : Unique { c : C // p₁ ∈ CG.circleSet c ∧ p₂ ∈ CG.circleSet c ∧ p₃ ∈ CG.circleSet c } :=
    { default := ⟨CG.circleOfThree hCG h₁₂ h₁₃ h₂₃, CG.first_mem_circleOfThree hCG h₁₂ h₁₃ h₂₃,
        CG.second_mem_circleOfThree hCG h₁₂ h₁₃ h₂₃, CG.third_mem_circleOfThree hCG h₁₂ h₁₃ h₂₃⟩
      uniq := fun c ↦ Subtype.ext
        (CG.eq_circleOfThree_of_mem hCG h₁₂ h₁₃ h₂₃ c.property.1 c.property.2.1 c.property.2.2) }
  exact Nat.card_unique

/-- In a circle geometry of order $q$, any two non-parallel points lie on $q + 1 - \rho$ circles. -/
theorem HasOrder.card_circles_through_pair {q : ℕ} (hq : CG.HasOrder q)
    (hCG : CG.IsCircleGeometry) {p₁ p₂ : P} (hnp : ¬ CG.Parallel p₁ p₂) :
    Nat.card { c : C // p₁ ∈ CG.circleSet c ∧ p₂ ∈ CG.circleSet c } = q + 1 - ρ := by
  let _ := affinePlane_derived hCG p₁
  have : Finite (CG.DerivedLine p₁) := hq.finite_derivedLine hCG p₁
  let q₂ : CG.DerivedPoint p₁ := ⟨p₂, hnp⟩
  have htot : Nat.card { m : CG.DerivedLine p₁ // q₂ ∈ CG.derivedLineSet p₁ m } = q + 1 := by
    simpa only [Configuration.lineCount, mem_derivedLine_iff, hq.affineOrder_derived hCG p₁] using
      Configuration.AffinePlane.lineCount_eq (L := CG.DerivedLine p₁) q₂
  let e : { m : CG.DerivedLine p₁ // q₂ ∈ CG.derivedLineSet p₁ m } ≃
      Fin ρ ⊕ { c : C // p₁ ∈ CG.circleSet c ∧ p₂ ∈ CG.circleSet c } :=
    { toFun := fun ⟨m, hm⟩ ↦ match m, hm with
        | Sum.inl ⟨i, _⟩, _ => Sum.inl i
        | Sum.inr c, hm => Sum.inr ⟨c.val, c.property, hm⟩
      invFun := fun
        | Sum.inl i => ⟨Sum.inl ⟨i, ⟨CG.mkParallelClass i p₂,
            fun hp ↦ hnp (Or.inr ⟨i, hCG.rel_symm hp⟩)⟩⟩,
          hCG.mem_parallelClassOf_self i p₂⟩
        | Sum.inr c => ⟨Sum.inr ⟨c.val, c.property.1⟩, c.property.2⟩
      left_inv := fun ⟨m, hm⟩ ↦ by
        rcases m with ⟨i, s⟩ | ⟨c, hc⟩
        · apply Subtype.ext; dsimp only
          have hs : (⟨CG.mkParallelClass i p₂, fun hp ↦ hnp (Or.inr ⟨i, hCG.rel_symm hp⟩)⟩ :
              { s : CG.ParallelClass i // p₁ ∉ s.val }) = s :=
            Subtype.ext (hCG.eq_mkParallelClass_of_mem hm).symm
          exact congrArg Sum.inl (Sigma.ext rfl (heq_of_eq hs))
        · rfl
      right_inv := fun x ↦ by rcases x with i | c <;> rfl }
  have := hq.finite_circle hCG
  rw [Nat.card_congr e, Nat.card_sum, Nat.card_fin] at htot; omega

/-- In a circle geometry of order $q$, every point lies on $q(q + 1 - \rho)$ circles. -/
theorem HasOrder.card_circles_through_point {q : ℕ} (hq : CG.HasOrder q)
    (hCG : CG.IsCircleGeometry) (p : P) :
    Nat.card { c : C // p ∈ CG.circleSet c } = q * (q + 1 - ρ) := by
  let _ := affinePlane_derived hCG p
  have : Finite (CG.DerivedPoint p) := hq.finite_derivedPoint hCG p
  have : Finite (CG.DerivedLine p) := hq.finite_derivedLine hCG p
  have htot : Nat.card (CG.DerivedLine p) = q * (q + 1) := by
    simpa only [hq.affineOrder_derived hCG p] using
      Configuration.AffinePlane.card_lines_eq (CG.DerivedPoint p) (CG.DerivedLine p)
  have := hq.finite_point hCG; have := hq.finite_circle hCG
  have (i : Fin ρ) : Finite (CG.ParallelClass i) :=
    Nat.finite_of_card_ne_zero (by rw [hq.card_parallelClass_type hCG i]; omega)
  classical
  cases nonempty_fintype C
  have (i : Fin ρ) : Fintype (CG.ParallelClass i) := Fintype.ofFinite _
  have hpar_sub (i : Fin ρ) : Fintype.card { s : CG.ParallelClass i // p ∉ s.val } = q := by
    have heq : { s : CG.ParallelClass i // p ∉ s.val } ≃
        { s : CG.ParallelClass i // s ≠ CG.mkParallelClass i p } :=
      Equiv.subtypeEquivRight fun s ↦ not_congr
        ⟨hCG.eq_mkParallelClass_of_mem, fun hs ↦ hs ▸ by simp [hCG.mem_parallelClassOf_self i p]⟩
    rw [Fintype.card_congr heq, ← Nat.card_eq_fintype_card]
    have h1 : Nat.card { s : CG.ParallelClass i // s ≠ CG.mkParallelClass i p } + 1 =
        Nat.card (CG.ParallelClass i) :=
      Finite.card_option.symm.trans
        (Nat.card_congr (Equiv.optionSubtypeNe (CG.mkParallelClass i p)))
    rw [hq.card_parallelClass_type hCG i] at h1; omega
  rw [CG.derivedLine_def, Nat.card_sum, Nat.card_eq_fintype_card (α := Σ i : Fin ρ, _),
    Fintype.card_sigma, Finset.sum_const_nat fun i _ ↦ hpar_sub i, Finset.card_fin] at htot
  have hρ := hCG.rho_le_two; have hq2 := hq.2
  have hmul : ρ * q + q * (q + 1 - ρ) = q * (q + 1) := by
    rcases (by omega : ρ = 0 ∨ ρ = 1 ∨ ρ = 2) with rfl | rfl | rfl
    · simp
    · simp; ring
    · rw [(by omega : q + 1 - 2 = q - 1)]
      calc 2 * q + q * (q - 1) = q * (q - 1) + q * 2 := by ring
      _ = q * (q - 1 + 2) := (Nat.mul_add q (q - 1) 2).symm
      _ = q * (q + 1) := congrArg (q * ·) (by omega)
  omega

/-- Signed polynomial form $q^2 + (1 - \rho) q$ for the number of circles through a point. -/
theorem HasOrder.intCast_card_circles_through_point {q : ℕ} (hq : CG.HasOrder q)
    (hCG : CG.IsCircleGeometry) (p : P) :
    (Nat.card { c : C // p ∈ CG.circleSet c } : ℤ) = (q : ℤ) ^ 2 + (1 - ρ) * q := by
  rw [hq.card_circles_through_point hCG p]
  have hρ := hCG.rho_le_two; have := hq.2
  rcases (by omega : ρ = 0 ∨ ρ = 1 ∨ ρ = 2) with rfl | rfl | rfl <;>
    push_cast [(by omega : 1 ≤ q)] <;> ring

/-- Decomposition of $|P|$ into points parallel to $p$ plus the $q^2$ points of the residue at
$p$. -/
lemma HasOrder.card_point_eq_add_parallel {q : ℕ} (hq : CG.HasOrder q)
    (hCG : CG.IsCircleGeometry) (p : P) :
    Nat.card P = Nat.card { x : P // CG.Parallel p x } + q ^ 2 := by
  have := hq.finite_point hCG
  let _ := affinePlane_derived hCG p
  have : Finite (CG.DerivedPoint p) := hq.finite_derivedPoint hCG p
  have : Finite (CG.DerivedLine p) := hq.finite_derivedLine hCG p
  have hder : Nat.card (CG.DerivedPoint p) = q ^ 2 := by
    simpa only [hq.affineOrder_derived hCG p] using
      Configuration.AffinePlane.card_points_eq (CG.DerivedPoint p) (CG.DerivedLine p)
  rw [CG.derivedPoint_def] at hder
  classical
  rw [← hder, ← Nat.card_sum]; exact Nat.card_congr (Equiv.sumCompl (CG.Parallel p)).symm

/-- A Möbius plane ($\rho = 0$) of order $q$ has $q^2 + 1$ points. -/
theorem HasOrder.card_point_zero {q : ℕ} (hq : CG.HasOrder q) (hCG : CG.IsCircleGeometry)
    (hρ : ρ = 0) : Nat.card P = q ^ 2 + 1 := by
  subst hρ; obtain ⟨c₀⟩ := hCG.nonempty_circle
  obtain ⟨p, _, _, _, _, _, _, _, _⟩ := hCG.exists_three_mem_circleSet c₀
  have hpar : Nat.card { x : P // CG.Parallel p x } = 1 := by
    have : Unique { x : P // CG.Parallel p x } :=
      ⟨⟨p, CG.parallel_self p⟩, fun x ↦ Subtype.ext ((parallel_zero_iff CG).mp x.property).symm⟩
    exact Nat.card_unique
  rw [hq.card_point_eq_add_parallel hCG p, hpar, add_comm]

/-- A Laguerre plane ($\rho = 1$) of order $q$ has $q(q + 1)$ points. -/
theorem HasOrder.card_point_one {q : ℕ} (hq : CG.HasOrder q) (hCG : CG.IsCircleGeometry)
    (hρ : ρ = 1) : Nat.card P = q * (q + 1) := by
  subst hρ; obtain ⟨c₀⟩ := hCG.nonempty_circle
  obtain ⟨p, _, _, _, _, _, _, _, _⟩ := hCG.exists_three_mem_circleSet c₀
  have heq : { x : P // CG.Parallel p x } ≃ (CG.mkParallelClass 0 p).val :=
    Equiv.subtypeEquivRight fun x ↦ (hCG.parallel_iff_exists_rel le_rfl).trans
      ⟨fun ⟨i, hi⟩ ↦ by simpa [Subsingleton.elim i 0] using hi, fun h ↦ ⟨0, by simpa using h⟩⟩
  have hpar : Nat.card { x : P // CG.Parallel p x } = q := by
    rw [Nat.card_congr heq, hq.card_parallelClass hCG 0 (CG.mkParallelClass 0 p)]; omega
  rw [hq.card_point_eq_add_parallel hCG p, hpar]; ring

/-- A Minkowski plane ($\rho = 2$) of order $q$ has $(q + 1)^2$ points. -/
theorem HasOrder.card_point_two {q : ℕ} (hq : CG.HasOrder q) (hCG : CG.IsCircleGeometry)
    (hρ : ρ = 2) : Nat.card P = (q + 1) ^ 2 := by
  subst hρ; obtain ⟨c₀⟩ := hCG.nonempty_circle
  obtain ⟨p, _, _, _, _, _, _, _, _⟩ := hCG.exists_three_mem_circleSet c₀
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  let s₀ := CG.mkParallelClass 0 p; let s₁ := CG.mkParallelClass 1 p
  have hs₀ : Nat.card s₀.val = q + 1 := by rw [hq.card_parallelClass hCG 0 s₀]; omega
  have hp1 : p ∈ s₁.val := by simp [s₁, hCG.mem_parallelClassOf_self 1 p]
  have hs₁_ne : Nat.card { x : s₁.val // x ≠ ⟨p, hp1⟩ } = q := by
    have := hq.finite_parallelClass hCG 1 s₁
    classical
    have h1 : Nat.card { x : s₁.val // x ≠ ⟨p, hp1⟩ } + 1 = Nat.card s₁.val :=
      Finite.card_option.symm.trans (Nat.card_congr (Equiv.optionSubtypeNe (⟨p, hp1⟩ : s₁.val)))
    rw [hq.card_parallelClass hCG 1 s₁] at h1; omega
  classical
  let e2 : { x : P // CG.Parallel p x } ≃ s₀.val ⊕ { x : s₁.val // x ≠ ⟨p, hp1⟩ } :=
    { toFun := fun x ↦ if h0 : CG.Rel 0 p x.val then Sum.inl ⟨x.val, by simpa [s₀] using h0⟩
        else Sum.inr ⟨⟨x.val, by
          obtain ⟨i, hi⟩ := (hCG.parallel_iff_exists_rel (by decide)).mp x.property
          fin_cases i; · exact (h0 hi).elim
          · simpa [s₁] using hi⟩,
          fun hp ↦ h0 (congrArg Subtype.val hp ▸ hCG.rel_refl 0 p)⟩
      invFun := fun
        | Sum.inl x => ⟨x.val, Or.inr ⟨0, x.property⟩⟩
        | Sum.inr x => ⟨x.val.val, Or.inr ⟨1, x.val.property⟩⟩
      left_inv := fun _ ↦ by dsimp only; split_ifs <;> rfl
      right_inv := fun y ↦ by
        rcases y with x | x
        · have hx0 : CG.Rel 0 p x.val := by simpa [s₀] using x.property
          rw [CG.rel_iff] at hx0; simp [hx0]
        · have hnot0 : ¬ CG.Rel 0 p x.val.val := fun h0 ↦ x.property (Subtype.ext
            ((CG.eq_classInter_of_mem hCG h01 (s₁ := s₀) (s₂ := s₁)
              (by simpa [s₀] using h0) x.val.property).trans
             (CG.eq_classInter_of_mem hCG h01 (s₁ := s₀) (s₂ := s₁)
               (hCG.rel_refl 0 p) hp1).symm))
          rw [CG.rel_iff] at hnot0; simp [hnot0] }
  have := hq.finite_parallelClass hCG 0 s₀; have := hq.finite_parallelClass hCG 1 s₁
  rw [hq.card_point_eq_add_parallel hCG p, Nat.card_congr e2, Nat.card_sum, hs₀, hs₁_ne]; ring

/-- Unified cleared-denominator identity $(q + 1 - \rho) |P| = (q^2 + 1 - \rho)(q + 1)$ for any
circle geometry of order $q$. -/
theorem HasOrder.mul_card_point {q : ℕ} (hq : CG.HasOrder q) (hCG : CG.IsCircleGeometry) :
    (q + 1 - ρ) * Nat.card P = (q ^ 2 + 1 - ρ) * (q + 1) := by
  have hρ := hCG.rho_le_two; have hq2 := hq.two_le
  have hsq : 4 ≤ q ^ 2 := by rw [sq]; exact Nat.mul_le_mul hq2 hq2
  rcases (by omega : ρ = 0 ∨ ρ = 1 ∨ ρ = 2) with rfl | rfl | rfl
  · rw [hq.card_point_zero hCG rfl]; simp; ring
  · rw [hq.card_point_one hCG rfl]; simp; ring
  · rw [hq.card_point_two hCG rfl, (by omega : q + 1 - 2 = q - 1),
      (by omega : q ^ 2 + 1 - 2 = q ^ 2 - 1 ^ 2), Nat.sq_sub_sq]; ring

/-- Unified natural-number division formula $|P| = (q^2 + 1 - \rho)(q + 1) / (q + 1 - \rho)$ for
the number of points of a circle geometry of order $q$. -/
theorem HasOrder.card_point {q : ℕ} (hq : CG.HasOrder q) (hCG : CG.IsCircleGeometry) :
    Nat.card P = (q ^ 2 + 1 - ρ) * (q + 1) / (q + 1 - ρ) := by
  have := hq.2; have := hCG.rho_le_two
  exact Nat.eq_div_of_mul_eq_right (by omega) (hq.mul_card_point hCG)

/-- Unified rational point-count formula
$(|P| : \mathbb{Q}) = ((q : \mathbb{Q})^2 + 1 - \rho)(q + 1) / (q + 1 - \rho)$. -/
theorem HasOrder.ratCast_card_point {q : ℕ} (hq : CG.HasOrder q) (hCG : CG.IsCircleGeometry) :
    (Nat.card P : ℚ) = ((q : ℚ) ^ 2 + 1 - ρ) * (q + 1) / (q + 1 - ρ) := by
  have h := congrArg (Nat.cast (R := ℚ)) (hq.mul_card_point hCG)
  have hρ := hCG.rho_le_two; have hq2 := hq.2
  have hsq : ρ ≤ q ^ 2 + 1 := by have : 4 ≤ q ^ 2 := sq q ▸ Nat.mul_le_mul hq2 hq2; omega
  push_cast [(by omega : ρ ≤ q + 1), hsq] at h
  have hpos : (0 : ℚ) < (q + 1 - ρ : ℕ) := by exact_mod_cast (by omega : 0 < q + 1 - ρ)
  rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one] at hpos
  rw [eq_div_iff (ne_of_gt hpos), mul_comm]
  simpa [add_sub_assoc] using h

/-- Unified circle-count formula $|C| = q(q^2 + 1 - \rho)$ for any circle geometry of order $q$. -/
theorem HasOrder.card_circle {q : ℕ} (hq : CG.HasOrder q) (hCG : CG.IsCircleGeometry) :
    Nat.card C = q * (q ^ 2 + 1 - ρ) := by
  have := hq.finite_point hCG; have := hq.finite_circle hCG
  classical
  cases nonempty_fintype P; cases nonempty_fintype C
  let e : (Σ p : P, { c : C // p ∈ CG.circleSet c }) ≃ Σ c : C, CG.circleSet c :=
    ⟨fun ⟨p, c⟩ ↦ ⟨c.val, ⟨p, c.property⟩⟩, fun ⟨c, p⟩ ↦ ⟨p.val, ⟨c, p.property⟩⟩,
      fun _ ↦ rfl, fun _ ↦ rfl⟩
  have hp_fib (p : P) : Fintype.card { c : C // p ∈ CG.circleSet c } = q * (q + 1 - ρ) := by
    rw [← Nat.card_eq_fintype_card]; exact hq.card_circles_through_point hCG p
  have hc_fib (c : C) : Fintype.card (CG.circleSet c) = q + 1 := by
    rw [← Nat.card_eq_fintype_card]; exact hq.1 c
  have hflags := Fintype.card_congr e
  rw [Fintype.card_sigma, Fintype.card_sigma, Finset.sum_const_nat fun p _ ↦ hp_fib p,
    Finset.sum_const_nat fun c _ ↦ hc_fib c, Finset.card_univ, Finset.card_univ] at hflags
  rw [Nat.card_eq_fintype_card]
  have hm := hq.mul_card_point hCG; rw [Nat.card_eq_fintype_card] at hm
  refine Nat.eq_of_mul_eq_mul_right (by omega : 0 < q + 1) ?_
  calc Fintype.card C * (q + 1) = Fintype.card P * (q * (q + 1 - ρ)) := hflags.symm
  _ = q * ((q + 1 - ρ) * Fintype.card P) := by ring
  _ = q * ((q ^ 2 + 1 - ρ) * (q + 1)) := by rw [hm]
  _ = q * (q ^ 2 + 1 - ρ) * (q + 1) := by ring

/-- Signed polynomial form $(|C| : \mathbb{Z}) = q^3 + (1 - \rho) q$ for the number of circles of
a circle geometry of order $q$. -/
theorem HasOrder.intCast_card_circle {q : ℕ} (hq : CG.HasOrder q) (hCG : CG.IsCircleGeometry) :
    (Nat.card C : ℤ) = (q : ℤ) ^ 3 + (1 - ρ) * q := by
  rw [hq.card_circle hCG]
  have hρ := hCG.rho_le_two; have hq2 := hq.2
  have hsq : ρ ≤ q ^ 2 + 1 := by have : 4 ≤ q ^ 2 := sq q ▸ Nat.mul_le_mul hq2 hq2; omega
  push_cast [hsq]; ring

private lemma not_parallel_derived_inl_inr (hCG : CG.IsCircleGeometry) {p : P}
    (i : Fin ρ) (s : { s : CG.ParallelClass i // p ∉ s.val })
    (c : { c : C // p ∈ CG.circleSet c }) :
    ¬ Configuration.Parallel (CG.DerivedPoint p) (L := CG.DerivedLine p)
      (Sum.inl ⟨i, s⟩) (Sum.inr c) := by
  rintro (heq | hdisj); · nomatch heq
  obtain ⟨q, hqc, hqs⟩ := derivedLineSet_inr_inter_inl_nonempty hCG c i s
  exact hdisj q ⟨hqs, hqc⟩

/-- Given a circle $c$ and a point $p \in c$ in a circle geometry of order $q$, exactly $q - 1$
circles are tangent to $c$ at $p$. -/
theorem HasOrder.card_tangentAt {q : ℕ} (hq : CG.HasOrder q) (hCG : CG.IsCircleGeometry)
    {c : C} {p : P} (hpc : p ∈ CG.circleSet c) :
    Nat.card { c' : C // CG.TangentAt c' c p } = q - 1 := by
  let _ := affinePlane_derived hCG p
  have : Finite (CG.DerivedLine p) := hq.finite_derivedLine hCG p
  let e : { c' : C // CG.TangentAt c' c p } ≃
      { m' : { m' : CG.DerivedLine p //
          Configuration.Parallel (CG.DerivedPoint p) m' (Sum.inr ⟨c, hpc⟩) } //
        m' ≠ ⟨Sum.inr ⟨c, hpc⟩, Configuration.Parallel.refl _⟩ } :=
    { toFun := fun ⟨c', htan⟩ ↦
        have ht := CG.tangentAt_iff.mp htan
        ⟨⟨Sum.inr ⟨c', ht.1⟩, Or.inr fun r ⟨hr₁, hr₂⟩ ↦
          Set.eq_empty_iff_forall_notMem.mp
            ((derivedLineSet_inr_inter_inr_eq_empty_iff hCG ⟨c', ht.1⟩ ⟨c, hpc⟩).mpr ht.2.2)
            r ⟨hr₁, hr₂⟩⟩,
        fun h ↦ by
          have hsum_eq : (Sum.inr ⟨c', ht.1⟩ : CG.DerivedLine p) = Sum.inr ⟨c, hpc⟩ :=
            congrArg Subtype.val h
          injection hsum_eq with h1
          have hc_eq : c' = c := congrArg Subtype.val h1; subst hc_eq
          obtain ⟨a, b, _, ha, hb, _, hab, _, _⟩ := hCG.exists_three_mem_circleSet c'
          have ha_eq : a = p := Set.mem_singleton_iff.mp (ht.2.2 ▸ ⟨ha, ha⟩)
          have hb_eq : b = p := Set.mem_singleton_iff.mp (ht.2.2 ▸ ⟨hb, hb⟩)
          exact hab (ha_eq.trans hb_eq.symm)⟩
      invFun := fun ⟨⟨m', hpar⟩, hne⟩ ↦ match m', hpar, hne with
        | Sum.inl ⟨i, s⟩, hpar, _ =>
            (not_parallel_derived_inl_inr hCG i s ⟨c, hpc⟩ hpar).elim
        | Sum.inr c', hpar, hne => ⟨c'.val, CG.tangentAt_iff.mpr ⟨c'.property, hpc,
            (derivedLineSet_inr_inter_inr_eq_empty_iff hCG c' ⟨c, hpc⟩).mp
              (Set.eq_empty_iff_forall_notMem.mpr
                (hpar.resolve_left fun heq ↦ hne (Subtype.ext heq)))⟩⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨⟨m', hpar⟩, _⟩ ↦ by
        rcases m' with ⟨i, s⟩ | c'
        · exact (not_parallel_derived_inl_inr hCG i s ⟨c, hpc⟩ hpar).elim
        · rfl }
  rw [Nat.card_congr e]
  classical
  have h1 : Nat.card { x : { m' : CG.DerivedLine p //
        Configuration.Parallel (CG.DerivedPoint p) m' (Sum.inr ⟨c, hpc⟩) } //
        x ≠ ⟨Sum.inr ⟨c, hpc⟩, Configuration.Parallel.refl _⟩ } + 1 =
      Nat.card { m' : CG.DerivedLine p //
        Configuration.Parallel (CG.DerivedPoint p) m' (Sum.inr ⟨c, hpc⟩) } :=
    Finite.card_option.symm.trans (Nat.card_congr (Equiv.optionSubtypeNe
      (⟨Sum.inr ⟨c, hpc⟩, Configuration.Parallel.refl _⟩ :
        { m' : CG.DerivedLine p //
          Configuration.Parallel (CG.DerivedPoint p) m' (Sum.inr ⟨c, hpc⟩) })))
  rw [Configuration.AffinePlane.card_parallelClass_eq (P := CG.DerivedPoint p)
      (L := CG.DerivedLine p) (Sum.inr ⟨c, hpc⟩),
    hq.affineOrder_derived hCG p] at h1
  have := hq.2; omega

/-- Given any circle $c$ in a circle geometry of order $q$, the total number of circles tangent
to $c$ (meeting $c$ in a single point) is $q^2 - 1$. -/
theorem HasOrder.card_tangent_circles {q : ℕ} (hq : CG.HasOrder q) (hCG : CG.IsCircleGeometry)
    (c : C) : Nat.card { c' : C // ∃ p : P, CG.TangentAt c' c p } = q ^ 2 - 1 := by
  have := hq.finite_point hCG; have := hq.finite_circle hCG
  classical
  cases nonempty_fintype P; cases nonempty_fintype C
  let f : { c' : C // ∃ p : P, CG.TangentAt c' c p } → CG.circleSet c :=
    fun ⟨_, hex⟩ ↦ ⟨hex.choose, (CG.tangentAt_iff.mp hex.choose_spec).2.1⟩
  have hfib (p : CG.circleSet c) :
      Fintype.card { x : { c' : C // ∃ p : P, CG.TangentAt c' c p } // f x = p } = q - 1 := by
    let efib : { x : { c' : C // ∃ p : P, CG.TangentAt c' c p } // f x = p } ≃
        { c' : C // CG.TangentAt c' c p.val } :=
      { toFun := fun ⟨⟨c', hex⟩, hfp⟩ ↦
          ⟨c', (congrArg Subtype.val hfp : hex.choose = p.val) ▸ hex.choose_spec⟩
        invFun := fun ⟨c', htan⟩ ↦ ⟨⟨c', p.val, htan⟩, Subtype.ext (by
          have hex : ∃ q : P, CG.TangentAt c' c q := ⟨p.val, htan⟩
          have ht := CG.tangentAt_iff.mp hex.choose_spec
          have hmem : hex.choose ∈ CG.circleSet c' ∩ CG.circleSet c := ⟨ht.1, ht.2.1⟩
          rwa [(CG.tangentAt_iff.mp htan).2.2, Set.mem_singleton_iff] at hmem)⟩
        left_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl)
        right_inv := fun _ ↦ Subtype.ext rfl }
    rw [Fintype.card_congr efib, ← Nat.card_eq_fintype_card]
    exact hq.card_tangentAt hCG p.property
  have hbase : Fintype.card (CG.circleSet c) = q + 1 := by
    rw [← Nat.card_eq_fintype_card]; exact hq.1 c
  rw [Nat.card_eq_fintype_card, Fintype.card_congr (Equiv.sigmaFiberEquiv f).symm,
    Fintype.card_sigma, Finset.sum_const_nat fun p _ ↦ hfib p, Finset.card_univ, hbase,
    ← Nat.sq_sub_sq q 1, one_pow]

/-- `CircleGeometry.mobiusOrderTwo` has order $2$. -/
theorem mobiusOrderTwo_hasOrder : mobiusOrderTwo.HasOrder 2 :=
  ⟨fun c ↦ (Nat.card_eq_finsetCard c.val).trans c.property, le_rfl⟩

/-- Non-tautology witness: `CircleGeometry.mobiusOrderTwo` does not have order $3$. -/
theorem not_mobiusOrderTwo_hasOrder_three : ¬ mobiusOrderTwo.HasOrder 3 := fun h ↦ by
  have := isCircleGeometry_mobiusOrderTwo.existsUnique_hasOrder.unique h mobiusOrderTwo_hasOrder
  omega

/-- `CircleGeometry.laguerreOrderTwo` has order $2$. -/
theorem laguerreOrderTwo_hasOrder : laguerreOrderTwo.HasOrder 2 := by
  refine ⟨fun c ↦ ?_, le_rfl⟩
  let e : Fin 3 ≃ laguerreOrderTwo.circleSet c :=
    { toFun := fun i ↦ ⟨(i, c i), mem_laguerreOrderTwo_circleSet.mpr rfl⟩
      invFun := fun p ↦ p.val.1
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨⟨_, _⟩, hj⟩ ↦
        Subtype.ext (Prod.ext rfl (mem_laguerreOrderTwo_circleSet.mp hj).symm) }
  exact (Nat.card_congr e.symm).trans (Nat.card_fin 3)

/-- `CircleGeometry.minkowskiOrderTwo` has order $2$. -/
theorem minkowskiOrderTwo_hasOrder : minkowskiOrderTwo.HasOrder 2 := by
  refine ⟨fun σ ↦ ?_, le_rfl⟩
  let e : Fin 3 ≃ minkowskiOrderTwo.circleSet σ :=
    { toFun := fun i ↦ ⟨(i, σ i), mem_minkowskiOrderTwo_circleSet.mpr rfl⟩
      invFun := fun p ↦ p.val.1
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨⟨_, _⟩, hj⟩ ↦
        Subtype.ext (Prod.ext rfl (mem_minkowskiOrderTwo_circleSet.mp hj).symm) }
  exact (Nat.card_congr e.symm).trans (Nat.card_fin 3)
end CircleGeometry
end CircleGeometryCounting
