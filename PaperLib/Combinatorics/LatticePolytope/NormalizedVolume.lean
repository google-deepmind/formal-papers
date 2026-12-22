module

public import PaperLib.Combinatorics.LatticePolytope.Ehrhart
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Real

import Mathlib.Analysis.BoxIntegral.UnitPartition
import Mathlib.Analysis.Convex.Measure
import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.RingTheory.PowerSeries.WellKnown
import Mathlib.Tactic.Positivity

/-!
# Normalized Lattice Volume and Ehrhart Leading-Coefficient Asymptotics

This module develops the normalized lattice volume
$\mathrm{Vol}_{\mathbb{Z}}(P) = |\iota|! \cdot \mathrm{vol}(P)$ of subsets and convex bodies
$P \subseteq \mathbb{R}^\iota$ indexed by a finite coordinate type $\iota$, together with its
scaling, product, reindexing, and unimodular affine invariances; equality of Lebesgue volume on the
interior and closure of arbitrary convex sets; asymptotic lattice-point density
$\mathrm{ehr}_P(q) / q^{|\iota|} \to \mathrm{vol}(P)$ as $q \to \infty$; the rational Ehrhart
leading-coefficient limit $\mathrm{ehr}_P(q) / q^d \to h^*(P; 1) / d!$ for
$d = \dim_{\mathrm{aff}}(P)$; the fundamental identity $\mathrm{Vol}_{\mathbb{Z}}(P) = h^*(P; 1)$
for full-dimensional compact convex bodies with rational Ehrhart series; Stanley's order-polytope
normalized volume formula counting linear extensions; and concrete positive and hypothesis-sharpness
witnesses under standard Lean axioms.

## Main declarations

- `LatticePolytope.normalizedVolume`: normalized lattice volume $|\iota|! \cdot \mathrm{vol}(P)$,
  with dilation, translation, reflection, reindexing, product, and unimodular affine formulas.
- `LatticePolytope.volume_real_interior_eq_of_convex`,
  `LatticePolytope.normalizedVolume_pos_iff_affineDim_eq_card`: interior/closure volume equality
  for convex sets and full-dimensionality characterization of positive normalized volume.
- `LatticePolytope.tendsto_ehrCount_div_pow_volume`: asymptotic lattice-point density
  $\mathrm{ehr}_P(q) / q^{|\iota|} \to \mathrm{vol}(P)$ for bounded and compact convex sets.
- `LatticePolytope.tendsto_ehrCount_div_pow_eval_one_hStarPoly`,
  `LatticePolytope.normalizedVolume_eq_eval_one_hStarPoly`,
  `LatticePolytope.normalizedVolume_orderPolytope`: Ehrhart leading-coefficient asymptotics,
  $\mathrm{Vol}_{\mathbb{Z}}(P) = h^*(P; 1)$, and Stanley's order-polytope normalized volume.
- `LatticePolytope.unitSquare_eval_one_hStarPoly`,
  `LatticePolytope.singleton_zero_fin_one_sharpness`: positive and sharpness witnesses.

## References

* Congyi Luo, *A proof of the Athanasiadis-Chapoton ordinal-sum conjecture*, arXiv:2609.28507
  (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal Pointwise Polynomial Topology

namespace LatticePolytope

/-! ### Normalized lattice volume and basic invariances -/

section NormalizedVolume

/-- The normalized lattice volume $|\iota|! \cdot \mathrm{vol}(P)$ of a subset
$P \subseteq \mathbb{R}^\iota$ indexed by a finite coordinate type $\iota$, normalized so that every
unimodular lattice simplex in $\mathbb{R}^\iota$ has normalized volume $1$. -/
noncomputable def normalizedVolume {ι : Type*} [Fintype ι] (P : Set (ι → ℝ)) : ℝ :=
  ((Fintype.card ι).factorial : ℝ) * MeasureTheory.Measure.real MeasureTheory.volume P

/-- Definitional characterization of `LatticePolytope.normalizedVolume`. -/
theorem normalizedVolume_def {ι : Type*} [Fintype ι] (P : Set (ι → ℝ)) :
    normalizedVolume P =
      ((Fintype.card ι).factorial : ℝ) * MeasureTheory.Measure.real MeasureTheory.volume P := rfl

/-- The normalized lattice volume of any subset of $\mathbb{R}^\iota$ is nonnegative. -/
theorem normalizedVolume_nonneg {ι : Type*} [Fintype ι] (P : Set (ι → ℝ)) :
    0 ≤ normalizedVolume P :=
  mul_nonneg (Nat.cast_nonneg _) measureReal_nonneg

@[simp] theorem normalizedVolume_empty {ι : Type*} [Fintype ι] :
    normalizedVolume (∅ : Set (ι → ℝ)) = 0 := by
  rw [normalizedVolume_def, measureReal_empty, mul_zero]

/-- Monotonicity of `LatticePolytope.normalizedVolume` inside a bounded ambient set. -/
theorem normalizedVolume_mono {ι : Type*} [Fintype ι] {P Q : Set (ι → ℝ)}
    (hPQ : P ⊆ Q) (hQb : Bornology.IsBounded Q) :
    normalizedVolume P ≤ normalizedVolume Q := by
  rw [normalizedVolume_def, normalizedVolume_def]
  exact mul_le_mul_of_nonneg_left
    (measureReal_mono hPQ (hQb.measure_lt_top (μ := volume)).ne) (Nat.cast_nonneg _)

/-- Over an empty index type $\iota$, every nonempty subset $P \subseteq \mathbb{R}^\iota$ equals
the whole zero-dimensional space and has normalized volume $1$. -/
theorem normalizedVolume_of_isEmpty {ι : Type*} [Fintype ι] [IsEmpty ι] {P : Set (ι → ℝ)}
    (hP : P.Nonempty) : normalizedVolume P = 1 := by
  rcases hP with ⟨x₀, hx₀⟩
  have huniv : P = Set.univ := by ext x; simpa [Subsingleton.elim x x₀] using hx₀
  have hpi : (Set.univ : Set (ι → ℝ)) = Set.pi Set.univ fun _ : ι ↦ Set.univ := by ext; simp
  rw [normalizedVolume_def, huniv, Fintype.card_eq_zero, Nat.factorial_zero, Nat.cast_one, one_mul,
    Measure.real, hpi, volume_pi_pi, Finset.univ_eq_empty, Finset.prod_empty, ENNReal.toReal_one]

/-- Translation invariance of `LatticePolytope.normalizedVolume`. -/
@[simp] theorem normalizedVolume_vadd {ι : Type*} [Fintype ι] (v : ι → ℝ) (P : Set (ι → ℝ)) :
    normalizedVolume (v +ᵥ P) = normalizedVolume P := by
  rw [normalizedVolume_def, normalizedVolume_def, Measure.real, Measure.real, measure_vadd]

/-- Homogeneous scaling of `LatticePolytope.normalizedVolume` under arbitrary real scalar
multiplication: $\mathrm{Vol}_{\mathbb{Z}}(r P) = |r|^{|\iota|} \mathrm{Vol}_{\mathbb{Z}}(P)$. -/
theorem normalizedVolume_smul {ι : Type*} [Fintype ι] (P : Set (ι → ℝ)) (r : ℝ) :
    normalizedVolume (r • P) = |r| ^ Fintype.card ι * normalizedVolume P := by
  rw [normalizedVolume_def, normalizedVolume_def, Measure.real, Measure.addHaar_smul volume r P,
    Module.finrank_fintype_fun_eq_card, abs_pow, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (pow_nonneg (abs_nonneg r) _), Measure.real]
  ring

/-- Point-reflection invariance of `LatticePolytope.normalizedVolume`. -/
@[simp] theorem normalizedVolume_neg {ι : Type*} [Fintype ι] (P : Set (ι → ℝ)) :
    normalizedVolume (-P) = normalizedVolume P := by
  have hneg : -P = (-1 : ℝ) • P := by ext x; simp
  rw [hneg, normalizedVolume_smul, abs_neg, abs_one, one_pow, one_mul]

/-- Nonnegative dilation scaling of `LatticePolytope.normalizedVolume`. -/
theorem normalizedVolume_smul_of_nonneg {ι : Type*} [Fintype ι] (P : Set (ι → ℝ))
    {r : ℝ} (hr : 0 ≤ r) :
    normalizedVolume (r • P) = r ^ Fintype.card ι * normalizedVolume P := by
  rw [normalizedVolume_smul, abs_of_nonneg hr]

/-- Positive dilation scaling of `LatticePolytope.normalizedVolume`: for $r > 0$,
$\mathrm{Vol}_{\mathbb{Z}}(r P) = r^{|\iota|} \mathrm{Vol}_{\mathbb{Z}}(P)$. -/
theorem normalizedVolume_smul_of_pos {ι : Type*} [Fintype ι] (P : Set (ι → ℝ))
    {r : ℝ} (hr : 0 < r) :
    normalizedVolume (r • P) = r ^ Fintype.card ι * normalizedVolume P :=
  normalizedVolume_smul_of_nonneg P hr.le

/-- Coordinate reindexing along a bijection $e : \iota \simeq \kappa$ preserves
`LatticePolytope.normalizedVolume`. -/
theorem normalizedVolume_reindexPolytope {ι κ : Type*} [Fintype ι] [Fintype κ]
    (e : ι ≃ κ) (P : Set (ι → ℝ)) :
    normalizedVolume (reindexPolytope e P) = normalizedVolume P := by
  let f : (κ → ℝ) ≃ᵐ (ι → ℝ) := MeasurableEquiv.piCongrLeft (fun _ : ι ↦ ℝ) e.symm
  have hmp : MeasurePreserving f volume volume :=
    volume_measurePreserving_piCongrLeft (fun _ : ι ↦ ℝ) e.symm
  have hpre : reindexPolytope e P = f ⁻¹' P := by
    ext y; rw [mem_reindexPolytope, Set.mem_preimage]
    have hfy : f y = y ∘ e := funext fun i ↦ by
      simpa [f] using MeasurableEquiv.piCongrLeft_apply_apply e.symm (β := fun _ : ι ↦ ℝ) y (e i)
    rw [hfy]
  rw [normalizedVolume_def, normalizedVolume_def, Fintype.card_congr e, Measure.real, Measure.real,
    hpre, hmp.measure_preimage_equiv P]

/-- Binomial product formula for `LatticePolytope.normalizedVolume` on Cartesian products:
$\mathrm{Vol}_{\mathbb{Z}}(P \times_{\oplus} Q) =
\binom{|\iota| + |\kappa|}{|\iota|} \mathrm{Vol}_{\mathbb{Z}}(P)\, \mathrm{Vol}_{\mathbb{Z}}(Q)$. -/
theorem normalizedVolume_prodPolytope {ι κ : Type*} [Fintype ι] [Fintype κ]
    (P : Set (ι → ℝ)) (Q : Set (κ → ℝ)) :
    normalizedVolume (prodPolytope P Q) =
      ((Fintype.card ι + Fintype.card κ).choose (Fintype.card ι) : ℝ) *
        normalizedVolume P * normalizedVolume Q := by
  let f : (ι ⊕ κ → ℝ) ≃ᵐ (ι → ℝ) × (κ → ℝ) :=
    MeasurableEquiv.sumPiEquivProdPi (fun _ : ι ⊕ κ ↦ ℝ)
  have hmp : MeasurePreserving f volume (volume.prod volume) :=
    volume_measurePreserving_sumPiEquivProdPi (fun _ : ι ⊕ κ ↦ ℝ)
  have hpre : prodPolytope P Q = f ⁻¹' (P ×ˢ Q) := by ext x; rfl
  have hvol : volume.real (prodPolytope P Q) = volume.real P * volume.real Q := by
    rw [Measure.real, Measure.real, Measure.real, hpre, hmp.measure_preimage_equiv (P ×ˢ Q),
      Measure.prod_prod, ENNReal.toReal_mul]
  have hchoose : ((Fintype.card (ι ⊕ κ)).factorial : ℝ) =
      ((Fintype.card ι + Fintype.card κ).choose (Fintype.card ι) : ℝ) *
        ((Fintype.card ι).factorial : ℝ) * ((Fintype.card κ).factorial : ℝ) := by
    rw [Fintype.card_sum]
    have hnat := Nat.add_choose_mul_factorial_mul_factorial (Fintype.card κ) (Fintype.card ι)
    rw [add_comm (Fintype.card κ)] at hnat
    have hcast : (((Fintype.card ι + Fintype.card κ).choose (Fintype.card ι) *
        (Fintype.card κ).factorial * (Fintype.card ι).factorial : ℕ) : ℝ) =
        ((Fintype.card ι + Fintype.card κ).factorial : ℝ) := by exact_mod_cast hnat
    push_cast at hcast; linarith
  rw [normalizedVolume_def, normalizedVolume_def, normalizedVolume_def, hvol, hchoose]; ring

end NormalizedVolume

/-! ### Convex interior volume equality and affine dimension -/

section ConvexInteriorVolume

/-- Any subset $P \subseteq \mathbb{R}^\iota$ of affine dimension strictly smaller than $|\iota|$
has Lebesgue measure zero. -/
theorem volume_eq_zero_of_affineDim_lt {ι : Type*} [Fintype ι] {P : Set (ι → ℝ)}
    (hdim : affineDim P < Fintype.card ι) : MeasureTheory.volume P = 0 := by
  refine measure_mono_null (subset_affineSpan ℝ P)
    (Measure.addHaar_affineSubspace volume (affineSpan ℝ P) fun htop ↦ ?_)
  have hdir : vectorSpan ℝ P = ⊤ := by
    rw [← direction_affineSpan, htop, AffineSubspace.direction_top]
  rw [affineDim_def, hdir, finrank_top, Module.finrank_fintype_fun_eq_card] at hdim
  exact lt_irrefl _ hdim

/-- Any subset $P \subseteq \mathbb{R}^\iota$ of affine dimension strictly smaller than $|\iota|$
has normalized lattice volume $0$. -/
theorem normalizedVolume_eq_zero_of_affineDim_lt {ι : Type*} [Fintype ι] {P : Set (ι → ℝ)}
    (hdim : affineDim P < Fintype.card ι) : normalizedVolume P = 0 := by
  rw [normalizedVolume_def, Measure.real, volume_eq_zero_of_affineDim_lt hdim,
    ENNReal.toReal_zero, mul_zero]

/-- Adjoining a constant integer coordinate embeds $P$ into a proper affine hyperplane of
$\mathbb{R}^{\mathrm{Option}\,\iota}$, so its ambient normalized volume vanishes. -/
theorem normalizedVolume_constCoordPolytope {ι : Type*} [Fintype ι] (P : Set (ι → ℝ)) (c : ℤ) :
    normalizedVolume (constCoordPolytope P c) = 0 := by
  refine normalizedVolume_eq_zero_of_affineDim_lt ?_
  rw [affineDim_constCoordPolytope, Fintype.card_option]
  exact Nat.lt_succ_of_le (affineDim_le_card P)

/-- The Lebesgue measure of the interior of any convex subset $P \subseteq \mathbb{R}^\iota$ equals
the Lebesgue measure of $P$. -/
theorem volume_interior_eq_of_convex {ι : Type*} [Fintype ι] {P : Set (ι → ℝ)}
    (hP : Convex ℝ P) : MeasureTheory.volume (interior P) = MeasureTheory.volume P := by
  apply le_antisymm (measure_mono interior_subset)
  have hsub : P ⊆ interior P ∪ frontier P := fun x hx ↦ by
    by_cases hxi : x ∈ interior P
    · exact Or.inl hxi
    · exact Or.inr ⟨subset_closure hx, hxi⟩
  exact (measure_mono hsub).trans ((measure_union_le _ _).trans_eq
    (by rw [hP.addHaar_frontier volume, add_zero]))

/-- Real-valued Lebesgue volume of the interior of a convex subset $P \subseteq \mathbb{R}^\iota$
equals that of $P$. -/
theorem volume_real_interior_eq_of_convex {ι : Type*} [Fintype ι] {P : Set (ι → ℝ)}
    (hP : Convex ℝ P) :
    MeasureTheory.Measure.real MeasureTheory.volume (interior P) =
      MeasureTheory.Measure.real MeasureTheory.volume P := by
  rw [Measure.real, Measure.real, volume_interior_eq_of_convex hP]

/-- `LatticePolytope.normalizedVolume` of the interior of a convex set equals that of the set. -/
theorem normalizedVolume_interior_eq_of_convex {ι : Type*} [Fintype ι] {P : Set (ι → ℝ)}
    (hP : Convex ℝ P) : normalizedVolume (interior P) = normalizedVolume P := by
  rw [normalizedVolume_def, normalizedVolume_def, volume_real_interior_eq_of_convex hP]

/-- The Lebesgue measure of the closure of any convex subset $P \subseteq \mathbb{R}^\iota$ equals
the Lebesgue measure of $P$. -/
theorem volume_closure_eq_of_convex {ι : Type*} [Fintype ι] {P : Set (ι → ℝ)}
    (hP : Convex ℝ P) : MeasureTheory.volume (closure P) = MeasureTheory.volume P := by
  refine le_antisymm ?_ (measure_mono subset_closure)
  rw [closure_eq_interior_union_frontier]
  exact (measure_union_le _ _).trans_eq
    (by rw [hP.addHaar_frontier volume, add_zero, volume_interior_eq_of_convex hP])

/-- `LatticePolytope.normalizedVolume` of the closure of a convex set equals that of the set. -/
theorem normalizedVolume_closure_eq_of_convex {ι : Type*} [Fintype ι] {P : Set (ι → ℝ)}
    (hP : Convex ℝ P) : normalizedVolume (closure P) = normalizedVolume P := by
  rw [normalizedVolume_def, normalizedVolume_def, Measure.real, Measure.real,
    volume_closure_eq_of_convex hP]

/-- A nonempty convex subset $P \subseteq \mathbb{R}^\iota$ has nonempty interior if and only if it
is full-dimensional ($\dim_{\mathrm{aff}}(P) = |\iota|$). -/
theorem interior_nonempty_iff_affineDim_eq_card_of_convex {ι : Type*} [Fintype ι]
    {P : Set (ι → ℝ)} (hPn : P.Nonempty) (hP : Convex ℝ P) :
    (interior P).Nonempty ↔ affineDim P = Fintype.card ι := by
  refine ⟨affineDim_eq_card_of_nonempty_interior, fun hdim ↦ ?_⟩
  rw [hP.interior_nonempty_iff_affineSpan_eq_top, eq_top_iff]
  have hdir : (affineSpan ℝ P).direction = ⊤ := by
    rw [direction_affineSpan]; apply Submodule.eq_top_of_finrank_eq
    rw [← affineDim_def, hdim, Module.finrank_fintype_fun_eq_card]
  rcases hPn with ⟨x₀, hx₀⟩
  intro y _
  have hv : y -ᵥ x₀ ∈ (affineSpan ℝ P).direction := by rw [hdir]; trivial
  simpa only [vsub_vadd] using
    AffineSubspace.vadd_mem_of_mem_direction hv (subset_affineSpan ℝ P hx₀)

/-- A nonempty bounded convex subset $P \subseteq \mathbb{R}^\iota$ has strictly positive normalized
volume if and only if $\dim_{\mathrm{aff}}(P) = |\iota|$. -/
theorem normalizedVolume_pos_iff_affineDim_eq_card {ι : Type*} [Fintype ι]
    {P : Set (ι → ℝ)} (hPn : P.Nonempty) (hPb : Bornology.IsBounded P) (hP : Convex ℝ P) :
    0 < normalizedVolume P ↔ affineDim P = Fintype.card ι := by
  refine ⟨fun hpos ↦ ?_, fun hdim ↦ ?_⟩
  · by_contra hne
    exact hpos.ne'
      (normalizedVolume_eq_zero_of_affineDim_lt (lt_of_le_of_ne (affineDim_le_card P) hne))
  · obtain ⟨x₀, hx₀⟩ := (interior_nonempty_iff_affineDim_eq_card_of_convex hPn hP).mpr hdim
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x₀ hx₀
    have hpos_vol : 0 < volume P :=
      (Metric.measure_ball_pos volume x₀ hε).trans_le (measure_mono (hball.trans interior_subset))
    rw [normalizedVolume_def]
    exact mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos _))
      (ENNReal.toReal_pos hpos_vol.ne' (hPb.measure_lt_top (μ := volume)).ne)

end ConvexInteriorVolume

/-! ### Asymptotic lattice-point density of bounded and compact convex sets -/

section LatticeDensity

private lemma mem_stdLattice_iff_exists_intCast {ι : Type*} [Finite ι] {v : ι → ℝ} :
    v ∈ (Submodule.span ℤ (Set.range (Pi.basisFun ℝ ι)) : Set (ι → ℝ)) ↔
      ∃ z : ι → ℤ, intCast z = v := by
  have := Fintype.ofFinite ι
  rw [SetLike.mem_coe, Module.Basis.mem_span_iff_repr_mem]
  refine ⟨fun hv ↦ ?_, fun ⟨z, hzv⟩ i ↦ ⟨z i, by subst hzv; simp [Pi.basisFun_repr]⟩⟩
  choose z hz using fun i ↦ hv i
  exact ⟨z, funext fun i ↦ by rw [intCast_apply]; simpa [Pi.basisFun_repr] using hz i⟩

private lemma ehrCount_eq_natCard_inter_inv_smul {ι : Type*} [Finite ι] (P : Set (ι → ℝ))
    {q : ℕ} (hq : 0 < q) :
    ehrCount P q =
      Nat.card ↑(P ∩ (q : ℝ)⁻¹ •
        (Submodule.span ℤ (Set.range (Pi.basisFun ℝ ι)) : Set (ι → ℝ))) := by
  let L : Set (ι → ℝ) := (Submodule.span ℤ (Set.range (Pi.basisFun ℝ ι)) : Set (ι → ℝ))
  have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  let decode : ∀ y : ↑(P ∩ (q : ℝ)⁻¹ • L), ι → ℤ := fun y ↦
    (mem_stdLattice_iff_exists_intCast.mp
        ((Set.mem_inv_smul_set_iff₀ hq0 L y.val).mp y.property.2)).choose
  have hdecode : ∀ y : ↑(P ∩ (q : ℝ)⁻¹ • L), intCast (decode y) = (q : ℝ) • y.val := fun y ↦
    (mem_stdLattice_iff_exists_intCast.mp
      ((Set.mem_inv_smul_set_iff₀ hq0 L y.val).mp y.property.2)).choose_spec
  let toSub : latticeSet P q → ↑(P ∩ (q : ℝ)⁻¹ • L) := fun z ↦
    ⟨(q : ℝ)⁻¹ • intCast z.val, by
      rcases mem_latticeSet.mp z.property with ⟨x, hx, hqx⟩
      have hx_eq : x = (q : ℝ)⁻¹ • intCast z.val := funext fun i ↦ by
        have hi : (q : ℝ) * x i = (z.val i : ℝ) := congrFun hqx i
        rw [Pi.smul_apply, smul_eq_mul, intCast_apply, ← hi, inv_mul_cancel_left₀ hq0]
      exact ⟨hx_eq ▸ hx, intCast z.val, mem_stdLattice_iff_exists_intCast.mpr ⟨z.val, rfl⟩, rfl⟩⟩
  have heq : latticeSet P q ≃ ↑(P ∩ (q : ℝ)⁻¹ • L) :=
    { toFun := toSub
      invFun := fun y ↦ ⟨decode y, mem_latticeSet.mpr ⟨y.val, y.property.1, funext fun i ↦ by
        simpa only [intCast_apply] using (congrFun (hdecode y) i).symm⟩⟩
      left_inv := fun z ↦ Subtype.ext <| intCast_injective <| by
        simpa only [toSub, smul_inv_smul₀ hq0] using hdecode (toSub z)
      right_inv := fun y ↦ Subtype.ext <| by simp [toSub, hdecode y, inv_smul_smul₀ hq0] }
  rw [ehrCount_def, ← Nat.card_coe_set_eq]; exact Nat.card_congr heq

/-- For any bounded measurable subset $P \subseteq \mathbb{R}^\iota$ with null topological frontier,
the rescaled lattice-point count $\mathrm{ehr}_P(q) / q^{|\iota|}$ converges to the Lebesgue volume
$\mathrm{vol}(P)$ as $q \to \infty$. -/
theorem tendsto_ehrCount_div_pow_volume_of_frontier_null {ι : Type*} [Fintype ι]
    {P : Set (ι → ℝ)} (hPb : Bornology.IsBounded P) (hPm : MeasurableSet P)
    (hPfr : MeasureTheory.volume (frontier P) = 0) :
    Filter.Tendsto (fun q : ℕ ↦ (ehrCount P q : ℝ) / (q : ℝ) ^ Fintype.card ι)
      Filter.atTop (nhds (MeasureTheory.Measure.real MeasureTheory.volume P)) := by
  refine (tendsto_card_div_pow_atTop_volume P hPb hPm hPfr).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with q hq
  rw [ehrCount_eq_natCard_inter_inv_smul P hq]

/-- For any bounded convex subset $P \subseteq \mathbb{R}^\iota$ (not necessarily closed),
$\mathrm{ehr}_P(q) / q^{|\iota|}$ converges to $\mathrm{vol}(P)$ as $q \to \infty$. -/
theorem tendsto_ehrCount_div_pow_volume_of_isBounded {ι : Type*} [Fintype ι]
    {P : Set (ι → ℝ)} (hPb : Bornology.IsBounded P) (hPconv : Convex ℝ P) :
    Filter.Tendsto (fun q : ℕ ↦ (ehrCount P q : ℝ) / (q : ℝ) ^ Fintype.card ι)
      Filter.atTop (nhds (MeasureTheory.Measure.real MeasureTheory.volume P)) := by
  have hint_lim : Tendsto (fun q : ℕ ↦ (ehrCount (interior P) q : ℝ) / (q : ℝ) ^ Fintype.card ι)
      atTop (nhds (volume.real P)) := by
    rw [← volume_real_interior_eq_of_convex hPconv]
    exact tendsto_ehrCount_div_pow_volume_of_frontier_null (hPb.subset interior_subset)
      isOpen_interior.measurableSet
      (measure_mono_null frontier_interior_subset (hPconv.addHaar_frontier volume))
  have hcl_lim : Tendsto (fun q : ℕ ↦ (ehrCount (closure P) q : ℝ) / (q : ℝ) ^ Fintype.card ι)
      atTop (nhds (volume.real P)) := by
    have hcl_vol : volume.real (closure P) = volume.real P := by
      rw [Measure.real, Measure.real, volume_closure_eq_of_convex hPconv]
    rw [← hcl_vol]
    exact tendsto_ehrCount_div_pow_volume_of_frontier_null hPb.closure
      isClosed_closure.measurableSet
      (measure_mono_null frontier_closure_subset (hPconv.addHaar_frontier volume))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hint_lim hcl_lim
    (Eventually.of_forall fun q ↦ div_le_div_of_nonneg_right (Nat.cast_le.mpr ?_) (by positivity))
    (Eventually.of_forall fun q ↦ div_le_div_of_nonneg_right (Nat.cast_le.mpr ?_) (by positivity))
  · rw [ehrCount_def, ehrCount_def]
    exact Set.ncard_le_ncard
      (fun _ hz ↦ mem_latticeSet.mpr (Set.smul_set_mono interior_subset (mem_latticeSet.mp hz)))
      (finite_latticeSet_of_isBounded hPb q)
  · rw [ehrCount_def, ehrCount_def]
    exact Set.ncard_le_ncard
      (fun _ hz ↦ mem_latticeSet.mpr (Set.smul_set_mono subset_closure (mem_latticeSet.mp hz)))
      (finite_latticeSet_of_isBounded hPb.closure q)

/-- Asymptotic lattice-point density of compact convex sets: for every compact convex set
$P \subseteq \mathbb{R}^\iota$, $\mathrm{ehr}_P(q) / q^{|\iota|} \to \mathrm{vol}(P)$ as
$q \to \infty$. -/
theorem tendsto_ehrCount_div_pow_volume {ι : Type*} [Fintype ι] {P : Set (ι → ℝ)}
    (hPc : IsCompact P) (hPconv : Convex ℝ P) :
    Filter.Tendsto (fun q : ℕ ↦ (ehrCount P q : ℝ) / (q : ℝ) ^ Fintype.card ι)
      Filter.atTop (nhds (MeasureTheory.Measure.real MeasureTheory.volume P)) :=
  tendsto_ehrCount_div_pow_volume_of_isBounded hPc.isBounded hPconv

/-- Normalized asymptotic form: $|\iota|! \cdot \mathrm{ehr}_P(q) / q^{|\iota|}$ converges to
`LatticePolytope.normalizedVolume P` as $q \to \infty$ for every compact convex
$P \subseteq \mathbb{R}^\iota$. -/
theorem tendsto_factorial_mul_ehrCount_div_pow_normalizedVolume {ι : Type*} [Fintype ι]
    {P : Set (ι → ℝ)} (hPc : IsCompact P) (hPconv : Convex ℝ P) :
    Filter.Tendsto
      (fun q : ℕ ↦
        ((Fintype.card ι).factorial : ℝ) * (ehrCount P q : ℝ) / (q : ℝ) ^ Fintype.card ι)
      Filter.atTop (nhds (normalizedVolume P)) := by
  rw [normalizedVolume_def]
  simpa only [mul_div_assoc] using
    (tendsto_ehrCount_div_pow_volume hPc hPconv).const_mul ((Fintype.card ι).factorial : ℝ)

/-- Unimodular affine equivalences preserve `LatticePolytope.normalizedVolume` on arbitrary subsets
of $\mathbb{R}^\iota$. -/
theorem normalizedVolume_image_affineEquiv {ι κ : Type*} [Fintype ι] [Fintype κ]
    {f : (ι → ℝ) ≃ᵃ[ℝ] (κ → ℝ)} (hf : IsUnimodularAffineEquiv f) (P : Set (ι → ℝ)) :
    normalizedVolume (f '' P) = normalizedVolume P := by
  have hcard : Fintype.card ι = Fintype.card κ := by
    simpa only [Module.finrank_fintype_fun_eq_card] using LinearEquiv.finrank_eq f.linear
  let e : ι ≃ κ := Fintype.equivOfCardEq hcard
  let r : (κ → ℝ) ≃ᵃ[ℝ] (ι → ℝ) := (LinearEquiv.funCongrLeft ℝ ℝ e).toAffineEquiv
  let g : (ι → ℝ) ≃ᵃ[ℝ] (ι → ℝ) := f.trans r
  have hg_uni : IsUnimodularAffineEquiv g := by
    rw [isUnimodularAffineEquiv_iff] at hf ⊢
    refine ⟨fun z ↦ ?_, fun z ↦ ?_⟩
    · obtain ⟨w, hw⟩ := hf.1 z
      exact ⟨w ∘ e, by change r (f (intCast z)) = intCast (w ∘ e); rw [hw]; funext i; simp [r]⟩
    · obtain ⟨u, hu⟩ := hf.2 (z ∘ e.symm)
      have hr_fwd : r (intCast (z ∘ e.symm)) = intCast z := by funext; simp [r]
      have hr : r.symm (intCast z) = intCast (z ∘ e.symm) := by
        simpa using congrArg r.symm hr_fwd.symm
      exact ⟨u, by change f.symm (r.symm (intCast z)) = intCast u; rw [hr, hu]⟩
  have hreind : reindexPolytope e.symm (f '' P) = g '' P := by
    ext x; rw [mem_reindexPolytope]
    exact ⟨fun ⟨u, hu, hfu⟩ ↦ ⟨u, hu, funext fun i ↦ by simpa [g, r] using congrFun hfu (e i)⟩,
      fun ⟨u, hu, hgu⟩ ↦ ⟨u, hu, funext fun k ↦ by simpa [g, r] using congrFun hgu (e.symm k)⟩⟩
  have hg_eq : ∀ u : ι → ℝ, g u = g 0 + g.linear u := fun u ↦ by
    have h := g.toAffineMap.linear_apply_vsub u 0
    simp only [AffineEquiv.coe_toAffineMap, vsub_eq_sub, sub_zero] at h
    exact eq_add_of_sub_eq' h.symm
  have hg_apply : ∀ S : Set (ι → ℝ), g '' S = g 0 +ᵥ (g.linear.symm ⁻¹' S) := fun S ↦ by
    ext x; simp only [Set.mem_image, Set.mem_vadd_set, Set.mem_preimage, vadd_eq_add]
    exact ⟨fun ⟨y, hy, hyx⟩ ↦ ⟨g.linear y, by simpa using hy, hyx ▸ (hg_eq y).symm⟩,
      fun ⟨v, hv, hvx⟩ ↦ ⟨g.linear.symm v, hv, by rw [hg_eq, LinearEquiv.apply_symm_apply, hvx]⟩⟩
  let C : Set (ι → ℝ) := Set.pi Set.univ fun _ : ι ↦ Set.Icc (0 : ℝ) 1
  have hCc : IsCompact C := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hCconv : Convex ℝ C := convex_pi fun _ _ ↦ convex_Icc 0 1
  have hCvol : volume C = 1 := by rw [volume_pi_pi]; simp [Real.volume_Icc]
  have hCg_cont : Continuous g := by
    rw [show (g : (ι → ℝ) → (ι → ℝ)) = fun x ↦ g 0 + g.linear.toLinearMap x from funext hg_eq]
    exact continuous_const.add g.linear.toLinearMap.continuous_of_finiteDimensional
  have hCg_vol_real : volume.real (g '' C) = volume.real C :=
    tendsto_nhds_unique
      (tendsto_ehrCount_div_pow_volume (hCc.image hCg_cont) (hCconv.affine_image g.toAffineMap))
      (by simpa only [ehrCount_image_affineEquiv hg_uni C] using
        tendsto_ehrCount_div_pow_volume hCc hCconv)
  have hdet_one : ENNReal.ofReal |LinearMap.det (g.linear : (ι → ℝ) →ₗ[ℝ] (ι → ℝ))| = 1 := by
    have hvol_gC : volume (g '' C) =
        ENNReal.ofReal |LinearMap.det (g.linear : (ι → ℝ) →ₗ[ℝ] (ι → ℝ))| := by
      rw [hg_apply C, measure_vadd, Measure.addHaar_preimage_linearEquiv volume g.linear.symm C,
        LinearEquiv.symm_symm, hCvol, mul_one]
    rw [Measure.real, Measure.real, hvol_gC, hCvol, ENNReal.toReal_one,
      ENNReal.toReal_ofReal (abs_nonneg _)] at hCg_vol_real
    rw [hCg_vol_real, ENNReal.ofReal_one]
  rw [← normalizedVolume_reindexPolytope e.symm (f '' P), hreind, normalizedVolume_def,
    normalizedVolume_def, Measure.real, Measure.real, hg_apply P, measure_vadd,
    Measure.addHaar_preimage_linearEquiv volume g.linear.symm P, LinearEquiv.symm_symm, hdet_one,
    one_mul]

end LatticeDensity

/-! ### Ehrhart leading-coefficient asymptotics and $h^*(P; 1)$ formula -/

section EhrhartLeadingCoeff

private lemma poly_coe_eq_sum_range_local {d : ℕ} {h : ℝ[X]} (hdeg : h.natDegree ≤ d) :
    (h : PowerSeries ℝ) =
      ∑ j ∈ Finset.range (d + 1), PowerSeries.C (h.coeff j) * PowerSeries.X ^ j := by
  ext k; rw [Polynomial.coeff_coe, map_sum]
  by_cases hk : k < d + 1
  · rw [Finset.sum_eq_single k (fun j _ hjk ↦ by simp [hjk.symm])
      (fun hm ↦ absurd (Finset.mem_range.mpr hk) hm)]; simp
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdeg (by omega))]
    exact (Finset.sum_eq_zero fun j hj ↦ by
      have := Finset.mem_range.mp hj; simp [show k ≠ j by omega]).symm

private lemma ehrCount_eq_sum_hStarPoly_choose {ι : Type*} {P : Set (ι → ℝ)}
    (hP : HasEhrhartRationalSeries P) (q : ℕ) :
    (ehrCount P q : ℝ) =
      ∑ j ∈ Finset.range (affineDim P + 1),
        (hStarPoly P).coeff j * ((q + affineDim P - j).choose (affineDim P) : ℝ) := by
  set d := affineDim P
  have hmul : ehrhartSeries P =
      (hStarPoly P : PowerSeries ℝ) * (PowerSeries.invOneSubPow ℝ (d + 1)).val := by
    calc
      ehrhartSeries P = ((PowerSeries.invOneSubPow ℝ (d + 1)).val *
            (1 - PowerSeries.X : PowerSeries ℝ) ^ (d + 1)) * ehrhartSeries P := by
          rw [← PowerSeries.invOneSubPow_inv_eq_one_sub_pow ℝ (d + 1), Units.val_inv, one_mul]
      _ = (hStarPoly P : PowerSeries ℝ) * (PowerSeries.invOneSubPow ℝ (d + 1)).val := by
          rw [mul_assoc, hasEhrhartRationalSeries_iff.mp hP, mul_comm]
  have hq := congrArg (PowerSeries.coeff q) hmul
  rw [coeff_ehrhartSeries, poly_coe_eq_sum_range_local (natDegree_hStarPoly_le P), Finset.sum_mul,
    map_sum] at hq
  rw [hq]; refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjd : j < d + 1 := Finset.mem_range.mp hj
  rw [mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul']
  split_ifs with hjq
  · rw [PowerSeries.invOneSubPow_val_succ_eq_mk_add_choose, PowerSeries.coeff_mk,
      show d + (q - j) = q + d - j by omega]
  · simp [Nat.choose_eq_zero_of_lt (show q + d - j < d by omega)]

private lemma tendsto_shifted_choose_div_pow (d j : ℕ) :
    Tendsto (fun q : ℕ ↦ ((q + d - j).choose d : ℝ) / (q : ℝ) ^ d)
      atTop (nhds (1 / (d.factorial : ℝ))) := by
  have hp : Tendsto
      (fun q : ℕ ↦ ∏ i ∈ Finset.range d, (1 + ((d : ℝ) - (j : ℝ) - (i : ℝ)) / (q : ℝ)))
      atTop (nhds (∏ _i ∈ Finset.range d, (1 : ℝ))) :=
    tendsto_finsetProd (Finset.range d) fun i _ ↦ by
      simpa only [add_zero] using tendsto_const_nhds.add
        (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop (R := ℝ)))
  rw [Finset.prod_const_one] at hp
  have hlim : Tendsto
      (fun q : ℕ ↦
        (1 / (d.factorial : ℝ)) *
          ∏ i ∈ Finset.range d, (1 + ((d : ℝ) - (j : ℝ) - (i : ℝ)) / (q : ℝ)))
      atTop (nhds (1 / (d.factorial : ℝ))) := by
    simpa only [mul_one] using hp.const_mul (1 / (d.factorial : ℝ))
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop (j + d + 1)] with q hq
  have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hfac0 : (d.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d)
  have hdesc : (d.factorial : ℝ) * ((q + d - j).choose d : ℝ) =
      ∏ i ∈ Finset.range d, (((q + d - j - i : ℕ) : ℝ)) := by
    rw [← Nat.cast_mul, ← Nat.descFactorial_eq_factorial_mul_choose,
      Nat.descFactorial_eq_prod_range, Nat.cast_prod]
  have hpow : (q : ℝ) ^ d = ∏ _i ∈ Finset.range d, (q : ℝ) := by simp
  have hprod_eq : (∏ i ∈ Finset.range d, (1 + ((d : ℝ) - (j : ℝ) - (i : ℝ)) / (q : ℝ))) =
      (∏ i ∈ Finset.range d, (((q + d - j - i : ℕ) : ℝ))) / (q : ℝ) ^ d := by
    rw [hpow, ← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    have hi' : i < d := Finset.mem_range.mp hi
    have hsub : (q : ℝ) + (d : ℝ) - (j : ℝ) - (i : ℝ) =
        (q : ℝ) + ((d : ℝ) - (j : ℝ) - (i : ℝ)) := by ring
    rw [Nat.cast_sub (by omega : i ≤ q + d - j), Nat.cast_sub (by omega : j ≤ q + d), Nat.cast_add,
      hsub, add_div, div_self hq0]
  rw [hprod_eq, ← hdesc]; field_simp [hfac0]

/-- Leading-coefficient asymptotics of a rational Ehrhart series: for any set
$P \subseteq \mathbb{R}^\iota$ satisfying `LatticePolytope.HasEhrhartRationalSeries`,
$\mathrm{ehr}_P(q) / q^{\dim_{\mathrm{aff}}(P)} \to h^*(P; 1) / (\dim_{\mathrm{aff}}(P))!$ as
$q \to \infty$. -/
theorem tendsto_ehrCount_div_pow_eval_one_hStarPoly {ι : Type*} {P : Set (ι → ℝ)}
    (hP : HasEhrhartRationalSeries P) :
    Filter.Tendsto (fun q : ℕ ↦ (ehrCount P q : ℝ) / (q : ℝ) ^ affineDim P)
      Filter.atTop (nhds ((hStarPoly P).eval 1 / ((affineDim P).factorial : ℝ))) := by
  set d := affineDim P; set h := hStarPoly P
  have hsum := tendsto_finsetSum (Finset.range (d + 1)) fun j _ ↦
    (tendsto_shifted_choose_div_pow d j).const_mul (h.coeff j)
  have heval : h.eval 1 = ∑ j ∈ Finset.range (d + 1), h.coeff j := by
    simpa using Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (natDegree_hStarPoly_le P)) (1 : ℝ)
  rw [← Finset.sum_mul, ← heval, mul_one_div] at hsum
  refine hsum.congr fun q ↦ ?_
  rw [ehrCount_eq_sum_hStarPoly_choose hP q, Finset.sum_div]
  exact Finset.sum_congr rfl fun j _ ↦ (mul_div_assoc ..).symm

/-- Every set $P \subseteq \mathbb{R}^\iota$ with a rational Ehrhart series satisfies
$h^*(P; 1) \ge 0$. -/
theorem eval_one_hStarPoly_nonneg {ι : Type*} {P : Set (ι → ℝ)}
    (hP : HasEhrhartRationalSeries P) : 0 ≤ (hStarPoly P).eval 1 := by
  have hge : 0 ≤ (hStarPoly P).eval 1 / ((affineDim P).factorial : ℝ) :=
    ge_of_tendsto (tendsto_ehrCount_div_pow_eval_one_hStarPoly hP)
      (Eventually.of_forall fun _ ↦ by positivity)
  have hfac : (0 : ℝ) < ((affineDim P).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hmul := mul_nonneg hge hfac.le
  rwa [div_mul_cancel₀ _ hfac.ne'] at hmul

/-- Fundamental normalized volume formula: for every full-dimensional compact convex set
$P \subseteq \mathbb{R}^\iota$ ($\dim_{\mathrm{aff}}(P) = |\iota|$) with a rational Ehrhart series,
its normalized lattice volume equals $h^*(P; 1)$. -/
theorem normalizedVolume_eq_eval_one_hStarPoly {ι : Type*} [Fintype ι] {P : Set (ι → ℝ)}
    (hPc : IsCompact P) (hPconv : Convex ℝ P) (hPrat : HasEhrhartRationalSeries P)
    (hdim : affineDim P = Fintype.card ι) :
    normalizedVolume P = (hStarPoly P).eval 1 := by
  have heq : volume.real P = (hStarPoly P).eval 1 / ((Fintype.card ι).factorial : ℝ) :=
    tendsto_nhds_unique (tendsto_ehrCount_div_pow_volume hPc hPconv)
      (hdim ▸ tendsto_ehrCount_div_pow_eval_one_hStarPoly hPrat)
  rw [normalizedVolume_def, heq,
    mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))]

/-- Every nonempty full-dimensional compact convex set $P \subseteq \mathbb{R}^\iota$ with a
rational Ehrhart series has strictly positive $h^*(P; 1) > 0$. -/
theorem eval_one_hStarPoly_pos {ι : Type*} [Fintype ι] {P : Set (ι → ℝ)}
    (hPn : P.Nonempty) (hPc : IsCompact P) (hPconv : Convex ℝ P)
    (hPrat : HasEhrhartRationalSeries P) (hdim : affineDim P = Fintype.card ι) :
    0 < (hStarPoly P).eval 1 := by
  rw [← normalizedVolume_eq_eval_one_hStarPoly hPc hPconv hPrat hdim]
  exact (normalizedVolume_pos_iff_affineDim_eq_card hPn hPc.isBounded hPconv).mpr hdim


/-- Stanley's order-polytope normalized volume theorem: for any finite partial order $P$ and any
natural labeling $\omega : P \simeq \mathrm{Fin}\, |P|$, the normalized volume of
$\mathcal{O}(P)$ equals the number of linear extensions $|\mathcal{L}(P, \omega)|$. -/
theorem normalizedVolume_orderPolytope (P : Type*) [PartialOrder P] [Fintype P]
    {ω : P ≃ Fin (Fintype.card P)} (hω : Order.IsNaturalLabeling ω) :
    normalizedVolume (Order.orderPolytope P) = ((Order.jordanHolderSet P ω).card : ℝ) := by
  have hclosed : IsClosed (Order.orderPolytope P) := by
    rw [Order.orderPolytope_def, Set.ofPred_and, Set.ofPred_forall]
    refine (isClosed_iInter fun i ↦
      (isClosed_le continuous_const (continuous_apply i)).inter
        (isClosed_le (continuous_apply i) continuous_const)).inter ?_
    rw [Set.ofPred_forall]; refine isClosed_iInter fun i ↦ ?_
    rw [Set.ofPred_forall]; refine isClosed_iInter fun j ↦ ?_
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun _ ↦ isClosed_le (continuous_apply i) (continuous_apply j)
  have hcomp : IsCompact (Order.orderPolytope P) :=
    (isCompact_Icc (a := (0 : P → ℝ)) (b := 1)).of_isClosed_subset hclosed fun _ hx ↦
      ⟨fun i ↦ (Order.mem_orderPolytope.mp hx).1 i |>.1,
       fun i ↦ (Order.mem_orderPolytope.mp hx).1 i |>.2⟩
  rw [normalizedVolume_eq_eval_one_hStarPoly hcomp (Order.convex_orderPolytope P)
      (hasEhrhartRationalSeries_orderPolytope P) (affineDim_orderPolytope P),
    hStarPoly_orderPolytope, Order.orderPolytopeHStarPoly_eq_posetEulerianPoly hω,
    Order.posetEulerianPoly_def P ω, Polynomial.eval_finsetSum]
  simp

/-- The canonical chain simplex $\mathcal{O}(\mathrm{Fin}\, n) = \{x \in [0, 1]^n : x_0 \le \dots
\le x_{n-1}\}$ is unimodular: its normalized lattice volume equals $1$ for every $n \in \mathbb{N}$.
-/
theorem normalizedVolume_orderPolytope_fin (n : ℕ) :
    normalizedVolume (Order.orderPolytope (Fin n)) = 1 := by
  let e : Fin n ≃ Fin (Fintype.card (Fin n)) := finCongr (Fintype.card_fin n).symm
  have he : Order.IsNaturalLabeling e := Order.isNaturalLabeling_iff.mpr fun _ _ hij ↦ hij
  rw [normalizedVolume_orderPolytope (Fin n) he]
  have hcard : (Order.jordanHolderSet (Fin n) e).card = 1 := by
    refine Finset.card_eq_one.mpr ⟨1, ?_⟩
    ext σ; rw [Finset.mem_singleton]
    refine ⟨fun hσ ↦ ?_, fun hσ ↦ hσ ▸ Order.one_mem_jordanHolderSet_of_isNaturalLabeling he⟩
    have hsm : StrictMono (σ.symm : Fin (Fintype.card (Fin n)) → Fin (Fintype.card (Fin n))) :=
      fun a b hab ↦ by
        have hab' : e.symm a < e.symm b := hab
        simpa only [Equiv.apply_symm_apply] using Order.mem_jordanHolderSet.mp hσ hab'
    ext k
    have hk : σ.symm (σ k) = σ k := congrFun hsm.eq_id (σ k)
    rw [Equiv.symm_apply_apply] at hk; simp [hk.symm]
  rw [hcard, Nat.cast_one]

end EhrhartLeadingCoeff

/-! ### Positive and hypothesis-sharpness witnesses -/

section Witnesses

/-- Positive witness on `Fin 2 → ℝ`: the unit square $[0, 1]^2$ has normalized lattice volume
$2! \cdot 1 = 2$. -/
theorem unitSquare_normalizedVolume :
    normalizedVolume {x : Fin 2 → ℝ | ∀ i, 0 ≤ x i ∧ x i ≤ 1} = 2 := by
  have hpi : {x : Fin 2 → ℝ | ∀ i, 0 ≤ x i ∧ x i ≤ 1} =
      Set.pi Set.univ fun _ : Fin 2 ↦ Set.Icc (0 : ℝ) 1 := by
    ext x; simp only [Set.mem_ofPred_eq, Set.mem_univ_pi, Set.mem_Icc]
  rw [normalizedVolume_def, Fintype.card_fin, Measure.real, hpi, volume_pi_pi]
  simp [Real.volume_Icc]

/-- Positive witness on `Fin 2 → ℝ`: for the unit square $[0, 1]^2$, $h^*([0, 1]^2; 1) = 2$,
matching `LatticePolytope.unitSquare_normalizedVolume`. -/
theorem unitSquare_eval_one_hStarPoly :
    (hStarPoly {x : Fin 2 → ℝ | ∀ i, 0 ≤ x i ∧ x i ≤ 1}).eval 1 = 2 := by
  let S : Set (Fin 2 → ℝ) := {x | ∀ i, 0 ≤ x i ∧ x i ≤ 1}
  have hpi : S = Set.pi Set.univ fun _ : Fin 2 ↦ Set.Icc (0 : ℝ) 1 := by
    ext x; simp only [S, Set.mem_ofPred_eq, Set.mem_univ_pi, Set.mem_Icc]
  have hSc : IsCompact S := hpi.symm ▸ isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hSconv : Convex ℝ S := hpi.symm ▸ convex_pi fun _ _ ↦ convex_Icc 0 1
  have hSint : (interior S).Nonempty := by
    refine ⟨fun _ ↦ (1 / 2 : ℝ), mem_interior_iff_mem_nhds.mpr
      (Metric.mem_nhds_iff.mpr ⟨1 / 4, by norm_num, fun y hy i ↦ ?_⟩)⟩
    have hdist : |y i - 1 / 2| < 1 / 4 := lt_of_le_of_lt
      (by simpa [Real.norm_eq_abs, dist_eq_norm] using
        norm_le_pi_norm (y - fun _ : Fin 2 ↦ (1 / 2 : ℝ)) i)
      (by simpa [Metric.mem_ball, dist_eq_norm] using hy)
    constructor <;> linarith [(abs_lt.mp hdist).1, (abs_lt.mp hdist).2]
  rw [← normalizedVolume_eq_eval_one_hStarPoly hSc hSconv unitSquare_hasEhrhartRationalSeries
      (affineDim_eq_card_of_nonempty_interior hSint)]
  exact unitSquare_normalizedVolume

/-- The singleton $\{0\} \subseteq \mathbb{R}^1$ has affine dimension $0$. -/
theorem singleton_zero_fin_one_affineDim : affineDim ({0} : Set (Fin 1 → ℝ)) = 0 := by
  rw [affineDim_def, vectorSpan_singleton, finrank_bot]

/-- The singleton $\{0\} \subseteq \mathbb{R}^1$ satisfies
`LatticePolytope.HasEhrhartRationalSeries` (with constant Ehrhart polynomial $1$). -/
theorem singleton_zero_fin_one_hasEhrhartRationalSeries :
    HasEhrhartRationalSeries ({0} : Set (Fin 1 → ℝ)) := by
  rw [hasEhrhartRationalSeries_iff_exists_poly]; refine ⟨1, by simp, fun q ↦ ?_⟩
  have hset : latticeSet ({0} : Set (Fin 1 → ℝ)) q = {0} := by
    ext z; rw [mem_latticeSet, Set.smul_set_singleton, smul_zero, Set.mem_singleton_iff,
      Set.mem_singleton_iff]
    exact ⟨fun hz ↦ intCast_injective (by rw [intCast_def, intCast_zero]; exact hz),
      fun hz ↦ by rw [hz, ← intCast_def, intCast_zero]⟩
  rw [ehrCount_def, hset, Set.ncard_singleton, Nat.cast_one, Polynomial.eval_one]

/-- The singleton $\{0\} \subseteq \mathbb{R}^1$ has ambient normalized volume $0$. -/
theorem singleton_zero_fin_one_normalizedVolume :
    normalizedVolume ({0} : Set (Fin 1 → ℝ)) = 0 := by
  refine normalizedVolume_eq_zero_of_affineDim_lt ?_
  rw [singleton_zero_fin_one_affineDim, Fintype.card_fin]; exact Nat.zero_lt_one

/-- The intrinsic $h^*$-polynomial of $\{0\} \subseteq \mathbb{R}^1$ evaluates to $1$ at $1$. -/
theorem singleton_zero_fin_one_eval_one_hStarPoly :
    (hStarPoly ({0} : Set (Fin 1 → ℝ))).eval 1 = 1 := by
  have hdeg : (hStarPoly ({0} : Set (Fin 1 → ℝ))).natDegree = 0 :=
    Nat.eq_zero_of_le_zero ((natDegree_hStarPoly_le _).trans singleton_zero_fin_one_affineDim.le)
  rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg, Polynomial.eval_C,
    Polynomial.coeff_zero_eq_eval_zero, hStarPoly_def,
    eval_zero_hStarPolyAt _ (Set.singleton_nonempty 0)]

/-- Sharpness of the full-dimensionality hypothesis `affineDim P = Fintype.card ι` in
`LatticePolytope.normalizedVolume_eq_eval_one_hStarPoly`: $P = \{0\} \subseteq \mathbb{R}^1$ is
compact, convex, and satisfies `HasEhrhartRationalSeries P`, yet $\dim_{\mathrm{aff}}(P) = 0 \ne 1$
and $\mathrm{Vol}_{\mathbb{Z}}(P) = 0 \ne 1 = h^*(P; 1)$. -/
theorem singleton_zero_fin_one_sharpness :
    let P : Set (Fin 1 → ℝ) := {0}
    IsCompact P ∧ Convex ℝ P ∧ HasEhrhartRationalSeries P ∧
      affineDim P ≠ Fintype.card (Fin 1) ∧
      normalizedVolume P ≠ (hStarPoly P).eval 1 :=
  ⟨isCompact_singleton, convex_singleton 0, singleton_zero_fin_one_hasEhrhartRationalSeries,
    by rw [singleton_zero_fin_one_affineDim, Fintype.card_fin]; exact zero_ne_one,
    by rw [singleton_zero_fin_one_normalizedVolume, singleton_zero_fin_one_eval_one_hStarPoly];
       exact zero_ne_one⟩

end Witnesses

end LatticePolytope
