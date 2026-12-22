module

public import PaperLib.Optimization.MonotoneOperator.Basic
public import TauCeti.Analysis.Normed.Module.DoubleDual

import PaperLib.Topology.FixedPoint.KyFanEquilibrium
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.LinearAlgebra.Dual.Lemmas
import TauCeti.Analysis.Normed.Module.WeakSpace.SeqCompact

/-!
# Browder–Minty Surjectivity Theorem for Monotone Operators

This module proves the Browder–Minty surjectivity and bijectivity theorems for monotone,
hemicontinuous, almost coercive operators $T : B \to B^*$ on reflexive real Banach spaces,
using the Knaster–Kuratowski–Mazurkiewicz (KKM) intersection theorem in the weak topology and
Minty's monotonicity trick, together with a separable Galerkin specialization, uniqueness under
strict monotonicity, global surjectivity under coercivity, and a sharpness counterexample.

## Main declarations

- `MonotoneOperator.exists_eq_of_isMonotone_of_isHemicontinuous`: Browder–Minty existence
  theorem for monotone, hemicontinuous, almost coercive operators on reflexive real Banach
  spaces.
- `MonotoneOperator.exists_eq_of_isMonotone_of_isHemicontinuous_separable`: separable
  Galerkin specialization for bounded, monotone, hemicontinuous, almost coercive operators.
- `MonotoneOperator.existsUnique_eq_of_isStrictlyMonotone_of_isHemicontinuous`: unique
  solvability of $T u = \Gamma$ when $T$ is strictly monotone.
- `MonotoneOperator.exists_eq_of_isMonotone_of_isHemicontinuous_of_isCoercive`: global
  surjectivity $T(B) = B^*$ when $T$ is coercive.
- `MonotoneOperator.existsUnique_eq_of_isStrictlyMonotone_of_isHemicontinuous_of_isCoercive`,
  `MonotoneOperator.bijective_of_isStrictlyMonotone_of_isHemicontinuous_of_isCoercive`: unique
  solvability for every $\Gamma \in B^*$ and bijectivity of $T$.
- `MonotoneOperator.existsUnique_euclidean_eq_of_isStrictlyMonotone_of_isHemicontinuous`:
  concrete finite-dimensional specialization on `EuclideanSpace ℝ (Fin n)`.
- `MonotoneOperator.exists_isMonotone_isHemicontinuous_not_exists_eq`: sharpness counterexample on
  $\mathbb{R}$ showing that monotonicity, boundedness, and hemicontinuity without coercivity
  do not imply surjectivity.

## References

* David Cruz-Uribe, Michael Penrod, Scott Rodney, *Poincaré Inequalities and Neumann Problems
  for the Variable Exponent Setting*, arXiv:2108.09514 (2021) (source licensed under CC BY 4.0).
-/

namespace MonotoneOperator

section PrivateHelpers

open Topology

private lemma isCompact_toWeakSpace_closedBall {B : Type*}
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    (hRefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ B)) (R : ℝ) :
    IsCompact (toWeakSpace ℝ B '' Metric.closedBall (0 : B) R) := by
  rw [← Metric.isClosed_closedBall.closure_eq,
    (convex_closedBall (0 : B) R).toWeakSpace_closure ℝ]
  exact TauCeti.isCompact_closure_toWeakSpace_of_isBounded hRefl Metric.isBounded_closedBall

private lemma isClosed_preimage_browderMinty {B : Type*}
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    (T : B → StrongDual ℝ B) (Γ : StrongDual ℝ B)
    (K : Set (WeakSpace ℝ B)) (x : WeakSpace ℝ B) :
    IsClosed (((↑) : K → WeakSpace ℝ B) ⁻¹'
      {y ∈ K | 0 ≤ (T ((toWeakSpace ℝ B).symm x) - Γ)
        ((toWeakSpace ℝ B).symm x - (toWeakSpace ℝ B).symm y)}) := by
  let u : B := (toWeakSpace ℝ B).symm x
  let φ : StrongDual ℝ B := T u - Γ
  have hg : Continuous (fun z : WeakSpace ℝ B ↦ φ ((toWeakSpace ℝ B).symm z)) :=
    LinearMap.IsWeak.continuous_eval (WeakSpace.pairing ℝ B) φ
  have hpre : ((↑) : K → WeakSpace ℝ B) ⁻¹'
      {y ∈ K | 0 ≤ (T ((toWeakSpace ℝ B).symm x) - Γ)
        ((toWeakSpace ℝ B).symm x - (toWeakSpace ℝ B).symm y)} =
      (fun y : K ↦ φ ((toWeakSpace ℝ B).symm y.val)) ⁻¹' Set.Iic (φ u) := by
    ext y
    simp only [Set.mem_preimage, Set.mem_sep_iff, y.property, true_and, Set.mem_Iic,
      map_sub, sub_nonneg, u, φ]
  rw [hpre]
  exact isClosed_Iic.preimage (hg.comp continuous_subtypeVal)

private lemma isKKMMapOn_browderMinty {B : Type*}
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    {T : B → StrongDual ℝ B} (hMono : IsMonotone T) (Γ : StrongDual ℝ B)
    (K : Set (WeakSpace ℝ B)) (hK_conv : Convex ℝ K) :
    IsKKMMapOn K (fun x ↦ {y ∈ K | 0 ≤ (T ((toWeakSpace ℝ B).symm x) - Γ)
      ((toWeakSpace ℝ B).symm x - (toWeakSpace ℝ B).symm y)}) := by
  rw [isKKMMapOn_iff]
  intro A hAK _ _ y hy
  have hyK : y ∈ K := convexHull_min hAK hK_conv hy
  by_contra hy_not
  let v : B := (toWeakSpace ℝ B).symm y
  let H : Set (WeakSpace ℝ B) :=
    {z : WeakSpace ℝ B | (T v - Γ) ((toWeakSpace ℝ B).symm z - v) < 0}
  have hH_conv : Convex ℝ H := by
    intro z₁ hz₁ z₂ hz₂ a b ha hb hab
    have hz₁' : (T v - Γ) ((toWeakSpace ℝ B).symm z₁ - v) < 0 := hz₁
    have hz₂' : (T v - Γ) ((toWeakSpace ℝ B).symm z₂ - v) < 0 := hz₂
    have hlin : (T v - Γ) ((toWeakSpace ℝ B).symm (a • z₁ + b • z₂) - v) =
        a * (T v - Γ) ((toWeakSpace ℝ B).symm z₁ - v) +
        b * (T v - Γ) ((toWeakSpace ℝ B).symm z₂ - v) := by
      have hvec : (toWeakSpace ℝ B).symm (a • z₁ + b • z₂) - v =
          a • ((toWeakSpace ℝ B).symm z₁ - v) + b • ((toWeakSpace ℝ B).symm z₂ - v) := by
        calc (toWeakSpace ℝ B).symm (a • z₁ + b • z₂) - v
            = a • (toWeakSpace ℝ B).symm z₁ + b • (toWeakSpace ℝ B).symm z₂ - (a + b) • v := by
              rw [map_add, map_smul, map_smul, hab, one_smul]
          _ = a • ((toWeakSpace ℝ B).symm z₁ - v) + b • ((toWeakSpace ℝ B).symm z₂ - v) := by
              rw [add_smul, smul_sub, smul_sub]
              abel
      rw [hvec, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    change (T v - Γ) ((toWeakSpace ℝ B).symm (a • z₁ + b • z₂) - v) < 0
    rw [hlin]
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · rw [zero_add] at hab
      subst hab
      simpa using hz₂'
    · exact add_neg_of_neg_of_nonpos (mul_neg_of_pos_of_neg ha_pos hz₁')
        (mul_nonpos_of_nonneg_of_nonpos hb hz₂'.le)
  have hAH : A ⊆ H := by
    intro x hxA
    have hyFx : y ∉ ({z ∈ K | 0 ≤ (T ((toWeakSpace ℝ B).symm x) - Γ)
        ((toWeakSpace ℝ B).symm x - (toWeakSpace ℝ B).symm z)} : Set (WeakSpace ℝ B)) :=
      fun hmem ↦ hy_not (Set.mem_biUnion hxA hmem)
    have hlt_x : (T ((toWeakSpace ℝ B).symm x) - Γ) ((toWeakSpace ℝ B).symm x - v) < 0 := by
      rw [Set.mem_sep_iff, not_and] at hyFx
      exact lt_of_not_ge (hyFx hyK)
    have hmono_x : 0 ≤ (T ((toWeakSpace ℝ B).symm x) - T v) ((toWeakSpace ℝ B).symm x - v) :=
      hMono.sub_nonneg ((toWeakSpace ℝ B).symm x) v
    have hdiff : (T ((toWeakSpace ℝ B).symm x) - T v) ((toWeakSpace ℝ B).symm x - v) =
        (T ((toWeakSpace ℝ B).symm x) - Γ) ((toWeakSpace ℝ B).symm x - v) -
        (T v - Γ) ((toWeakSpace ℝ B).symm x - v) := by
      simp only [sub_apply]
      ring
    change (T v - Γ) ((toWeakSpace ℝ B).symm x - v) < 0
    linarith
  have hyH : (T v - Γ) (v - v) < 0 := convexHull_min hAH hH_conv hy
  rw [sub_self, map_zero] at hyH
  exact lt_irrefl 0 hyH

private lemma minty_dir {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    {T : B → StrongDual ℝ B} {Γ : StrongDual ℝ B} {R : ℝ} {u₀ z : B}
    (hHemi : IsHemicontinuous T)
    (hminty : ∀ w : B, ‖w‖ ≤ R → 0 ≤ (T w - Γ) (w - u₀))
    (hball : ∃ δ : ℝ, 0 < δ ∧ ∀ t ∈ Set.Ioo 0 δ, ‖u₀ + t • z‖ ≤ R) :
    0 ≤ (T u₀ - Γ) z := by
  obtain ⟨δ, hδ, ht_ball⟩ := hball
  have hc : Continuous (fun t : ℝ ↦ (T (u₀ + t • z) - Γ) z) := by
    have hT := hHemi.continuous u₀ z
    simp only [sub_apply]
    exact continuous_sub.comp₂ hT continuous_const
  have htend : Filter.Tendsto (fun t : ℝ ↦ (T (u₀ + t • z) - Γ) z)
      (nhdsWithin (0 : ℝ) (Set.Ioi (0 : ℝ))) (𝓝 ((T u₀ - Γ) z)) := by
    have h0 : (T (u₀ + (0 : ℝ) • z) - Γ) z = (T u₀ - Γ) z := by
      simp
    exact h0 ▸ hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hev : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi (0 : ℝ)), 0 ≤ (T (u₀ + t • z) - Γ) z := by
    filter_upwards [Ioo_mem_nhdsGT hδ] with t ht
    have hmem : 0 ≤ (T (u₀ + t • z) - Γ) ((u₀ + t • z) - u₀) :=
      hminty (u₀ + t • z) (ht_ball t ht)
    have hvec : (u₀ + t • z) - u₀ = t • z := by
      abel
    rw [hvec, map_smul, smul_eq_mul] at hmem
    exact nonneg_of_mul_nonneg_right hmem ht.1
  exact ge_of_tendsto htend hev

private lemma eq_of_forall_sub_nonneg {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    {T : B → StrongDual ℝ B} {Γ : StrongDual ℝ B} {u₀ : B}
    (hnonneg : ∀ z : B, 0 ≤ (T u₀ - Γ) z) : T u₀ = Γ := by
  ext z
  have h1 : 0 ≤ (T u₀ - Γ) z := hnonneg z
  have h2 : 0 ≤ (T u₀ - Γ) (-z) := hnonneg (-z)
  rw [map_neg, neg_nonneg] at h2
  have hsub : (T u₀ - Γ) z = 0 := le_antisymm h2 h1
  simpa [sub_apply, sub_eq_zero] using hsub

private lemma eq_of_minty_ball {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    {T : B → StrongDual ℝ B} {Γ : StrongDual ℝ B} {R : ℝ} {u₀ : B}
    (hHemi : IsHemicontinuous T) (hu₀_lt : ‖u₀‖ < R)
    (hminty : ∀ w : B, ‖w‖ ≤ R → 0 ≤ (T w - Γ) (w - u₀)) :
    T u₀ = Γ := by
  refine eq_of_forall_sub_nonneg fun z ↦
    minty_dir hHemi hminty ⟨(R - ‖u₀‖) / (‖z‖ + 1), div_pos (sub_pos.mpr hu₀_lt) (by positivity),
      fun t ht ↦ ?_⟩
  have hmul : t * ‖z‖ < R - ‖u₀‖ := by
    have hlt1 : t * (‖z‖ + 1) < R - ‖u₀‖ := (lt_div_iff₀ (by positivity)).mp ht.2
    have hle2 : t * ‖z‖ ≤ t * (‖z‖ + 1) :=
      mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) ht.1.le
    exact lt_of_le_of_lt hle2 hlt1
  calc ‖u₀ + t • z‖ ≤ ‖u₀‖ + ‖t • z‖ := norm_add_le u₀ (t • z)
    _ = ‖u₀‖ + t * ‖z‖ := by rw [norm_smul, Real.norm_of_nonneg ht.1.le]
    _ ≤ R := by linarith

private theorem surjective_inclusionInDoubleDual_of_finDim {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] :
    Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ E) := by
  intro χ
  let e : Module.Dual ℝ E ≃ₗ[ℝ] StrongDual ℝ E := LinearMap.toContinuousLinearMap
  obtain ⟨x, hx⟩ := (Module.bijective_dual_eval ℝ E).2 (χ.toLinearMap ∘ₗ e.toLinearMap)
  refine ⟨x, ContinuousLinearMap.ext fun f ↦ ?_⟩
  have hfx := LinearMap.congr_fun hx (e.symm f)
  rwa [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, e.apply_symm_apply] at hfx

private lemma tendsto_eval_of_tendsto_toWeakSpace {B : Type*}
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    {u : ℕ → B} {u₀ : B}
    (hu : Filter.Tendsto (fun n ↦ toWeakSpace ℝ B (u n)) Filter.atTop
      (𝓝 (toWeakSpace ℝ B u₀)))
    (f : StrongDual ℝ B) :
    Filter.Tendsto (fun n ↦ f (u n)) Filter.atTop (𝓝 (f u₀)) := by
  have hcont : Continuous (fun z : WeakSpace ℝ B ↦ f ((toWeakSpace ℝ B).symm z)) :=
    LinearMap.IsWeak.continuous_eval (WeakSpace.pairing ℝ B) f
  simpa only [Function.comp_def, LinearEquiv.symm_apply_apply] using
    hcont.continuousAt.tendsto.comp hu

private lemma tendsto_apply_of_tendsto_weakDual {B : Type*}
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    {Φ : ℕ → StrongDual ℝ B} {χ : WeakDual ℝ B}
    (hΦ : Filter.Tendsto (fun n ↦ StrongDual.toWeakDual (Φ n)) Filter.atTop (𝓝 χ))
    (v : B) :
    Filter.Tendsto (fun n ↦ Φ n v) Filter.atTop (𝓝 (WeakDual.toStrongDual χ v)) := by
  have hcont : Continuous (fun f : WeakDual ℝ B ↦ f v) := WeakDual.continuous_eval continuous_id v
  simpa only [Function.comp_def, StrongDual.toWeakDual_apply, WeakDual.toStrongDual_apply] using
    hcont.continuousAt.tendsto.comp hΦ

end PrivateHelpers

end MonotoneOperator

public section

open Topology TopologicalSpace

namespace MonotoneOperator

/-- **Browder–Minty theorem**: let $B$ be a reflexive real Banach space and $T : B \to B^*$ be
monotone, hemicontinuous, and almost coercive relative to $\Gamma \in B^*$. Then there exists
$u \in B$ such that $T u = \Gamma$. -/
theorem exists_eq_of_isMonotone_of_isHemicontinuous {B : Type*}
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    (hRefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ B))
    {T : B → StrongDual ℝ B} {Γ : StrongDual ℝ B}
    (hMono : IsMonotone T) (hHemi : IsHemicontinuous T)
    (hCoerc : IsAlmostCoercive T Γ) :
    ∃ u : B, T u = Γ := by
  obtain ⟨R₀, hR₀_pos, hR₀_gt⟩ := isAlmostCoercive_iff.mp hCoerc
  let R : ℝ := R₀ + 1
  have hR_pos : 0 < R := by linarith
  let K : Set (WeakSpace ℝ B) := toWeakSpace ℝ B '' Metric.closedBall (0 : B) R
  have hK_ne : K.Nonempty := ⟨toWeakSpace ℝ B 0, 0, Metric.mem_closedBall_self hR_pos.le, rfl⟩
  have hK_comp : IsCompact K := isCompact_toWeakSpace_closedBall hRefl R
  have hK_conv : Convex ℝ K :=
    (convex_closedBall (0 : B) R).linear_image (toWeakSpace ℝ B).toLinearMap
  let F : WeakSpace ℝ B → Set (WeakSpace ℝ B) := fun x ↦
    {y ∈ K | 0 ≤ (T ((toWeakSpace ℝ B).symm x) - Γ)
      ((toWeakSpace ℝ B).symm x - (toWeakSpace ℝ B).symm y)}
  have hKKM : IsKKMMapOn K F := isKKMMapOn_browderMinty hMono Γ K hK_conv
  have hclosed : ∀ x ∈ K, IsClosed (((↑) : K → WeakSpace ℝ B) ⁻¹' F x) := fun x _ ↦
    isClosed_preimage_browderMinty T Γ K x
  obtain ⟨y₀, hy₀K, hy₀F⟩ :=
    hKKM.exists_mem_forall_mem_of_isCompact Set.Subset.rfl hK_ne hK_comp hK_conv hclosed
  obtain ⟨u₀, hu₀_ball, rfl⟩ := hy₀K
  have hu₀_le : ‖u₀‖ ≤ R := mem_closedBall_zero_iff.mp hu₀_ball
  have hminty : ∀ w : B, ‖w‖ ≤ R → 0 ≤ (T w - Γ) (w - u₀) := by
    intro w hw
    have hwK : toWeakSpace ℝ B w ∈ K := ⟨w, mem_closedBall_zero_iff.mpr hw, rfl⟩
    have hmem := (hy₀F (toWeakSpace ℝ B w) hwK).2
    simpa only [LinearEquiv.symm_apply_apply] using hmem
  have hu₀_ne : ‖u₀‖ ≠ R := by
    intro hu₀_eq
    have hdir : 0 ≤ (T u₀ - Γ) (-u₀) := by
      refine minty_dir hHemi hminty ⟨1, zero_lt_one, fun t ht ↦ ?_⟩
      have hvec : u₀ + t • (-u₀) = (1 - t) • u₀ := by
        rw [smul_neg, sub_smul, one_smul, sub_eq_add_neg]
      rw [hvec, norm_smul, Real.norm_of_nonneg (by linarith [ht.2]), hu₀_eq]
      nlinarith [ht.1]
    rw [map_neg, neg_nonneg, sub_apply, sub_nonpos] at hdir
    have hgt : Γ u₀ < T u₀ u₀ := hR₀_gt u₀ (by linarith)
    exact not_lt_of_ge hdir hgt
  exact ⟨u₀, eq_of_minty_ball hHemi (lt_of_le_of_ne hu₀_le hu₀_ne) hminty⟩

/-- Separable Galerkin specialization of the Browder–Minty theorem: in a separable reflexive real
Banach space, every monotone, bounded, hemicontinuous operator that is almost coercive relative to
$\Gamma \in B^*$ attains the value $\Gamma$. -/
theorem exists_eq_of_isMonotone_of_isHemicontinuous_separable {B : Type*}
    [NormedAddCommGroup B] [NormedSpace ℝ B] [SeparableSpace B]
    (hRefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ B))
    {T : B → StrongDual ℝ B} {Γ : StrongDual ℝ B}
    (hMono : IsMonotone T) (hBdd : IsBoundedOperator T)
    (hHemi : IsHemicontinuous T) (hCoerc : IsAlmostCoercive T Γ) :
    ∃ u : B, T u = Γ := by
  obtain ⟨R₀, hR₀_pos, hR₀_gt⟩ := isAlmostCoercive_iff.mp hCoerc
  obtain ⟨c, hc_count, hc_dense⟩ := TopologicalSpace.exists_countable_dense B
  obtain ⟨d, hd_range⟩ := (hc_count.insert 0).exists_eq_range (Set.insert_nonempty 0 c)
  have hd_dense : DenseRange d := by
    rw [DenseRange, ← hd_range]
    exact hc_dense.mono (Set.subset_insert 0 c)
  let V : ℕ → Submodule ℝ B := fun n ↦ Submodule.span ℝ (d '' Set.Iic n)
  have hV_mono : ∀ {m n : ℕ}, m ≤ n → V m ≤ V n := fun {m n} hmn ↦
    Submodule.span_mono (Set.image_mono (Set.Iic_subset_Iic.mpr hmn))
  have hd_mem : ∀ n : ℕ, d n ∈ V n := fun n ↦
    Submodule.subset_span ⟨n, Set.mem_Iic.mpr le_rfl, rfl⟩
  have hgal : ∀ n : ℕ, ∃ u : V n, ∀ v ∈ V n, T (u : B) v = Γ v := by
    intro n
    have hfin : FiniteDimensional ℝ (V n) :=
      FiniteDimensional.span_of_finite ℝ ((Set.finite_Iic n).image d)
    have hcomp : CompleteSpace (V n) := FiniteDimensional.completeSpace ℝ (V n)
    let ι : V n →L[ℝ] B := (V n).subtypeL
    let Tn : V n → StrongDual ℝ (V n) := fun u ↦ (T (ι u)).comp ι
    let Γn : StrongDual ℝ (V n) := Γ.comp ι
    have hTn_mono : IsMonotone Tn := hMono.comp_continuousLinearMap ι
    have hTn_hemi : IsHemicontinuous Tn := hHemi.comp_continuousLinearMap ι
    have hTn_coerc : IsAlmostCoercive Tn Γn := by
      rw [isAlmostCoercive_iff]
      refine ⟨R₀, hR₀_pos, fun u hu ↦ ?_⟩
      exact hR₀_gt (ι u) (by simpa [ι] using hu)
    obtain ⟨u, hu⟩ := exists_eq_of_isMonotone_of_isHemicontinuous
      surjective_inclusionInDoubleDual_of_finDim hTn_mono hTn_hemi hTn_coerc
    refine ⟨u, fun v hv ↦ ?_⟩
    have huv := DFunLike.congr_fun hu ⟨v, hv⟩
    simpa [Tn, Γn, ι] using huv
  choose u hu_eq using hgal
  let x : ℕ → B := fun n ↦ (u n : B)
  have hx_norm : ∀ n : ℕ, ‖x n‖ ≤ R₀ := by
    intro n
    by_contra hlt
    rw [not_le] at hlt
    have heq := hu_eq n (x n) (u n).property
    exact not_lt_of_ge heq.le (hR₀_gt (x n) hlt)
  obtain ⟨M, hM_nonneg, hM_bdd⟩ := hBdd.exists_norm_le hR₀_pos.le
  obtain ⟨_, ⟨u₀, _, rfl⟩, φ, hφ, hlim_u⟩ :=
    TauCeti.isSeqCompact_toWeakSpace_of_isCompact
      (isCompact_toWeakSpace_closedBall hRefl R₀)
      (fun n ↦ Set.mem_image_of_mem (toWeakSpace ℝ B) (mem_closedBall_zero_iff.mpr (hx_norm n)))
  obtain ⟨χ_w, -, ψ, hψ, hlim_T⟩ :=
    (WeakDual.isSeqCompact_closedBall (𝕜 := ℝ) (E := B) 0 M)
      (x := fun n ↦ StrongDual.toWeakDual (T (x (φ n))))
      (fun n ↦ by
        rw [Set.mem_preimage, StrongDual.toStrongDual_toWeakDual, mem_closedBall_zero_iff]
        exact hM_bdd (x (φ n)) (hx_norm (φ n)))
  let χ : StrongDual ℝ B := WeakDual.toStrongDual χ_w
  have hχ_eq : χ = Γ := by
    have hχd : ∀ m : ℕ, χ (d m) = Γ (d m) := by
      intro m
      have hlim_m : Filter.Tendsto (fun n ↦ T (x (φ (ψ n))) (d m)) Filter.atTop (𝓝 (χ (d m))) :=
        tendsto_apply_of_tendsto_weakDual hlim_T (d m)
      have hev_m : ∀ᶠ n in Filter.atTop, T (x (φ (ψ n))) (d m) = Γ (d m) := by
        rw [Filter.eventually_atTop]
        refine ⟨m, fun n hn ↦ ?_⟩
        have hle : m ≤ φ (ψ n) := hn.trans ((hψ.id_le n).trans (hφ.id_le (ψ n)))
        exact hu_eq (φ (ψ n)) (d m) (hV_mono hle (hd_mem m))
      exact tendsto_nhds_unique hlim_m (tendsto_const_nhds.congr' (hev_m.mono fun _ h ↦ h.symm))
    exact DFunLike.coe_injective (hd_dense.equalizer χ.continuous Γ.continuous (funext hχd))
  have hlim_u' : Filter.Tendsto (fun n ↦ toWeakSpace ℝ B (x (φ (ψ n)))) Filter.atTop
      (𝓝 (toWeakSpace ℝ B u₀)) :=
    hlim_u.comp hψ.tendsto_atTop
  have hminty_all : ∀ w : B, 0 ≤ (T w - Γ) (w - u₀) := by
    intro w
    have h1 := tendsto_eval_of_tendsto_toWeakSpace hlim_u' (T w)
    have h2 : Filter.Tendsto (fun n ↦ T (x (φ (ψ n))) w) Filter.atTop (𝓝 (Γ w)) := by
      simpa [χ, hχ_eq] using tendsto_apply_of_tendsto_weakDual hlim_T w
    have h3 := tendsto_eval_of_tendsto_toWeakSpace hlim_u' Γ
    have hlim_expr : Filter.Tendsto
        (fun n ↦ T w w - T w (x (φ (ψ n))) - T (x (φ (ψ n))) w + Γ (x (φ (ψ n))))
        Filter.atTop (𝓝 ((T w - Γ) (w - u₀))) := by
      have hsub_eq : (T w - Γ) (w - u₀) = T w w - T w u₀ - Γ w + Γ u₀ := by
        simp only [sub_apply, map_sub]
        ring
      rw [hsub_eq]
      exact ((tendsto_const_nhds.sub h1).sub h2).add h3
    have hev_nonneg : ∀ n : ℕ,
        0 ≤ T w w - T w (x (φ (ψ n))) - T (x (φ (ψ n))) w + Γ (x (φ (ψ n))) := by
      intro n
      have hdiag : T (x (φ (ψ n))) (x (φ (ψ n))) = Γ (x (φ (ψ n))) :=
        hu_eq (φ (ψ n)) (x (φ (ψ n))) (u (φ (ψ n))).property
      have hexp : (T w - T (x (φ (ψ n)))) (w - x (φ (ψ n))) =
          T w w - T w (x (φ (ψ n))) - T (x (φ (ψ n))) w + Γ (x (φ (ψ n))) := by
        simp only [sub_apply, map_sub, hdiag]
        ring
      rw [← hexp]
      exact hMono.sub_nonneg w (x (φ (ψ n)))
    exact ge_of_tendsto hlim_expr (Filter.Eventually.of_forall hev_nonneg)
  refine ⟨u₀, eq_of_forall_sub_nonneg fun z ↦ ?_⟩
  refine minty_dir hHemi (R := ‖u₀‖ + ‖z‖) (fun w _ ↦ hminty_all w)
    ⟨1, zero_lt_one, fun t ht ↦ ?_⟩
  calc ‖u₀ + t • z‖ ≤ ‖u₀‖ + ‖t • z‖ := norm_add_le u₀ (t • z)
    _ = ‖u₀‖ + t * ‖z‖ := by rw [norm_smul, Real.norm_of_nonneg ht.1.le]
    _ ≤ ‖u₀‖ + 1 * ‖z‖ := by gcongr; exact ht.2.le
    _ = ‖u₀‖ + ‖z‖ := by rw [one_mul]

/-- Unique solvability in the Browder–Minty theorem: when $T : B \to B^*$ is strictly monotone,
hemicontinuous, and almost coercive relative to $\Gamma \in B^*$ on a reflexive real Banach
space, the equation $T u = \Gamma$ has a unique solution. -/
theorem existsUnique_eq_of_isStrictlyMonotone_of_isHemicontinuous {B : Type*}
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    (hRefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ B))
    {T : B → StrongDual ℝ B} {Γ : StrongDual ℝ B}
    (hStrict : IsStrictlyMonotone T) (hHemi : IsHemicontinuous T)
    (hCoerc : IsAlmostCoercive T Γ) :
    ∃! u : B, T u = Γ := by
  obtain ⟨u, hu⟩ :=
    exists_eq_of_isMonotone_of_isHemicontinuous hRefl hStrict.isMonotone hHemi hCoerc
  exact ⟨u, hu, fun v hv ↦ hStrict.eq_of_eq (hv.trans hu.symm)⟩

/-- Global surjectivity in the Browder–Minty theorem: if $T : B \to B^*$ on a reflexive real
Banach space is monotone, hemicontinuous, and coercive, then $T$ is surjective onto $B^*$. -/
theorem exists_eq_of_isMonotone_of_isHemicontinuous_of_isCoercive {B : Type*}
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    (hRefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ B))
    {T : B → StrongDual ℝ B}
    (hMono : IsMonotone T) (hHemi : IsHemicontinuous T) (hCoerc : IsCoercive T) :
    Function.Surjective T :=
  fun Γ ↦ exists_eq_of_isMonotone_of_isHemicontinuous hRefl hMono hHemi
    (hCoerc.isAlmostCoercive Γ)

/-- Unique solvability for every $\Gamma \in B^*$ under strict monotonicity, hemicontinuity, and
coercivity on a reflexive real Banach space. -/
theorem existsUnique_eq_of_isStrictlyMonotone_of_isHemicontinuous_of_isCoercive {B : Type*}
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    (hRefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ B))
    {T : B → StrongDual ℝ B}
    (hStrict : IsStrictlyMonotone T) (hHemi : IsHemicontinuous T) (hCoerc : IsCoercive T) :
    ∀ Γ : StrongDual ℝ B, ∃! u : B, T u = Γ :=
  fun Γ ↦ existsUnique_eq_of_isStrictlyMonotone_of_isHemicontinuous hRefl hStrict hHemi
    (hCoerc.isAlmostCoercive Γ)

/-- Bijectivity of strictly monotone, hemicontinuous, coercive operators on a reflexive real
Banach space. -/
theorem bijective_of_isStrictlyMonotone_of_isHemicontinuous_of_isCoercive {B : Type*}
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    (hRefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ B))
    {T : B → StrongDual ℝ B}
    (hStrict : IsStrictlyMonotone T) (hHemi : IsHemicontinuous T) (hCoerc : IsCoercive T) :
    Function.Bijective T :=
  ⟨hStrict.injective,
    exists_eq_of_isMonotone_of_isHemicontinuous_of_isCoercive hRefl hStrict.isMonotone hHemi
      hCoerc⟩

/-- Finite-dimensional Euclidean Browder–Minty uniqueness: every strictly monotone,
hemicontinuous, almost coercive operator on `EuclideanSpace ℝ (Fin n)` uniquely attains $\Gamma$. -/
theorem existsUnique_euclidean_eq_of_isStrictlyMonotone_of_isHemicontinuous (n : ℕ)
    {T : EuclideanSpace ℝ (Fin n) → StrongDual ℝ (EuclideanSpace ℝ (Fin n))}
    {Γ : StrongDual ℝ (EuclideanSpace ℝ (Fin n))}
    (hStrict : IsStrictlyMonotone T) (hHemi : IsHemicontinuous T)
    (hCoerc : IsAlmostCoercive T Γ) :
    ∃! u : EuclideanSpace ℝ (Fin n), T u = Γ :=
  existsUnique_eq_of_isStrictlyMonotone_of_isHemicontinuous
    surjective_inclusionInDoubleDual_of_finDim hStrict hHemi hCoerc

/-- Sharpness counterexample: on $\mathbb{R}$, the zero operator is monotone, bounded, and
hemicontinuous, yet $T u = \mathrm{id}$ admits no solution $u \in \mathbb{R}$. -/
theorem exists_isMonotone_isHemicontinuous_not_exists_eq :
    ∃ (T : ℝ → StrongDual ℝ ℝ) (Γ : StrongDual ℝ ℝ),
      IsMonotone T ∧ IsBoundedOperator T ∧ IsHemicontinuous T ∧ ¬ ∃ u : ℝ, T u = Γ := by
  refine ⟨0, ContinuousLinearMap.id ℝ ℝ, isMonotone_zero, isBoundedOperator_zero,
    isHemicontinuous_zero, ?_⟩
  rintro ⟨u, hu⟩
  have h1 := DFunLike.congr_fun hu 1
  simp at h1

end MonotoneOperator
