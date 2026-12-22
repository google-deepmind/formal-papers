module

public import PaperLib.Geometry.RealAlgebraic.PositiveDiscriminantBase
public import Mathlib.Topology.Connected.Basic

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Topology.Sequences

/-!
# Positive `A`-Discriminant Complement Openness and Chamber Isotopy

This file establishes openness of the positive $\mathcal{A}$-discriminant complement, the
Bihan–Humbert–Tavenas chamber isotopy theorem for real-exponent signomials, and their
chamber-component and wall-crossing corollaries:

1. **Openness of the positive $\mathcal{A}$-discriminant complement**
   (`Signomial.isOpen_positiveDiscriminantComplement`): proved via the Pir–Sottile toric boundary
   decomposition of the Euclidean closure of the positive toric cone intersected with the
   probability simplex.
2. **Bihan–Humbert–Tavenas chamber isotopy theorem**
   (`Signomial.positiveZeroLocus_homeomorph_of_isPreconnected`): for every dimension
   $n \in \mathbb{N}$, every finite support $\mathcal{A} \subseteq \mathbb{R}^n$, and every
   preconnected subset $U \subseteq \mathcal{C}_{>0}(\mathcal{A})$ of
   `Signomial.positiveDiscriminantComplement A`, any $c, c' \in U$ define homeomorphic positive
   zero loci `Signomial.positiveZeroLocus A c ≃ₜ Signomial.positiveZeroLocus A c'`, proved via a
   globally bounded, globally Lipschitz softmax-normalized log-gradient ODE flow on segments
   inside $\mathcal{C}_{>0}(\mathcal{A})$ and a clopen connectedness argument.
3. **Chamber and wall-crossing corollaries**:
   - `Signomial.positiveZeroLocus_homeomorph_of_sameComponent`: connected-component isotopy inside
     `connectedComponentIn (positiveDiscriminantComplement A) c`;
   - `Signomial.positiveZeroLocus_nonempty_iff_of_isPreconnected` and
     `Signomial.positiveZeroLocus_eq_empty_iff_of_isPreconnected`: invariance of nonemptiness and
     emptiness along preconnected discriminant-free sets;
   - `Signomial.exists_mem_positiveADiscriminantUnion_of_continuousOn_preconnected` and
     `Signomial.exists_mem_positiveADiscriminantUnion_of_continuousOn`: continuous-path wall
     crossing along preconnected sets and closed intervals `Set.Icc t₀ t₁`.

## Main declarations

- `Signomial.isOpen_positiveDiscriminantComplement`
- `Signomial.positiveZeroLocus_homeomorph_of_isPreconnected`
- `Signomial.positiveZeroLocus_homeomorph_of_sameComponent`
- `Signomial.positiveZeroLocus_nonempty_iff_of_isPreconnected`
- `Signomial.positiveZeroLocus_eq_empty_iff_of_isPreconnected`
- `Signomial.exists_mem_positiveADiscriminantUnion_of_continuousOn_preconnected`
- `Signomial.exists_mem_positiveADiscriminantUnion_of_continuousOn`

## References

* Elisenda Feliu, Joan Ferrer, Máté L. Telek, *Copositivity, discriminants and nonseparable
  signed supports*, arXiv:2512.07373 (2025) (source licensed under CC BY 4.0).
-/

public section

namespace Signomial

open Set Filter Topology Finset
open scoped BigOperators NNReal RealInnerProductSpace

/-! ### 1. Toric boundary decomposition and openness of the discriminant complement -/

private def posToricCone {n : ℕ} (A : Finset (Fin n → ℝ)) : Set (A → ℝ) :=
  {y | ∃ u > 0, ∃ x ∈ posOrthant n, ∀ a : A, y a = u * monomialRpow a.val x}

private def probSimplex {n : ℕ} (A : Finset (Fin n → ℝ)) : Set (A → ℝ) :=
  {y | (∀ a : A, 0 ≤ y a) ∧ ∑ a : A, y a = 1}

private lemma ne_zero_of_mem_probSimplex {n : ℕ} {A : Finset (Fin n → ℝ)} {y : A → ℝ}
    (hy : y ∈ probSimplex A) : y ≠ 0 := by
  rintro rfl
  have h := hy.2
  simp at h

private lemma isCompact_closure_posToricCone_inter_probSimplex {n : ℕ}
    (A : Finset (Fin n → ℝ)) :
    IsCompact (closure (posToricCone A) ∩ probSimplex A) := by
  have hcl : IsClosed (probSimplex A) := by
    have heq : probSimplex A =
        (⋂ a : A, {y : A → ℝ | 0 ≤ y a}) ∩ {y : A → ℝ | ∑ a : A, y a = 1} := by
      ext y; simp [probSimplex]
    rw [heq]
    exact (isClosed_iInter fun a ↦ isClosed_le continuous_const (continuous_apply a)).inter
      (isClosed_eq (continuous_finsetSum _ fun a _ ↦ continuous_apply a) continuous_const)
  have hcp : IsCompact (probSimplex A) := by
    refine (isCompact_univ_pi fun _ : A ↦ isCompact_Icc (a := (0 : ℝ)) (b := 1)).of_isClosed_subset
      hcl fun y hy a _ ↦ ⟨hy.1 a, ?_⟩
    rw [← hy.2]
    exact Finset.single_le_sum (fun b _ ↦ hy.1 b) (Finset.mem_univ a)
  exact hcp.inter_left isClosed_closure

private lemma inner_symm_euclideanSpace {n : ℕ} (u v : Fin n → ℝ) :
    ⟪(EuclideanSpace.equiv (Fin n) ℝ).symm u, (EuclideanSpace.equiv (Fin n) ℝ).symm v⟫ =
      ∑ i : Fin n, u i * v i := by
  rw [PiLp.inner_apply]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [mul_comm]

private lemma nonneg_of_mem_closure_posToricCone {n : ℕ} {A : Finset (Fin n → ℝ)} {y : A → ℝ}
    (hy : y ∈ closure (posToricCone A)) (a : A) : 0 ≤ y a := by
  refine closure_minimal (s := posToricCone A) (t := {z : A → ℝ | 0 ≤ z a}) (fun z hz ↦ ?_)
    (isClosed_le continuous_const (continuous_apply a)) hy
  obtain ⟨u, hu, x, hx, hzeq⟩ := hz
  change 0 ≤ z a
  rw [hzeq a]
  exact mul_nonneg hu.le (monomialRpow_pos a.val hx).le

private lemma exists_isExposed_of_mem_closure_posToricCone {n : ℕ} {A : Finset (Fin n → ℝ)}
    {y : A → ℝ} (hy : y ∈ closure (posToricCone A)) (hy0 : y ≠ 0) :
    ∃ Γ : Set (Fin n → ℝ),
      IsExposed ℝ (convexHull ℝ (A : Set (Fin n → ℝ))) Γ ∧ Γ.Nonempty ∧
        ∃ u > 0, ∃ x ∈ posOrthant n,
          (∀ a : A, a.val ∈ Γ → y a = u * monomialRpow a.val x) ∧
            ∀ a : A, a.val ∉ Γ → y a = 0 := by
  classical
  obtain ⟨yseq, hyseq_mem, hyseq_tend⟩ := mem_closure_iff_seq_limit.mp hy
  choose useq huseq xseq hxseq hyseq_eq using fun k ↦ hyseq_mem k
  have hy_nn : ∀ a : A, 0 ≤ y a := nonneg_of_mem_closure_posToricCone hy
  have ⟨a₀, ha₀_pos⟩ : ∃ a₀ : A, 0 < y a₀ := by
    by_contra hall; push Not at hall
    exact hy0 (funext fun a ↦ le_antisymm (hall a) (hy_nn a))
  let B : Set A := {a : A | 0 < y a}
  have hy_zero {b : A} (hb : b ∉ B) : y b = 0 := le_antisymm (not_lt.mp hb) (hy_nn b)
  let e : (Fin n → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin n) := (EuclideanSpace.equiv (Fin n) ℝ).symm
  let wseq : ℕ → EuclideanSpace ℝ (Fin n) := fun k ↦ e (fun i ↦ Real.log (xseq k i))
  have hyk_ratio (k : ℕ) (d : A) : yseq k d / yseq k a₀ =
      Real.exp ⟪e (d.val - a₀.val), wseq k⟫ := by
    rw [hyseq_eq k d, hyseq_eq k a₀, mul_div_mul_left _ _ (huseq k).ne',
      monomialRpow_eq_exp_sum_log d.val (hxseq k), monomialRpow_eq_exp_sum_log a₀.val (hxseq k),
      ← Real.exp_sub]
    congr 1; dsimp [wseq, e]; rw [inner_symm_euclideanSpace, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [sub_mul]
  have hinner_B {a : A} (ha : a ∈ B) :
      Tendsto (fun k ↦ ⟪e (a.val - a₀.val), wseq k⟫) atTop (𝓝 (Real.log (y a / y a₀))) := by
    have hrat : Tendsto (fun k ↦ yseq k a / yseq k a₀) atTop (𝓝 (y a / y a₀)) :=
      ((tendsto_pi_nhds.mp hyseq_tend a).div (tendsto_pi_nhds.mp hyseq_tend a₀)
        ha₀_pos.ne').congr fun _ ↦ rfl
    refine ((Real.continuousAt_log (div_pos ha ha₀_pos).ne').tendsto.comp hrat).congr fun k ↦ ?_
    rw [Function.comp_apply, hyk_ratio k a, Real.log_exp]
  let V : Submodule ℝ (EuclideanSpace ℝ (Fin n)) :=
    Submodule.span ℝ {z | ∃ a ∈ B, z = e (a.val - a₀.val)}
  let convSub : Submodule ℝ (EuclideanSpace ℝ (Fin n)) :=
    { carrier := {z | ∃ r : ℝ, Tendsto (fun k ↦ ⟪z, wseq k⟫) atTop (𝓝 r)}
      zero_mem' := ⟨0, by simp⟩
      add_mem' := fun ⟨ru, hu⟩ ⟨rv, hv⟩ ↦
        ⟨ru + rv, by simpa only [inner_add_left] using (hu.add hv).congr fun _ ↦ rfl⟩
      smul_mem' := fun c _ ⟨ru, hu⟩ ↦
        ⟨c * ru, by simpa only [real_inner_smul_left] using
          (tendsto_const_nhds.mul hu).congr fun _ ↦ rfl⟩ }
  have hV_le : V ≤ convSub := Submodule.span_le.mpr fun _ ⟨a, ha, hz⟩ ↦
    hz ▸ ⟨Real.log (y a / y a₀), hinner_B ha⟩
  let bV := stdOrthonormalBasis ℝ V
  choose c_lim hc_lim using fun i : Fin (Module.finrank ℝ V) ↦ hV_le (bV i).property
  let w₀ : EuclideanSpace ℝ (Fin n) := ∑ i, c_lim i • (bV i : EuclideanSpace ℝ (Fin n))
  have hw_par_tend : Tendsto (fun k ↦ V.starProjection (wseq k)) atTop (𝓝 w₀) := by
    have hproj (k : ℕ) : V.starProjection (wseq k) =
        ∑ i, ⟪(bV i : EuclideanSpace ℝ (Fin n)), wseq k⟫ • (bV i : EuclideanSpace ℝ (Fin n)) := by
      rw [Submodule.starProjection_apply, bV.orthogonalProjectionOnto_apply_eq_sum,
        Submodule.coe_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ rfl
    simp_rw [hproj]
    exact tendsto_finsetSum _ fun i _ ↦ (hc_lim i).smul_const _
  have hinner_w₀ {a : A} (ha : a ∈ B) : ⟪e (a.val - a₀.val), w₀⟫ = Real.log (y a / y a₀) := by
    have haV : e (a.val - a₀.val) ∈ V := Submodule.subset_span ⟨a, ha, rfl⟩
    have heq_k (k : ℕ) :
        ⟪e (a.val - a₀.val), V.starProjection (wseq k)⟫ = ⟪e (a.val - a₀.val), wseq k⟫ := by
      have horth : ⟪e (a.val - a₀.val), Vᗮ.starProjection (wseq k)⟫ = 0 := by
        rw [real_inner_comm]
        exact (Submodule.mem_orthogonal' V _).mp (Vᗮ.starProjection_apply_mem (wseq k)) _ haV
      conv_rhs => rw [← V.starProjection_add_starProjection_orthogonal (wseq k)]
      rw [inner_add_right, horth, add_zero]
    exact tendsto_nhds_unique
      (((continuous_const.inner continuous_id).continuousAt.tendsto.comp hw_par_tend).congr heq_k)
      (hinner_B ha)
  let Bcompl : Finset A := Finset.univ.filter fun b : A ↦ b ∉ B
  have hev_neg : ∀ b ∈ Bcompl,
      ∀ᶠ k in atTop, ⟪e (b.val - a₀.val), Vᗮ.starProjection (wseq k)⟫ < 0 := fun b hb_mem ↦ by
    have hb : b ∉ B := (Finset.mem_filter.mp hb_mem).2
    let M : ℝ := ⟪e (b.val - a₀.val), w₀⟫ - 1
    have hrat0 : Tendsto (fun k ↦ yseq k b / yseq k a₀) atTop (𝓝 0) := by
      have hd := (tendsto_pi_nhds.mp hyseq_tend b).div (tendsto_pi_nhds.mp hyseq_tend a₀)
        ha₀_pos.ne'
      rw [hy_zero hb, zero_div] at hd; exact hd.congr fun _ ↦ rfl
    filter_upwards [hrat0.eventually (gt_mem_nhds (Real.exp_pos M)),
      ((continuous_const.inner continuous_id).continuousAt.tendsto.comp hw_par_tend).eventually
        (lt_mem_nhds (show M < ⟪e (b.val - a₀.val), w₀⟫ by dsimp [M]; linarith))] with k hk1 hk2
    dsimp only [Function.comp_apply, id_eq] at hk2
    rw [hyk_ratio k b, Real.exp_lt_exp,
      ← V.starProjection_add_starProjection_orthogonal (wseq k), inner_add_right] at hk1
    linarith
  obtain ⟨K, hK⟩ := ((Filter.eventually_all_finset Bcompl).mpr hev_neg).exists
  let v : EuclideanSpace ℝ (Fin n) := Vᗮ.starProjection (wseq K)
  let vCoord : Fin n → ℝ := EuclideanSpace.equiv (Fin n) ℝ v
  let l : StrongDual ℝ (Fin n → ℝ) :=
    ∑ i : Fin n, vCoord i • (ContinuousLinearMap.proj i : StrongDual ℝ (Fin n → ℝ))
  have hl_eq (z : Fin n → ℝ) : l z = ⟪e z, v⟫ := by
    rw [← (EuclideanSpace.equiv (Fin n) ℝ).symm_apply_apply v]
    dsimp [l, e]; rw [inner_symm_euclideanSpace]
    simp only [FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply, Pi.smul_apply,
      ContinuousLinearMap.proj_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  have hl_on_B {a : A} (ha : a ∈ B) : l a.val = l a₀.val := by
    have h0 : ⟪e (a.val - a₀.val), v⟫ = 0 := by
      rw [real_inner_comm]
      exact (Submodule.mem_orthogonal' V v).mp (Vᗮ.starProjection_apply_mem (wseq K)) _
        (Submodule.subset_span ⟨a, ha, rfl⟩)
    rw [map_sub, inner_sub_left] at h0; rw [hl_eq, hl_eq]; linarith
  have hl_off_B {b : A} (hb : b ∉ B) : l b.val < l a₀.val := by
    have hlt : ⟪e (b.val - a₀.val), v⟫ < 0 := hK b (Finset.mem_filter.mpr ⟨Finset.mem_univ b, hb⟩)
    rw [map_sub, inner_sub_left] at hlt; rw [hl_eq, hl_eq]; linarith
  have hl_le_hull : ∀ z ∈ convexHull ℝ (A : Set (Fin n → ℝ)), l z ≤ l a₀.val := by
    refine convexHull_min (fun d hd ↦ ?_) ((convex_Iic (l a₀.val)).linear_preimage l.toLinearMap)
    by_cases hdB : (⟨d, hd⟩ : A) ∈ B
    · exact (hl_on_B hdB).le
    · exact (hl_off_B hdB).le
  let Γ : Set (Fin n → ℝ) := l.toExposed (convexHull ℝ (A : Set (Fin n → ℝ)))
  have hmem_Γ_iff (a : A) : a.val ∈ Γ ↔ a ∈ B :=
    ⟨fun haΓ ↦ by
      by_contra ha_notB
      exact not_le_of_gt (hl_off_B ha_notB)
        (haΓ.2 a₀.val (subset_convexHull ℝ (A : Set (Fin n → ℝ)) a₀.property)),
     fun haB ↦ ⟨subset_convexHull ℝ (A : Set (Fin n → ℝ)) a.property,
       fun z hz ↦ (hl_on_B haB).symm ▸ hl_le_hull z hz⟩⟩
  let w₀Coord : Fin n → ℝ := EuclideanSpace.equiv (Fin n) ℝ w₀
  let u : ℝ := y a₀ * Real.exp (-⟪e a₀.val, w₀⟫)
  let x : Fin n → ℝ := fun i ↦ Real.exp (w₀Coord i)
  refine ⟨Γ, fun _ ↦ ⟨l, rfl⟩,
    ⟨a₀.val, subset_convexHull ℝ (A : Set (Fin n → ℝ)) a₀.property, hl_le_hull⟩,
    u, mul_pos ha₀_pos (Real.exp_pos _), x, exp_mem_posOrthant w₀Coord, ?_, ?_⟩
  · intro a haΓ
    have haB : a ∈ B := (hmem_Γ_iff a).mp haΓ
    have hmon : monomialRpow a.val x = Real.exp ⟪e a.val, w₀⟫ := by
      rw [monomialRpow_exp]; congr 1
      rw [← (EuclideanSpace.equiv (Fin n) ℝ).symm_apply_apply w₀]
      exact (inner_symm_euclideanSpace a.val w₀Coord).symm
    rw [hmon]; dsimp [u]
    calc y a = y a₀ * (y a / y a₀) := (mul_div_cancel₀ (y a) ha₀_pos.ne').symm
      _ = y a₀ * Real.exp (Real.log (y a / y a₀)) := by rw [Real.exp_log (div_pos haB ha₀_pos)]
      _ = y a₀ * Real.exp ⟪e (a.val - a₀.val), w₀⟫ := by rw [← hinner_w₀ haB]
      _ = y a₀ * Real.exp (-⟪e a₀.val, w₀⟫) * Real.exp ⟪e a.val, w₀⟫ := by
          rw [mul_assoc, ← Real.exp_add, map_sub, inner_sub_left]; ring_nf
  · intro a haΓ
    exact hy_zero (mt (hmem_Γ_iff a).mpr haΓ)

private lemma exposed_trunc_mem_closure_posToricCone {n : ℕ} {A : Finset (Fin n → ℝ)}
    {Γ : Set (Fin n → ℝ)} [DecidablePred (· ∈ Γ)]
    (hΓ : IsExposed ℝ (convexHull ℝ (A : Set (Fin n → ℝ))) Γ) (hΓne : Γ.Nonempty)
    {u : ℝ} (hu : 0 < u) {x : Fin n → ℝ} (hx : x ∈ posOrthant n) :
    (fun a : A ↦ if a.val ∈ Γ then u * monomialRpow a.val x else 0) ∈ closure (posToricCone A) := by
  obtain ⟨a₀, ha₀A, ha₀Γ⟩ := exists_mem_of_isExposed_convexHull hΓ hΓne
  obtain ⟨l, hΓeq⟩ := hΓ hΓne
  have ha₀_exp : a₀ ∈ l.toExposed (convexHull ℝ (A : Set (Fin n → ℝ))) := by
    change a₀ ∈ {x | x ∈ convexHull ℝ (A : Set (Fin n → ℝ)) ∧
      ∀ y ∈ convexHull ℝ (A : Set (Fin n → ℝ)), l y ≤ l x}
    rw [← hΓeq]; exact ha₀Γ
  let M : ℝ := l a₀
  let v : Fin n → ℝ := fun i ↦ l (Pi.single i 1)
  have hl_eq (z : Fin n → ℝ) : l z = ∑ i : Fin n, z i * v i := by
    have hz : z = ∑ i : Fin n, z i • Pi.single i (1 : ℝ) := by
      ext j; simp [Pi.single_apply]
    conv_lhs => rw [hz]
    simp only [map_sum, map_smul, smul_eq_mul, v]
  let xseq : ℕ → Fin n → ℝ := fun k i ↦ Real.exp ((k : ℝ) * v i) * x i
  let useq : ℕ → ℝ := fun k ↦ u * Real.exp (-((k : ℝ) * M))
  let yseq : ℕ → A → ℝ := fun k a ↦ useq k * monomialRpow a.val (xseq k)
  refine mem_closure_iff_seq_limit.mpr ⟨yseq, fun k ↦ ?_, tendsto_pi_nhds.mpr fun a ↦ ?_⟩
  · refine ⟨useq k, mul_pos hu (Real.exp_pos _), xseq k,
      mem_posOrthant_iff.mpr fun i ↦ mul_pos (Real.exp_pos _) (mem_posOrthant_iff.mp hx i),
      fun _ ↦ rfl⟩
  · have hyk (k : ℕ) :
        yseq k a = u * Real.exp ((k : ℝ) * (l a.val - M)) * monomialRpow a.val x := by
      have hxmul : xseq k = (fun i ↦ Real.exp ((k : ℝ) * v i)) * x := rfl
      dsimp only [yseq, useq]
      rw [hxmul, monomialRpow_mul_right a.val (exp_mem_posOrthant _) hx, monomialRpow_exp]
      have hsum : ∑ i : Fin n, a.val i * ((k : ℝ) * v i) = (k : ℝ) * l a.val := by
        rw [hl_eq a.val, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
      rw [hsum, ← mul_assoc, mul_assoc u, ← Real.exp_add]
      congr 2; ring_nf
    simp_rw [hyk]
    by_cases haΓ : a.val ∈ Γ
    · have hla : l a.val = M := le_antisymm
        (ha₀_exp.2 a.val (subset_convexHull ℝ (A : Set (Fin n → ℝ)) a.property))
        ((hΓeq ▸ haΓ).2 a₀ (subset_convexHull ℝ (A : Set (Fin n → ℝ)) ha₀A))
      simp [haΓ, hla]
    · have hla_lt : l a.val < M := by
        refine lt_of_le_of_ne (ha₀_exp.2 a.val (subset_convexHull ℝ (A : Set (Fin n →
            ℝ)) a.property)) ?_
        intro heq
        apply haΓ; rw [hΓeq]
        exact ⟨subset_convexHull ℝ (A : Set (Fin n →
            ℝ)) a.property, fun z hz ↦ heq.symm ▸ ha₀_exp.2 z hz⟩
      have hneg : l a.val - M < 0 := sub_neg.mpr hla_lt
      have hexp0 : Tendsto (fun k : ℕ ↦ Real.exp ((k : ℝ) * (l a.val - M))) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp
          (Tendsto.atTop_mul_const_of_neg hneg tendsto_natCast_atTop_atTop)
      simpa [haΓ] using (tendsto_const_nhds.mul hexp0).mul tendsto_const_nhds

private lemma mem_positiveADiscriminantUnion_of_toric_orth {n : ℕ} {A : Finset (Fin n → ℝ)}
    {c : A → ℝ} (hc : c ∈ nonzeroCoeffSpace A) {y : A → ℝ}
    (hy : y ∈ closure (posToricCone A) ∩ probSimplex A)
    (h0 : ∑ a : A, c a * y a = 0) (h1 : ∀ i : Fin n, ∑ a : A, c a * a.val i * y a = 0) :
    c ∈ positiveADiscriminantUnion A := by
  classical
  obtain ⟨Γ, hΓ, hΓne, u, hu, x, hx, hy_on, hy_off⟩ :=
    exists_isExposed_of_mem_closure_posToricCone hy.1 (ne_zero_of_mem_probSimplex hy.2)
  refine mem_positiveADiscriminantUnion_iff.mpr
    ⟨Γ, hΓ, hΓne, mem_truncatedSingularDiscriminant_iff.mpr ⟨hc, x, ?_⟩⟩
  rw [isPositiveSingularZero_signomialTruncCoeff_iff]
  refine ⟨hx, ?_, fun i ↦ ?_⟩
  · have hmul : u * (∑ a : A, (if a.val ∈ Γ then c a else 0) * monomialRpow a.val x) = 0 := by
      calc u * (∑ a : A, (if a.val ∈ Γ then c a else 0) * monomialRpow a.val x)
          = ∑ a : A, c a * y a := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun a _ ↦ ?_
            by_cases ha : a.val ∈ Γ
            · simp only [ha, ↓reduceIte, hy_on a ha]; ring
            · simp only [ha, ↓reduceIte, hy_off a ha]; ring
        _ = 0 := h0
    exact (mul_eq_zero.mp hmul).resolve_left hu.ne'
  · have hmul : u * (∑ a : A, (if a.val ∈ Γ then c a else 0) * a.val i * monomialRpow a.val x) =
      0 := by
      calc u * (∑ a : A, (if a.val ∈ Γ then c a else 0) * a.val i * monomialRpow a.val x)
          = ∑ a : A, c a * a.val i * y a := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun a _ ↦ ?_
            by_cases ha : a.val ∈ Γ
            · simp only [ha, ↓reduceIte, hy_on a ha]; ring
            · simp only [ha, ↓reduceIte, hy_off a ha]; ring
        _ = 0 := h1 i
    exact (mul_eq_zero.mp hmul).resolve_left hu.ne'

/-- **Positive $\mathcal{A}$-discriminant complement openness**: for any finite real exponent
support `A : Finset (Fin n → ℝ)`, `positiveDiscriminantComplement A` is open in `A → ℝ`. -/
theorem isOpen_positiveDiscriminantComplement {n : ℕ} (A : Finset (Fin n → ℝ)) :
    IsOpen (positiveDiscriminantComplement A) := by
  classical
  rw [← isClosed_compl_iff]
  refine IsSeqClosed.isClosed fun cseq c hcseq_mem hcseq_tend ↦ ?_
  by_contra hc_in
  rw [Set.mem_compl_iff, not_not, mem_positiveDiscriminantComplement_iff] at hc_in
  have hc_nz : c ∈ nonzeroCoeffSpace A := hc_in.1
  have hev_nz : ∀ᶠ k in atTop, cseq k ∈ nonzeroCoeffSpace A :=
    hcseq_tend.eventually ((isOpen_nonzeroCoeffSpace A).mem_nhds hc_nz)
  rw [Filter.eventually_atTop] at hev_nz
  obtain ⟨K, hK⟩ := hev_nz
  have hmem_disc (k : ℕ) : cseq (k + K) ∈ positiveADiscriminantUnion A := by
    have hnot : cseq (k + K) ∉ positiveDiscriminantComplement A := hcseq_mem (k + K)
    rw [mem_positiveDiscriminantComplement_iff, not_and_or] at hnot
    exact not_not.mp (hnot.resolve_left (not_not.mpr (hK (k + K) (Nat.le_add_left K k))))
  have hdisc_ex (k : ℕ) :
      ∃ Γ : Set (Fin n → ℝ),
        IsExposed ℝ (convexHull ℝ (A : Set (Fin n → ℝ))) Γ ∧ Γ.Nonempty ∧
          cseq (k + K) ∈ nonzeroCoeffSpace A ∧
          ∃ x : Fin n → ℝ,
            IsPositiveSingularZero A (signomialTruncCoeff A Γ (cseq (k + K))) x := by
    obtain ⟨Γ, hΓ, hΓne, htr⟩ := mem_positiveADiscriminantUnion_iff.mp (hmem_disc k)
    obtain ⟨hcz, x, hsing⟩ := mem_truncatedSingularDiscriminant_iff.mp htr
    exact ⟨Γ, hΓ, hΓne, hcz, x, hsing⟩
  choose Γseq hΓseq hΓne_seq hcz_seq xseq hsing_seq using hdisc_ex
  have hxpos_seq (k : ℕ) : xseq k ∈ posOrthant n :=
    (isPositiveSingularZero_signomialTruncCoeff_iff.mp (hsing_seq k)).1
  let sseq : ℕ → ℝ := fun k ↦ ∑ a : A, if a.val ∈ Γseq k then monomialRpow a.val (xseq k) else 0
  have hspos (k : ℕ) : 0 < sseq k := by
    obtain ⟨a₀, ha₀A, ha₀Γ⟩ := exists_mem_of_isExposed_convexHull (hΓseq k) (hΓne_seq k)
    refine Finset.sum_pos' (fun a _ ↦ ?_) ⟨⟨a₀, ha₀A⟩, Finset.mem_univ _, ?_⟩
    · split_ifs
      · exact (monomialRpow_pos a.val (hxpos_seq k)).le
      · exact le_rfl
    · simp only [ha₀Γ, ↓reduceIte]
      exact monomialRpow_pos a₀ (hxpos_seq k)
  let yseq : ℕ → A → ℝ :=
    fun k a ↦ if a.val ∈ Γseq k then (sseq k)⁻¹ * monomialRpow a.val (xseq k) else 0
  have hyseq_mem (k : ℕ) : yseq k ∈ closure (posToricCone A) ∩ probSimplex A := by
    refine ⟨exposed_trunc_mem_closure_posToricCone (hΓseq k) (hΓne_seq k)
      (inv_pos.mpr (hspos k)) (hxpos_seq k), fun a ↦ ?_, ?_⟩
    · dsimp only [yseq]; split_ifs
      · exact mul_nonneg (inv_nonneg.mpr (hspos k).le) (monomialRpow_pos a.val (hxpos_seq k)).le
      · exact le_rfl
    · have hsum : ∑ a : A, yseq k a = (sseq k)⁻¹ * sseq k := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        dsimp only [yseq]; split_ifs <;> ring
      rw [hsum, inv_mul_cancel₀ (hspos k).ne']
  obtain ⟨y, hy_mem, φ, hφ_mono, hy_tend⟩ :=
    (isCompact_closure_posToricCone_inter_probSimplex A).isSeqCompact hyseq_mem
  have hc_sub : Tendsto (fun k ↦ cseq (φ k + K)) atTop (𝓝 c) :=
    hcseq_tend.comp ((tendsto_add_atTop_nat K).comp hφ_mono.tendsto_atTop)
  have hsum0_k (k : ℕ) : ∑ a : A, cseq (k + K) a * yseq k a = 0 := by
    have h0 := (isPositiveSingularZero_signomialTruncCoeff_iff.mp (hsing_seq k)).2.1
    calc ∑ a : A, cseq (k + K) a * yseq k a
        = (sseq k)⁻¹ * ∑ a : A,
            (if a.val ∈ Γseq k then cseq (k + K) a else 0) * monomialRpow a.val (xseq k) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          dsimp only [yseq]; split_ifs <;> ring
      _ = 0 := by rw [h0, mul_zero]
  have hsum1_k (k : ℕ) (i : Fin n) : ∑ a : A, cseq (k + K) a * a.val i * yseq k a = 0 := by
    have h1 := (isPositiveSingularZero_signomialTruncCoeff_iff.mp (hsing_seq k)).2.2 i
    calc ∑ a : A, cseq (k + K) a * a.val i * yseq k a
        = (sseq k)⁻¹ * ∑ a : A,
            (if a.val ∈ Γseq k then cseq (k +
                K) a else 0) * a.val i * monomialRpow a.val (xseq k) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          dsimp only [yseq]; split_ifs <;> ring
      _ = 0 := by rw [h1, mul_zero]
  have hsum0 : ∑ a : A, c a * y a = 0 :=
    tendsto_nhds_unique
      (tendsto_finsetSum _ fun a _ ↦
        (tendsto_pi_nhds.mp hc_sub a).mul (tendsto_pi_nhds.mp hy_tend a))
      (by simpa only [Function.comp_apply, hsum0_k] using tendsto_const_nhds (x := (0 : ℝ)))
  have hsum1 (i : Fin n) : ∑ a : A, c a * a.val i * y a = 0 :=
    tendsto_nhds_unique
      (tendsto_finsetSum _ fun a _ ↦
        ((tendsto_pi_nhds.mp hc_sub a).mul tendsto_const_nhds).mul (tendsto_pi_nhds.mp hy_tend a))
      (by simpa only [Function.comp_apply, hsum1_k] using tendsto_const_nhds (x := (0 : ℝ)))
  exact hc_in.2 (mem_positiveADiscriminantUnion_of_toric_orth hc_nz hy_mem hsum0 hsum1)

/-! ### 2. Normalized log-signomial calculus and compactness lower bound -/

private noncomputable def softmaxDenom {n : ℕ} (A : Finset (Fin n → ℝ)) (u : Fin n → ℝ) : ℝ :=
  ∑ b : A, Real.exp (∑ i : Fin n, b.val i * u i)

private lemma softmaxDenom_pos {n : ℕ} {A : Finset (Fin n → ℝ)} (hA : A.Nonempty)
    (u : Fin n → ℝ) : 0 < softmaxDenom A u := by
  obtain ⟨a₀, ha₀⟩ := hA
  exact Finset.sum_pos (fun b _ ↦ Real.exp_pos _) ⟨⟨a₀, ha₀⟩, Finset.mem_univ _⟩

private noncomputable def softmaxWt {n : ℕ} (A : Finset (Fin n → ℝ)) (u : Fin n → ℝ)
    (a : A) : ℝ :=
  Real.exp (∑ i : Fin n, a.val i * u i) / softmaxDenom A u

private lemma softmaxWt_pos {n : ℕ} {A : Finset (Fin n → ℝ)} (hA : A.Nonempty)
    (u : Fin n → ℝ) (a : A) : 0 < softmaxWt A u a :=
  div_pos (Real.exp_pos _) (softmaxDenom_pos hA u)

private lemma softmaxWt_sum {n : ℕ} {A : Finset (Fin n → ℝ)} (hA : A.Nonempty)
    (u : Fin n → ℝ) : ∑ a : A, softmaxWt A u a = 1 := by
  simp only [softmaxWt, ← Finset.sum_div]
  exact div_self (softmaxDenom_pos hA u).ne'

private lemma softmaxWt_le_one {n : ℕ} {A : Finset (Fin n → ℝ)} (hA : A.Nonempty)
    (u : Fin n → ℝ) (a : A) : softmaxWt A u a ≤ 1 := by
  rw [← softmaxWt_sum hA u]
  exact Finset.single_le_sum (fun b _ ↦ (softmaxWt_pos hA u b).le) (Finset.mem_univ a)

private lemma softmaxWt_mem {n : ℕ} {A : Finset (Fin n → ℝ)} (hA : A.Nonempty)
    (u : Fin n → ℝ) : softmaxWt A u ∈ closure (posToricCone A) ∩ probSimplex A := by
  refine ⟨subset_closure ⟨(softmaxDenom A u)⁻¹, inv_pos.mpr (softmaxDenom_pos hA u),
    fun i ↦ Real.exp (u i), exp_mem_posOrthant u, fun a ↦ ?_⟩,
    fun a ↦ (softmaxWt_pos hA u a).le, softmaxWt_sum hA u⟩
  rw [monomialRpow_exp, softmaxWt, div_eq_inv_mul]

private noncomputable def coeffSeg {n : ℕ} {A : Finset (Fin n → ℝ)} (c₀ c₁ : A → ℝ)
    (t : ℝ) : A → ℝ :=
  (1 - t) • c₀ + t • c₁

private noncomputable def normLogSig {n : ℕ} {A : Finset (Fin n → ℝ)} (c₀ c₁ : A → ℝ)
    (t : ℝ) (u : Fin n → ℝ) : ℝ :=
  ∑ a : A, coeffSeg c₀ c₁ t a * softmaxWt A u a

private noncomputable def dtNormLogSig {n : ℕ} {A : Finset (Fin n → ℝ)} (c₀ c₁ : A → ℝ)
    (u : Fin n → ℝ) : ℝ :=
  ∑ a : A, (c₁ a - c₀ a) * softmaxWt A u a

private noncomputable def softmaxMean {n : ℕ} (A : Finset (Fin n → ℝ)) (u : Fin n → ℝ)
    (i : Fin n) : ℝ :=
  ∑ a : A, softmaxWt A u a * a.val i

private noncomputable def gradNormLogSig {n : ℕ} {A : Finset (Fin n → ℝ)} (c₀ c₁ : A → ℝ)
    (t : ℝ) (u : Fin n → ℝ) (i : Fin n) : ℝ :=
  ∑ a : A, coeffSeg c₀ c₁ t a * softmaxWt A u a * a.val i -
    normLogSig c₀ c₁ t u * softmaxMean A u i

private noncomputable def normSqGrad {n : ℕ} {A : Finset (Fin n → ℝ)} (c₀ c₁ : A → ℝ)
    (t : ℝ) (u : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, (gradNormLogSig c₀ c₁ t u i) ^ 2

private lemma hasFDerivAt_exp_dot {n : ℕ} (a u : Fin n → ℝ) :
    HasFDerivAt (fun w : Fin n → ℝ ↦ Real.exp (∑ i : Fin n, a i * w i))
      (Real.exp (∑ i : Fin n, a i * u i) •
        ∑ i : Fin n, a i • (ContinuousLinearMap.proj i : (Fin n → ℝ) →L[ℝ] ℝ)) u := by
  have hlin : HasFDerivAt (fun w : Fin n → ℝ ↦ ∑ i : Fin n, a i * w i)
      (∑ i : Fin n, a i • (ContinuousLinearMap.proj i : (Fin n → ℝ) →L[ℝ] ℝ)) u := by
    have h := (∑ i : Fin n, a i • (ContinuousLinearMap.proj i : (Fin n → ℝ) →L[ℝ] ℝ)).hasFDerivAt
      (x := u)
    have hfun :
        (⇑(∑ i : Fin n, a i • (ContinuousLinearMap.proj i : (Fin n → ℝ) →L[ℝ] ℝ)) :
          (Fin n → ℝ) → ℝ) = fun w ↦ ∑ i : Fin n, a i * w i := by
      ext w
      simp only [FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply, Pi.smul_apply,
        ContinuousLinearMap.proj_apply, smul_eq_mul]
    rw [hfun] at h
    exact h
  exact (Real.hasDerivAt_exp _).comp_hasFDerivAt u hlin

private lemma hasFDerivAt_softmaxWt {n : ℕ} {A : Finset (Fin n → ℝ)} (hA : A.Nonempty)
    (a : A) (u : Fin n → ℝ) :
    HasFDerivAt (fun w ↦ softmaxWt A w a)
      (softmaxWt A u a • ∑ i : Fin n, (a.val i - softmaxMean A u i) •
        (ContinuousLinearMap.proj i : (Fin n → ℝ) →L[ℝ] ℝ)) u := by
  have hZ : softmaxDenom A u ≠ 0 := (softmaxDenom_pos hA u).ne'
  have hnum := hasFDerivAt_exp_dot a.val u
  have hden : HasFDerivAt (softmaxDenom A)
      (∑ b : A, Real.exp (∑ i : Fin n, b.val i * u i) •
        ∑ i : Fin n, b.val i • (ContinuousLinearMap.proj i : (Fin n → ℝ) →L[ℝ] ℝ)) u :=
    HasFDerivAt.fun_sum fun (b : A) (_ : b ∈ Finset.univ) ↦ hasFDerivAt_exp_dot b.val u
  have hinv := (hasDerivAt_inv hZ).comp_hasFDerivAt u hden
  have hprod := hnum.mul hinv
  have hfun : (fun w ↦ softmaxWt A w a) =
      fun w ↦ Real.exp (∑ i : Fin n, a.val i * w i) * (softmaxDenom A w)⁻¹ := by
    ext w; exact div_eq_mul_inv _ _
  have hder :
      softmaxWt A u a • ∑ i : Fin n, (a.val i - softmaxMean A u i) •
        (ContinuousLinearMap.proj i : (Fin n → ℝ) →L[ℝ] ℝ) =
      Real.exp (∑ i : Fin n, a.val i * u i) •
        (-(softmaxDenom A u ^ 2)⁻¹ •
          ∑ b : A, Real.exp (∑ i : Fin n, b.val i * u i) •
            ∑ i : Fin n, b.val i • (ContinuousLinearMap.proj i : (Fin n → ℝ) →L[ℝ] ℝ)) +
      (softmaxDenom A u)⁻¹ •
        (Real.exp (∑ i : Fin n, a.val i * u i) •
          ∑ i : Fin n, a.val i • (ContinuousLinearMap.proj i : (Fin n → ℝ) →L[ℝ] ℝ)) := by
    ext v
    simp only [add_apply, FunLike.coe_smul, FunLike.coe_sum, Pi.smul_apply,
      Finset.sum_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
    have hmean : ∑ b : A, Real.exp (∑ i : Fin n, b.val i * u i) * ∑ i : Fin n, b.val i * v i =
        softmaxDenom A u * ∑ i : Fin n, softmaxMean A u i * v i := by
      simp only [softmaxMean, softmaxWt, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
      field_simp [hZ]
    rw [hmean]
    simp only [softmaxWt, sub_mul, Finset.sum_sub_distrib]
    field_simp [hZ]
    ring
  rw [hfun, hder]
  exact hprod

private lemma hasDerivWithinAt_normLogSig_comp {n : ℕ} {A : Finset (Fin n → ℝ)} (hA : A.Nonempty)
    (c₀ c₁ : A → ℝ) {φ : ℝ → ℝ} {φ' : ℝ} {α : ℝ → Fin n → ℝ} {v : Fin n → ℝ}
    {s : Set ℝ} {t : ℝ}
    (hφ : HasDerivWithinAt φ φ' s t) (hα : HasDerivWithinAt α v s t) :
    HasDerivWithinAt (fun τ ↦ normLogSig c₀ c₁ (φ τ) (α τ))
      (φ' * dtNormLogSig c₀ c₁ (α t) + ∑ i : Fin n, gradNormLogSig c₀ c₁ (φ t) (α t) i * v i)
      s t := by
  have hterm (a : A) :
      HasDerivWithinAt (fun τ ↦ coeffSeg c₀ c₁ (φ τ) a * softmaxWt A (α τ) a)
        (φ' * (c₁ a - c₀ a) * softmaxWt A (α t) a +
          coeffSeg c₀ c₁ (φ t) a * (softmaxWt A (α t) a *
            ∑ i : Fin n, (a.val i - softmaxMean A (α t) i) * v i)) s t := by
    have hseg : HasDerivWithinAt (fun τ ↦ coeffSeg c₀ c₁ (φ τ) a) (φ' * (c₁ a - c₀ a)) s t := by
      have h1 : HasDerivWithinAt (fun τ ↦ (1 - φ τ) * c₀ a + φ τ * c₁ a)
          ((0 - φ') * c₀ a + φ' * c₁ a) s t :=
        ((hasDerivWithinAt_const t s (1 : ℝ)).sub hφ |>.mul_const (c₀ a)).add
          (hφ.mul_const (c₁ a))
      have heq : (fun τ ↦ coeffSeg c₀ c₁ (φ τ) a) =
          fun τ ↦ (1 - φ τ) * c₀ a + φ τ * c₁ a := rfl
      have hder : φ' * (c₁ a - c₀ a) = (0 - φ') * c₀ a + φ' * c₁ a := by ring
      rw [heq, hder]
      exact h1
    have hw : HasDerivWithinAt (fun τ ↦ softmaxWt A (α τ) a)
        (softmaxWt A (α t) a * ∑ i : Fin n, (a.val i - softmaxMean A (α t) i) * v i) s t := by
      have hcomp := (hasFDerivAt_softmaxWt hA a (α t)).comp_hasDerivWithinAt t hα
      have hder :
          (softmaxWt A (α t) a • ∑ i : Fin n, (a.val i - softmaxMean A (α t) i) •
            (ContinuousLinearMap.proj i : (Fin n → ℝ) →L[ℝ] ℝ)) v =
          softmaxWt A (α t) a * ∑ i : Fin n, (a.val i - softmaxMean A (α t) i) * v i := by
        simp only [FunLike.coe_smul, FunLike.coe_sum, Pi.smul_apply, Finset.sum_apply,
          ContinuousLinearMap.proj_apply, smul_eq_mul]
      rw [hder] at hcomp
      exact hcomp
    exact hseg.mul hw
  have hsum := HasDerivWithinAt.fun_sum fun (a : A) (_ : a ∈ Finset.univ) ↦ hterm a
  have hder :
      φ' * dtNormLogSig c₀ c₁ (α t) + ∑ i : Fin n, gradNormLogSig c₀ c₁ (φ t) (α t) i * v i =
      ∑ a : A, (φ' * (c₁ a - c₀ a) * softmaxWt A (α t) a +
        coeffSeg c₀ c₁ (φ t) a * (softmaxWt A (α t) a *
          ∑ i : Fin n, (a.val i - softmaxMean A (α t) i) * v i)) := by
    rw [Finset.sum_add_distrib]
    congr 1
    · dsimp only [dtNormLogSig]
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ ↦ by ring
    · have hpart1 :
          ∑ i : Fin n,
            (∑ a : A, coeffSeg c₀ c₁ (φ t) a * softmaxWt A (α t) a * a.val i) * v i =
          ∑ a : A, coeffSeg c₀ c₁ (φ t) a * (softmaxWt A (α t) a *
            ∑ i : Fin n, a.val i * v i) := by
        calc ∑ i : Fin n,
              (∑ a : A, coeffSeg c₀ c₁ (φ t) a * softmaxWt A (α t) a * a.val i) * v i
            = ∑ i : Fin n, ∑ a : A,
                coeffSeg c₀ c₁ (φ t) a * softmaxWt A (α t) a * (a.val i * v i) := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [Finset.sum_mul]
              exact Finset.sum_congr rfl fun a _ ↦ by ring
          _ = ∑ a : A, ∑ i : Fin n,
                coeffSeg c₀ c₁ (φ t) a * softmaxWt A (α t) a * (a.val i * v i) := Finset.sum_comm
          _ = ∑ a : A, coeffSeg c₀ c₁ (φ t) a * (softmaxWt A (α t) a *
                ∑ i : Fin n, a.val i * v i) := by
              refine Finset.sum_congr rfl fun a _ ↦ ?_
              rw [Finset.mul_sum, Finset.mul_sum]
              exact Finset.sum_congr rfl fun i _ ↦ by ring
      have hpart2 :
          ∑ i : Fin n,
            (normLogSig c₀ c₁ (φ t) (α t) * softmaxMean A (α t) i) * v i =
          ∑ a : A, coeffSeg c₀ c₁ (φ t) a * (softmaxWt A (α t) a *
            ∑ i : Fin n, softmaxMean A (α t) i * v i) := by
        calc ∑ i : Fin n, (normLogSig c₀ c₁ (φ t) (α t) * softmaxMean A (α t) i) * v i
            = ∑ i : Fin n, ∑ a : A,
                coeffSeg c₀ c₁ (φ t) a * softmaxWt A (α t) a *
                  (softmaxMean A (α t) i * v i) := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              dsimp only [normLogSig]
              rw [Finset.sum_mul, Finset.sum_mul]
              exact Finset.sum_congr rfl fun a _ ↦ by ring
          _ = ∑ a : A, ∑ i : Fin n,
                coeffSeg c₀ c₁ (φ t) a * softmaxWt A (α t) a *
                  (softmaxMean A (α t) i * v i) := Finset.sum_comm
          _ = ∑ a : A, coeffSeg c₀ c₁ (φ t) a * (softmaxWt A (α t) a *
                ∑ i : Fin n, softmaxMean A (α t) i * v i) := by
              refine Finset.sum_congr rfl fun a _ ↦ ?_
              rw [Finset.mul_sum, Finset.mul_sum]
              exact Finset.sum_congr rfl fun i _ ↦ by ring
      calc ∑ i : Fin n, gradNormLogSig c₀ c₁ (φ t) (α t) i * v i
          = ∑ i : Fin n,
              ((∑ a : A, coeffSeg c₀ c₁ (φ t) a * softmaxWt A (α t) a * a.val i) * v i -
                (normLogSig c₀ c₁ (φ t) (α t) * softmaxMean A (α t) i) * v i) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            dsimp only [gradNormLogSig]; ring
        _ = (∑ i : Fin n,
              (∑ a : A, coeffSeg c₀ c₁ (φ t) a * softmaxWt A (α t) a * a.val i) * v i) -
            (∑ i : Fin n,
              (normLogSig c₀ c₁ (φ t) (α t) * softmaxMean A (α t) i) * v i) :=
            Finset.sum_sub_distrib _ _
        _ = (∑ a : A, coeffSeg c₀ c₁ (φ t) a * (softmaxWt A (α t) a *
              ∑ i : Fin n, a.val i * v i)) -
            (∑ a : A, coeffSeg c₀ c₁ (φ t) a * (softmaxWt A (α t) a *
              ∑ i : Fin n, softmaxMean A (α t) i * v i)) := by rw [hpart1, hpart2]
        _ = ∑ a : A, coeffSeg c₀ c₁ (φ t) a * (softmaxWt A (α t) a *
              ∑ i : Fin n, (a.val i - softmaxMean A (α t) i) * v i) := by
            rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun a _ ↦ ?_
            rw [← mul_sub, ← mul_sub, ← Finset.sum_sub_distrib]
            congr 2
            exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hder]
  exact hsum

private lemma exists_grad_lower_bound_on_segment {n : ℕ} {A : Finset (Fin n → ℝ)}
    (hA : A.Nonempty) {c₀ c₁ : A → ℝ}
    (hseg : ∀ t ∈ Set.Icc (0 : ℝ) 1, coeffSeg c₀ c₁ t ∈ positiveDiscriminantComplement A) :
    ∃ δ > 0, ∃ ε > 0, ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ u : Fin n → ℝ,
      |normLogSig c₀ c₁ t u| ≤ δ → ε ^ 2 ≤ normSqGrad c₀ c₁ t u := by
  by_contra hno
  push Not at hno
  have hstep (k : ℕ) : ∃ t ∈ Set.Icc (0 : ℝ) 1, ∃ u : Fin n → ℝ,
      |normLogSig c₀ c₁ t u| ≤ ((k : ℝ) + 1)⁻¹ ∧
        normSqGrad c₀ c₁ t u < (((k : ℝ) + 1)⁻¹) ^ 2 :=
    hno ((k : ℝ) + 1)⁻¹ (by positivity) ((k : ℝ) + 1)⁻¹ (by positivity)
  choose tseq htseq useq hGseq hgradseq using hstep
  have hcp : IsCompact (Set.Icc (0 : ℝ) 1 ×ˢ (closure (posToricCone A) ∩ probSimplex A)) :=
    isCompact_Icc.prod (isCompact_closure_posToricCone_inter_probSimplex A)
  obtain ⟨⟨tstar, y⟩, ⟨htstar, hy_mem⟩, φ, hφ_mono, hpair_tend⟩ :=
    hcp.isSeqCompact (x := fun k ↦ (tseq k, softmaxWt A (useq k)))
      fun k ↦ ⟨htseq k, softmaxWt_mem hA (useq k)⟩
  have ht_tend : Tendsto (fun k ↦ tseq (φ k)) atTop (𝓝 tstar) :=
    (continuous_fst.tendsto _).comp hpair_tend
  have hy_tend : Tendsto (fun k ↦ softmaxWt A (useq (φ k))) atTop (𝓝 y) :=
    (continuous_snd.tendsto _).comp hpair_tend
  have hseg_tend (a : A) : Tendsto (fun k ↦ coeffSeg c₀ c₁ (tseq (φ k)) a) atTop
      (𝓝 (coeffSeg c₀ c₁ tstar a)) := by
    have hcont : Continuous (fun t : ℝ ↦ coeffSeg c₀ c₁ t a) := by
      simp only [coeffSeg, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      fun_prop
    exact (hcont.tendsto tstar).comp ht_tend
  have hinv_tend : Tendsto (fun k : ℕ ↦ ((φ k : ℝ) + 1)⁻¹) atTop (𝓝 (0 : ℝ)) :=
    (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)).comp
      hφ_mono.tendsto_atTop
  have hG_tend : Tendsto (fun k ↦ normLogSig c₀ c₁ (tseq (φ k)) (useq (φ k))) atTop (𝓝 0) :=
    squeeze_zero_norm (fun k ↦ hGseq (φ k)) hinv_tend
  have hG_lim : Tendsto (fun k ↦ normLogSig c₀ c₁ (tseq (φ k)) (useq (φ k))) atTop
      (𝓝 (∑ a : A, coeffSeg c₀ c₁ tstar a * y a)) :=
    tendsto_finsetSum _ fun a _ ↦ (hseg_tend a).mul (tendsto_pi_nhds.mp hy_tend a)
  have h0 : ∑ a : A, coeffSeg c₀ c₁ tstar a * y a = 0 := tendsto_nhds_unique hG_lim hG_tend
  have h1 (i : Fin n) : ∑ a : A, coeffSeg c₀ c₁ tstar a * a.val i * y a = 0 := by
    have hgi_le (k : ℕ) :
        |gradNormLogSig c₀ c₁ (tseq (φ k)) (useq (φ k)) i| ≤ ((φ k : ℝ) + 1)⁻¹ := by
      have hsq : (gradNormLogSig c₀ c₁ (tseq (φ k)) (useq (φ k)) i) ^ 2 ≤
          (((φ k : ℝ) + 1)⁻¹) ^ 2 := by
        calc (gradNormLogSig c₀ c₁ (tseq (φ k)) (useq (φ k)) i) ^ 2
            ≤ normSqGrad c₀ c₁ (tseq (φ k)) (useq (φ k)) :=
              Finset.single_le_sum (fun j _ ↦ sq_nonneg _) (Finset.mem_univ i)
          _ ≤ (((φ k : ℝ) + 1)⁻¹) ^ 2 := (hgradseq (φ k)).le
      have hpos : (0 : ℝ) ≤ ((φ k : ℝ) + 1)⁻¹ := by positivity
      exact abs_le_of_sq_le_sq hsq hpos
    have hgi_zero : Tendsto (fun k ↦ gradNormLogSig c₀ c₁ (tseq (φ k)) (useq (φ k)) i)
        atTop (𝓝 0) := squeeze_zero_norm hgi_le hinv_tend
    have hgi_lim : Tendsto (fun k ↦ gradNormLogSig c₀ c₁ (tseq (φ k)) (useq (φ k)) i)
        atTop (𝓝 (∑ a : A, coeffSeg c₀ c₁ tstar a * y a * a.val i -
          (∑ a : A, coeffSeg c₀ c₁ tstar a * y a) * ∑ a : A, y a * a.val i)) :=
      (tendsto_finsetSum _ fun a _ ↦
        ((hseg_tend a).mul (tendsto_pi_nhds.mp hy_tend a)).mul tendsto_const_nhds).sub
        (hG_lim.mul (tendsto_finsetSum _ fun a _ ↦
          (tendsto_pi_nhds.mp hy_tend a).mul tendsto_const_nhds))
    have hgi_eq := tendsto_nhds_unique hgi_lim hgi_zero
    rw [h0, zero_mul, sub_zero] at hgi_eq
    rw [← hgi_eq]
    exact Finset.sum_congr rfl fun a _ ↦ by ring
  have hst := mem_positiveDiscriminantComplement_iff.mp (hseg tstar htstar)
  exact hst.2 (mem_positiveADiscriminantUnion_of_toric_orth hst.1 hy_mem h0 h1)

/-! ### 3. Globally bounded, globally Lipschitz ODE vector field -/

private lemma lipschitzWith_const_mul {E : Type*} [PseudoMetricSpace E]
    {f : E → ℝ} {K : ℝ≥0} (c : ℝ) (hf : LipschitzWith K f) :
    LipschitzWith (‖c‖₊ * K) (fun u ↦ c * f u) := by
  refine LipschitzWith.of_dist_le_mul fun u v ↦ ?_
  rw [Real.dist_eq, ← mul_sub, abs_mul, NNReal.coe_mul, coe_nnNorm, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hf.dist_le_mul u v) (abs_nonneg c)

private lemma lipschitzWith_finset_sum {E ι : Type*} [PseudoMetricSpace E] (s : Finset ι)
    {f : ι → E → ℝ} {K : ι → ℝ≥0} (hf : ∀ a ∈ s, LipschitzWith (K a) (f a)) :
    LipschitzWith (∑ a ∈ s, K a) (fun u ↦ ∑ a ∈ s, f a u) := by
  refine LipschitzWith.of_dist_le_mul fun u v ↦ ?_
  rw [Real.dist_eq, ← Finset.sum_sub_distrib, NNReal.coe_sum, Finset.sum_mul]
  exact (Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun a ha ↦ (hf a ha).dist_le_mul u v)

private lemma lipschitzWith_mul_of_bdd {E : Type*} [PseudoMetricSpace E]
    {f g : E → ℝ} {Kf Kg Bf Bg : ℝ≥0}
    (hf : LipschitzWith Kf f) (hg : LipschitzWith Kg g)
    (hbf : ∀ u, |f u| ≤ Bf) (hbg : ∀ u, |g u| ≤ Bg) :
    LipschitzWith (Kf * Bg + Bf * Kg) (fun u ↦ f u * g u) := by
  refine LipschitzWith.of_dist_le_mul fun u v ↦ ?_
  rw [Real.dist_eq]
  have hsplit : f u * g u - f v * g v = (f u - f v) * g u + f v * (g u - g v) := by ring
  rw [hsplit]
  calc |(f u - f v) * g u + f v * (g u - g v)|
      ≤ |(f u - f v) * g u| + |f v * (g u - g v)| := abs_add_le _ _
    _ = |f u - f v| * |g u| + |f v| * |g u - g v| := by rw [abs_mul, abs_mul]
    _ ≤ (Kf * dist u v) * Bg + Bf * (Kg * dist u v) := add_le_add
        (mul_le_mul (hf.dist_le_mul u v) (hbg u) (abs_nonneg _) (by positivity))
        (mul_le_mul (hbf v) (hg.dist_le_mul u v) (abs_nonneg _) (by positivity))
    _ = ((Kf * Bg + Bf * Kg : ℝ≥0) : ℝ) * dist u v := by push_cast; ring

private lemma lipschitzWith_inv_of_ge {E : Type*} [PseudoMetricSpace E]
    {f : E → ℝ} {K m : ℝ≥0} (hm : 0 < m) (hf : LipschitzWith K f)
    (hge : ∀ u, (m : ℝ) ≤ f u) :
    LipschitzWith (K / m ^ 2) (fun u ↦ (f u)⁻¹) := by
  refine LipschitzWith.of_dist_le_mul fun u v ↦ ?_
  have hfu : 0 < f u := lt_of_lt_of_le hm (hge u)
  have hfv : 0 < f v := lt_of_lt_of_le hm (hge v)
  rw [Real.dist_eq, inv_sub_inv hfu.ne' hfv.ne', abs_div, abs_mul, abs_of_pos hfu,
    abs_of_pos hfv, abs_sub_comm]
  have hden : (m : ℝ) ^ 2 ≤ f u * f v := by
    rw [sq]; exact mul_le_mul (hge u) (hge v) (by positivity) hfu.le
  calc |f u - f v| / (f u * f v)
      ≤ |f u - f v| / (m : ℝ) ^ 2 :=
        div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) hden
    _ ≤ (K * dist u v) / (m : ℝ) ^ 2 :=
        div_le_div_of_nonneg_right (hf.dist_le_mul u v) (by positivity)
    _ = ((K / m ^ 2 : ℝ≥0) : ℝ) * dist u v := by push_cast; ring

private lemma lipschitzWith_max_const {E : Type*} [PseudoMetricSpace E]
    {f : E → ℝ} {K : ℝ≥0} (c : ℝ) (hf : LipschitzWith K f) :
    LipschitzWith K (fun u ↦ max (f u) c) := by
  refine LipschitzWith.of_dist_le_mul fun u v ↦ ?_
  calc dist (max (f u) c) (max (f v) c)
      ≤ dist (f u) (f v) := by
        rw [Real.dist_eq, Real.dist_eq]
        exact abs_max_sub_max_le_abs (f u) (f v) c
    _ ≤ K * dist u v := hf.dist_le_mul u v

private lemma lipschitzWith_pi_fin {E : Type*} [PseudoMetricSpace E] {n : ℕ}
    {f : E → Fin n → ℝ} {K : ℝ≥0} (hf : ∀ i : Fin n, LipschitzWith K (fun u ↦ f u i)) :
    LipschitzWith K f := by
  refine LipschitzWith.of_dist_le_mul fun u v ↦ ?_
  rw [dist_pi_le_iff (by positivity)]
  exact fun i ↦ (hf i).dist_le_mul u v

private def clamp01 (t : ℝ) : ℝ := max 0 (min 1 t)

private lemma clamp01_mem_Icc (t : ℝ) : clamp01 t ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

private lemma clamp01_of_mem_Icc {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) : clamp01 t = t := by
  simp [clamp01, min_eq_right ht.2, max_eq_right ht.1]

private noncomputable def flowField {n : ℕ} {A : Finset (Fin n → ℝ)} (c₀ c₁ : A → ℝ)
    (ε : ℝ) (t : ℝ) (u : Fin n → ℝ) : Fin n → ℝ :=
  fun i ↦
    -(dtNormLogSig c₀ c₁ u / max (normSqGrad c₀ c₁ (clamp01 t) u) (ε ^ 2)) *
      gradNormLogSig c₀ c₁ (clamp01 t) u i

private lemma lipschitzWith_softmaxWt {n : ℕ} {A : Finset (Fin n → ℝ)} (hA : A.Nonempty) :
    ∃ Kw : ℝ≥0, ∀ a : A, LipschitzWith Kw (fun u ↦ softmaxWt A u a) := by
  let Ma : ℝ := ∑ b : A, ∑ i : Fin n, |b.val i|
  let Cw : ℝ≥0 := ⟨∑ b : A, ∑ i : Fin n, (|b.val i| + Ma),
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity⟩
  refine ⟨Cw, fun a ↦ lipschitzWith_of_nnNorm_fderiv_le
    (fun u ↦ (hasFDerivAt_softmaxWt hA a u).differentiableAt) fun u ↦ ?_⟩
  rw [← NNReal.coe_le_coe, coe_nnNorm, (hasFDerivAt_softmaxWt hA a u).fderiv]
  refine ContinuousLinearMap.opNorm_le_bound _ Cw.val_nonneg fun v ↦ ?_
  simp only [FunLike.coe_smul, FunLike.coe_sum, Pi.smul_apply,
    Finset.sum_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, Real.norm_eq_abs, abs_mul]
  have hmean_le (i : Fin n) : |softmaxMean A u i| ≤ Ma := by
    calc |∑ b : A, softmaxWt A u b * b.val i|
        ≤ ∑ b : A, |softmaxWt A u b * b.val i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ b : A, |b.val i| := Finset.sum_le_sum fun b _ ↦ by
          rw [abs_mul, abs_of_pos (softmaxWt_pos hA u b)]
          exact mul_le_of_le_one_left (abs_nonneg _) (softmaxWt_le_one hA u b)
      _ ≤ Ma := Finset.sum_le_sum fun b _ ↦
          Finset.single_le_sum (f := fun j : Fin n ↦ |b.val j|) (fun j _ ↦ abs_nonneg _)
            (Finset.mem_univ i)
  have hsum_le : |∑ i : Fin n, (a.val i - softmaxMean A u i) * v i| ≤
      (∑ i : Fin n, (|a.val i| + Ma)) * ‖v‖ := by
    rw [Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    rw [abs_mul]
    exact mul_le_mul ((abs_sub _ _).trans (add_le_add le_rfl (hmean_le i)))
      (norm_le_pi_norm v i) (abs_nonneg _) (by positivity)
  have hCw_ge : ∑ i : Fin n, (|a.val i| + Ma) ≤ Cw := by
    change ∑ i : Fin n, (|a.val i| + Ma) ≤ ∑ b : A, ∑ i : Fin n, (|b.val i| + Ma)
    exact Finset.single_le_sum (f := fun b : A ↦ ∑ i : Fin n, (|b.val i| + Ma))
      (fun b _ ↦ Finset.sum_nonneg fun j _ ↦ by positivity) (Finset.mem_univ a)
  calc |softmaxWt A u a| * |∑ i : Fin n, (a.val i - softmaxMean A u i) * v i|
      ≤ 1 * ((∑ i : Fin n, (|a.val i| + Ma)) * ‖v‖) := by
        rw [abs_of_pos (softmaxWt_pos hA u a)]
        exact mul_le_mul (softmaxWt_le_one hA u a) hsum_le (abs_nonneg _) zero_le_one
    _ ≤ Cw * ‖v‖ := by
        rw [one_mul]
        exact mul_le_mul_of_nonneg_right hCw_ge (norm_nonneg v)

private lemma flowField_regularity {n : ℕ} {A : Finset (Fin n → ℝ)} (hA : A.Nonempty)
    (c₀ c₁ : A → ℝ) {ε : ℝ} (hε : 0 < ε) :
    (∃ L : ℝ≥0, ∀ t : ℝ, ∀ u : Fin n → ℝ, ‖flowField c₀ c₁ ε t u‖ ≤ L) ∧
      (∀ u : Fin n → ℝ, Continuous (fun t ↦ flowField c₀ c₁ ε t u)) ∧
      (∃ K : ℝ≥0, ∀ t : ℝ, LipschitzWith K (flowField c₀ c₁ ε t)) := by
  obtain ⟨Kw, hKw⟩ := lipschitzWith_softmaxWt hA
  let Mc : ℝ≥0 := ⟨∑ a : A, (|c₀ a| + |c₁ a|), Finset.sum_nonneg fun _ _ ↦ by positivity⟩
  let Ma : ℝ≥0 := ⟨∑ a : A, ∑ i : Fin n, |a.val i|,
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _⟩
  have hseg_le (t : ℝ) (a : A) : |coeffSeg c₀ c₁ (clamp01 t) a| ≤ |c₀ a| + |c₁ a| := by
    have ht := clamp01_mem_Icc t
    simp only [coeffSeg, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    calc |(1 - clamp01 t) * c₀ a + clamp01 t * c₁ a|
        ≤ |(1 - clamp01 t) * c₀ a| + |clamp01 t * c₁ a| := abs_add_le _ _
      _ = (1 - clamp01 t) * |c₀ a| + clamp01 t * |c₁ a| := by
          rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr ht.2), abs_of_nonneg ht.1]
      _ ≤ 1 * |c₀ a| + 1 * |c₁ a| := add_le_add
          (mul_le_mul_of_nonneg_right (by linarith [ht.1]) (abs_nonneg _))
          (mul_le_mul_of_nonneg_right ht.2 (abs_nonneg _))
      _ = |c₀ a| + |c₁ a| := by ring
  have hcoeff_le (a : A) : |c₁ a - c₀ a| ≤ |c₀ a| + |c₁ a| := by
    calc |c₁ a - c₀ a| ≤ |c₁ a| + |c₀ a| := abs_sub _ _
      _ = |c₀ a| + |c₁ a| := add_comm _ _
  have hdt_le (u : Fin n → ℝ) : |dtNormLogSig c₀ c₁ u| ≤ Mc := by
    calc |∑ a : A, (c₁ a - c₀ a) * softmaxWt A u a|
        ≤ ∑ a : A, |(c₁ a - c₀ a) * softmaxWt A u a| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ a : A, (|c₀ a| + |c₁ a|) := Finset.sum_le_sum fun a _ ↦ by
          rw [abs_mul, abs_of_pos (softmaxWt_pos hA u a)]
          exact (mul_le_of_le_one_right (abs_nonneg _) (softmaxWt_le_one hA u a)).trans
            (hcoeff_le a)
  have hG_le (t : ℝ) (u : Fin n → ℝ) : |normLogSig c₀ c₁ (clamp01 t) u| ≤ Mc := by
    calc |∑ a : A, coeffSeg c₀ c₁ (clamp01 t) a * softmaxWt A u a|
        ≤ ∑ a : A, |coeffSeg c₀ c₁ (clamp01 t) a * softmaxWt A u a| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ a : A, (|c₀ a| + |c₁ a|) := Finset.sum_le_sum fun a _ ↦ by
          rw [abs_mul, abs_of_pos (softmaxWt_pos hA u a)]
          exact (mul_le_of_le_one_right (abs_nonneg _) (softmaxWt_le_one hA u a)).trans
            (hseg_le t a)
  have hμ_le (u : Fin n → ℝ) (i : Fin n) : |softmaxMean A u i| ≤ Ma := by
    calc |∑ a : A, softmaxWt A u a * a.val i|
        ≤ ∑ a : A, |softmaxWt A u a * a.val i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ a : A, |a.val i| := Finset.sum_le_sum fun a _ ↦ by
          rw [abs_mul, abs_of_pos (softmaxWt_pos hA u a)]
          exact mul_le_of_le_one_left (abs_nonneg _) (softmaxWt_le_one hA u a)
      _ ≤ Ma := Finset.sum_le_sum fun a _ ↦
          Finset.single_le_sum (f := fun j : Fin n ↦ |a.val j|) (fun j _ ↦ abs_nonneg _)
            (Finset.mem_univ i)
  let Mg : ℝ≥0 := 2 * (Mc * Ma)
  have hgrad_le (t : ℝ) (u : Fin n → ℝ) (i : Fin n) :
      |gradNormLogSig c₀ c₁ (clamp01 t) u i| ≤ Mg := by
    have h1 : |∑ a : A, coeffSeg c₀ c₁ (clamp01 t) a * softmaxWt A u a * a.val i| ≤
        (Mc : ℝ) * Ma := by
      calc |∑ a : A, coeffSeg c₀ c₁ (clamp01 t) a * softmaxWt A u a * a.val i|
          ≤ ∑ a : A, |coeffSeg c₀ c₁ (clamp01 t) a * softmaxWt A u a * a.val i| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ a : A, (|c₀ a| + |c₁ a|) * Ma := Finset.sum_le_sum fun a _ ↦ by
            rw [abs_mul, abs_mul, abs_of_pos (softmaxWt_pos hA u a)]
            have hai : |a.val i| ≤ Ma := by
              change |a.val i| ≤ ∑ b : A, ∑ j : Fin n, |b.val j|
              exact (Finset.single_le_sum (f := fun j : Fin n ↦ |a.val j|)
                (fun j _ ↦ abs_nonneg _) (Finset.mem_univ i)).trans
                (Finset.single_le_sum (f := fun b : A ↦ ∑ j : Fin n, |b.val j|)
                  (fun b _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ a))
            exact mul_le_mul ((mul_le_of_le_one_right (abs_nonneg _)
              (softmaxWt_le_one hA u a)).trans (hseg_le t a)) hai (abs_nonneg _) (by positivity)
        _ = (Mc : ℝ) * Ma := by rw [← Finset.sum_mul]; rfl
    calc |gradNormLogSig c₀ c₁ (clamp01 t) u i|
        ≤ |∑ a : A, coeffSeg c₀ c₁ (clamp01 t) a * softmaxWt A u a * a.val i| +
            |normLogSig c₀ c₁ (clamp01 t) u * softmaxMean A u i| := abs_sub _ _
      _ ≤ (Mc : ℝ) * Ma + (Mc : ℝ) * Ma := by
          rw [abs_mul]
          exact add_le_add h1 (mul_le_mul (hG_le t u) (hμ_le u i) (abs_nonneg _) Mc.val_nonneg)
      _ = Mg := by push_cast [Mg]; ring
  let mε : ℝ≥0 := ⟨ε ^ 2, sq_nonneg ε⟩
  have hmε : 0 < mε := by exact_mod_cast sq_pos_of_pos hε
  refine ⟨⟨(Mc / mε) * Mg, fun t u ↦ ?_⟩, fun u ↦ ?_, ?_⟩
  · rw [pi_norm_le_iff_of_nonneg (by positivity)]
    intro i
    simp only [flowField, Real.norm_eq_abs, neg_mul, abs_neg, abs_mul, abs_div]
    have hden_ge : (mε : ℝ) ≤ max (normSqGrad c₀ c₁ (clamp01 t) u) (ε ^ 2) := le_max_right _ _
    have hden_pos : 0 < max (normSqGrad c₀ c₁ (clamp01 t) u) (ε ^ 2) := lt_of_lt_of_le hmε hden_ge
    rw [abs_of_pos hden_pos]
    calc |dtNormLogSig c₀ c₁ u| / max (normSqGrad c₀ c₁ (clamp01 t) u) (ε ^ 2) *
          |gradNormLogSig c₀ c₁ (clamp01 t) u i|
        ≤ (Mc : ℝ) / mε * Mg := mul_le_mul
          (div_le_div₀ Mc.val_nonneg (hdt_le u) hmε hden_ge) (hgrad_le t u i) (abs_nonneg _)
              (by positivity)
      _ = ((Mc / mε * Mg : ℝ≥0) : ℝ) := by push_cast; rfl
  · have hcl : Continuous clamp01 := continuous_const.max (continuous_const.min continuous_id)
    have hseg_c (a : A) : Continuous (fun t : ℝ ↦ coeffSeg c₀ c₁ (clamp01 t) a) := by
      simp only [coeffSeg, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      fun_prop
    have hG_c : Continuous (fun t : ℝ ↦ normLogSig c₀ c₁ (clamp01 t) u) :=
      continuous_finsetSum _ fun a _ ↦ (hseg_c a).mul continuous_const
    have hgrad_c (i : Fin n) : Continuous (fun t : ℝ ↦ gradNormLogSig c₀ c₁ (clamp01 t) u i) :=
      (continuous_finsetSum _ fun a _ ↦ ((hseg_c a).mul continuous_const).mul continuous_const).sub
        (hG_c.mul continuous_const)
    have hnsq_c : Continuous (fun t : ℝ ↦ normSqGrad c₀ c₁ (clamp01 t) u) :=
      continuous_finsetSum _ fun i _ ↦ (hgrad_c i).pow 2
    refine continuous_pi fun i ↦ ?_
    exact (continuous_const.div (hnsq_c.max continuous_const) fun t ↦
      (lt_of_lt_of_le (sq_pos_of_pos hε) (le_max_right _ _)).ne').neg.mul (hgrad_c i)
  · have hMc_coe : (Mc : ℝ) = ∑ a : A, (|c₀ a| + |c₁ a|) := rfl
    have hMa_coe : (Ma : ℝ) = ∑ a : A, ∑ i : Fin n, |a.val i| := rfl
    have hmε_real : (0 : ℝ) < (mε : ℝ) := NNReal.coe_pos.mpr hmε
    let Kdt : ℝ≥0 := Mc * Kw
    have hdt_lip : LipschitzWith Kdt (dtNormLogSig c₀ c₁) := by
      have h1 := lipschitzWith_finset_sum Finset.univ
        fun a (_ : a ∈ Finset.univ) ↦ lipschitzWith_const_mul (c₁ a - c₀ a) (hKw a)
      refine h1.weaken ?_
      rw [← NNReal.coe_le_coe]
      simp only [Kdt, NNReal.coe_sum, NNReal.coe_mul, coe_nnNorm, Real.norm_eq_abs, hMc_coe,
        Finset.sum_mul]
      exact Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_right (hcoeff_le a) Kw.val_nonneg
    let KG : ℝ≥0 := Mc * Kw
    have hG_lip (t : ℝ) : LipschitzWith KG (normLogSig c₀ c₁ (clamp01 t)) := by
      have h1 := lipschitzWith_finset_sum Finset.univ
        fun a (_ : a ∈ Finset.univ) ↦
          lipschitzWith_const_mul (coeffSeg c₀ c₁ (clamp01 t) a) (hKw a)
      refine h1.weaken ?_
      rw [← NNReal.coe_le_coe]
      simp only [KG, NNReal.coe_sum, NNReal.coe_mul, coe_nnNorm, Real.norm_eq_abs, hMc_coe,
        Finset.sum_mul]
      exact Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_right (hseg_le t a) Kw.val_nonneg
    let Kμ : ℝ≥0 := Ma * Kw
    have hμ_lip (i : Fin n) : LipschitzWith Kμ (fun u ↦ softmaxMean A u i) := by
      have h1 := lipschitzWith_finset_sum Finset.univ
        fun a (_ : a ∈ Finset.univ) ↦ lipschitzWith_const_mul (a.val i) (hKw a)
      have heq : (fun u ↦ softmaxMean A u i) = fun u ↦ ∑ a : A, a.val i * softmaxWt A u a := by
        ext u; exact Finset.sum_congr rfl fun a _ ↦ mul_comm _ _
      rw [heq]
      refine h1.weaken ?_
      rw [← NNReal.coe_le_coe]
      simp only [Kμ, NNReal.coe_sum, NNReal.coe_mul, coe_nnNorm, Real.norm_eq_abs, hMa_coe]
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_right
        (Finset.single_le_sum (f := fun j : Fin n ↦ |a.val j|) (fun j _ ↦ abs_nonneg _)
          (Finset.mem_univ i)) Kw.val_nonneg
    let Kgrad : ℝ≥0 := Mc * Ma * Kw + (KG * Ma + Mc * Kμ)
    have hgrad_lip (t : ℝ) (i : Fin n) :
        LipschitzWith Kgrad (fun u ↦ gradNormLogSig c₀ c₁ (clamp01 t) u i) := by
      have hterm1 : LipschitzWith (Mc * Ma * Kw)
          (fun u ↦ ∑ a : A, coeffSeg c₀ c₁ (clamp01 t) a * softmaxWt A u a * a.val i) := by
        have h1 := lipschitzWith_finset_sum Finset.univ
          fun a (_ : a ∈ Finset.univ) ↦
            lipschitzWith_const_mul (coeffSeg c₀ c₁ (clamp01 t) a * a.val i) (hKw a)
        have heq : (fun u ↦ ∑ a : A, coeffSeg c₀ c₁ (clamp01 t) a * softmaxWt A u a * a.val i) =
            fun u ↦ ∑ a : A, (coeffSeg c₀ c₁ (clamp01 t) a * a.val i) * softmaxWt A u a := by
          ext u; exact Finset.sum_congr rfl fun a _ ↦ by ring
        rw [heq]
        refine h1.weaken ?_
        rw [← NNReal.coe_le_coe]
        simp only [NNReal.coe_sum, NNReal.coe_mul, coe_nnNorm, Real.norm_eq_abs, hMc_coe,
          Finset.sum_mul]
        refine Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_right ?_ Kw.val_nonneg
        rw [abs_mul]
        have hai : |a.val i| ≤ Ma := by
          change |a.val i| ≤ ∑ b : A, ∑ j : Fin n, |b.val j|
          exact (Finset.single_le_sum (f := fun j : Fin n ↦ |a.val j|)
            (fun j _ ↦ abs_nonneg _) (Finset.mem_univ i)).trans
            (Finset.single_le_sum (f := fun b : A ↦ ∑ j : Fin n, |b.val j|)
              (fun b _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ a))
        exact mul_le_mul (hseg_le t a) hai (abs_nonneg _) (by positivity)
      have hterm2 : LipschitzWith (KG * Ma + Mc * Kμ)
          (fun u ↦ normLogSig c₀ c₁ (clamp01 t) u * softmaxMean A u i) :=
        lipschitzWith_mul_of_bdd (hG_lip t) (hμ_lip i) (hG_le t) (fun u ↦ hμ_le u i)
      exact hterm1.sub hterm2
    let Knsq : ℝ≥0 := n * (Kgrad * Mg + Mg * Kgrad)
    have hnsq_lip (t : ℝ) : LipschitzWith Knsq (normSqGrad c₀ c₁ (clamp01 t)) := by
      have hsq (i : Fin n) : LipschitzWith (Kgrad * Mg + Mg * Kgrad)
          (fun u ↦ (gradNormLogSig c₀ c₁ (clamp01 t) u i) ^ 2) := by
        simpa only [sq] using lipschitzWith_mul_of_bdd (hgrad_lip t i) (hgrad_lip t i)
          (fun u ↦ hgrad_le t u i) (fun u ↦ hgrad_le t u i)
      have h1 := lipschitzWith_finset_sum Finset.univ fun i (_ : i ∈ Finset.univ) ↦ hsq i
      refine h1.weaken ?_
      simp [Knsq, mul_add]
    let Kinv : ℝ≥0 := Knsq / mε ^ 2
    have hinv_lip (t : ℝ) :
        LipschitzWith Kinv (fun u ↦ (max (normSqGrad c₀ c₁ (clamp01 t) u) (ε ^ 2))⁻¹) :=
      lipschitzWith_inv_of_ge hmε (lipschitzWith_max_const (ε ^ 2) (hnsq_lip t))
        (fun u ↦ le_max_right _ _)
    have hinv_le (t : ℝ) (u : Fin n → ℝ) :
        |(max (normSqGrad c₀ c₁ (clamp01 t) u) (ε ^ 2))⁻¹| ≤ (mε⁻¹ : ℝ≥0) := by
      have hge : (mε : ℝ) ≤ max (normSqGrad c₀ c₁ (clamp01 t) u) (ε ^ 2) := le_max_right _ _
      rw [abs_of_pos (inv_pos.mpr (lt_of_lt_of_le hmε_real hge)), NNReal.coe_inv]
      exact inv_anti₀ hmε_real hge
    let Kq : ℝ≥0 := Kdt * mε⁻¹ + Mc * Kinv
    have hq_lip (t : ℝ) :
        LipschitzWith Kq (fun u ↦ -(dtNormLogSig c₀ c₁ u /
          max (normSqGrad c₀ c₁ (clamp01 t) u) (ε ^ 2))) := by
      have h1 : LipschitzWith Kq
          (fun u ↦ -(dtNormLogSig c₀ c₁ u *
            (max (normSqGrad c₀ c₁ (clamp01 t) u) (ε ^ 2))⁻¹)) :=
        (lipschitzWith_mul_of_bdd hdt_lip (hinv_lip t) hdt_le (hinv_le t)).neg
      have heq : (fun u ↦ -(dtNormLogSig c₀ c₁ u /
            max (normSqGrad c₀ c₁ (clamp01 t) u) (ε ^ 2))) =
          fun u ↦ -(dtNormLogSig c₀ c₁ u *
            (max (normSqGrad c₀ c₁ (clamp01 t) u) (ε ^ 2))⁻¹) := by
        ext u; rw [div_eq_mul_inv]
      rw [heq]
      exact h1
    have hq_le (t : ℝ) (u : Fin n → ℝ) :
        |-(dtNormLogSig c₀ c₁ u / max (normSqGrad c₀ c₁ (clamp01 t) u) (ε ^ 2))| ≤
          (Mc * mε⁻¹ : ℝ≥0) := by
      have hge : (mε : ℝ) ≤ max (normSqGrad c₀ c₁ (clamp01 t) u) (ε ^ 2) := le_max_right _ _
      rw [abs_neg, abs_div, abs_of_pos (lt_of_lt_of_le hmε_real hge)]
      simpa only [div_eq_mul_inv, NNReal.coe_mul, NNReal.coe_inv] using
        mul_le_mul (hdt_le u) (inv_anti₀ hmε_real hge)
          (inv_nonneg.mpr (lt_of_lt_of_le hmε_real hge).le) Mc.val_nonneg
    refine ⟨Kq * Mg + Mc * mε⁻¹ * Kgrad, fun t ↦ lipschitzWith_pi_fin fun i ↦ ?_⟩
    exact lipschitzWith_mul_of_bdd (hq_lip t) (hgrad_lip t i) (hq_le t) (fun u ↦ hgrad_le t u i)

/-! ### 4. Picard–Lindelöf flows, zero-set invariance, and segment homeomorphism -/

private lemma hasDerivWithinAt_Ici_of_Icc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {α : ℝ → E} {v : ℝ → E} (hα : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt α (v t) (Set.Icc 0 1) t)
    {t : ℝ} (ht : t ∈ Set.Ico (0 : ℝ) 1) :
    HasDerivWithinAt α (v t) (Set.Ici t) t :=
  (hα t ⟨ht.1, ht.2.le⟩).mono_of_mem_nhdsWithin
    (Filter.mem_of_superset (Ico_mem_nhdsGE ht.2) fun _ h ↦ ⟨ht.1.trans h.1, h.2.le⟩)

private lemma eq_zero_at_one_of_zero_at_zero {g : ℝ → ℝ} (hcont : ContinuousOn g (Set.Icc 0 1))
    (hg0 : g 0 = 0) {δ : ℝ} (hδ : 0 < δ)
    (hderiv : ∀ t ∈ Set.Icc (0 : ℝ) 1, |g t| ≤ δ → HasDerivWithinAt g 0 (Set.Icc 0 1) t) :
    g 1 = 0 := by
  let T : Set ℝ := {t ∈ Set.Icc (0 : ℝ) 1 | g t = 0}
  have h0T : (0 : ℝ) ∈ T := ⟨⟨le_rfl, zero_le_one⟩, hg0⟩
  have hbdd : BddAbove T := ⟨1, fun _ ht ↦ ht.1.2⟩
  have hT_closed : IsClosed T := by
    have hpre : T = Set.Icc (0 : ℝ) 1 ∩ g ⁻¹' {0} := by ext t; simp [T]
    rw [hpre]
    exact hcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
  let tstar : ℝ := sSup T
  have htstar_mem : tstar ∈ T := hT_closed.csSup_mem ⟨0, h0T⟩ hbdd
  have htstar_eq1 : tstar = 1 := by
    by_contra hne
    have hlt : tstar < 1 := lt_of_le_of_ne htstar_mem.1.2 hne
    have hc : ContinuousWithinAt g (Set.Icc 0 1) tstar := hcont tstar htstar_mem.1
    have hmem : {t | |g t| ≤ δ} ∈ 𝓝[Set.Icc (0 : ℝ) 1] tstar := by
      have hball : Metric.ball (g tstar) δ ∈ 𝓝 (g tstar) := Metric.ball_mem_nhds _ hδ
      filter_upwards [hc.preimage_mem_nhdsWithin hball] with t ht
      rw [Set.mem_preimage, Metric.mem_ball, Real.dist_eq, htstar_mem.2, sub_zero] at ht
      exact ht.le
    rw [Metric.mem_nhdsWithin_iff] at hmem
    obtain ⟨ρ, hρ, hsub⟩ := hmem
    let r : ℝ := min (ρ / 2) (1 - tstar)
    have hr : 0 < r := lt_min (half_pos hρ) (sub_pos.mpr hlt)
    have htr_le1 : tstar + r ≤ 1 := by linarith [min_le_right (ρ / 2) (1 - tstar)]
    have hsub_Icc : Set.Icc tstar (tstar + r) ⊆ Set.Icc (0 : ℝ) 1 :=
      fun t ht ↦ ⟨htstar_mem.1.1.trans ht.1, ht.2.trans htr_le1⟩
    have hderiv_sub : ∀ t ∈ Set.Icc tstar (tstar + r),
        HasDerivWithinAt g 0 (Set.Icc tstar (tstar + r)) t := fun t ht ↦ by
      have ht_ball : t ∈ Metric.ball tstar ρ := by
        rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1)]
        linarith [ht.2, min_le_left (ρ / 2) (1 - tstar)]
      exact (hderiv t (hsub_Icc ht) (hsub ⟨ht_ball, hsub_Icc ht⟩)).mono hsub_Icc
    have hconst : g (tstar + r) = g tstar :=
      (convex_Icc tstar (tstar + r)).is_const_of_fderivWithin_eq_zero
        (fun t ht ↦ (hderiv_sub t ht).differentiableWithinAt)
        (fun t ht ↦ by
          rw [(hderiv_sub t ht).hasFDerivWithinAt.fderivWithin
            (uniqueDiffOn_Icc (by linarith : tstar < tstar + r) t ht)]
          simp)
        ⟨by linarith, le_rfl⟩ ⟨le_rfl, by linarith⟩
    have hmemT : tstar + r ∈ T := ⟨hsub_Icc ⟨by linarith, le_rfl⟩, hconst.trans htstar_mem.2⟩
    linarith [le_csSup hbdd hmemT]
  rw [← htstar_eq1]
  exact htstar_mem.2

private lemma positiveZeroLocus_homeomorph_of_segment {n : ℕ} {A : Finset (Fin n → ℝ)}
    (hA : A.Nonempty) {c₀ c₁ : A → ℝ}
    (hseg : ∀ t ∈ Set.Icc (0 : ℝ) 1, coeffSeg c₀ c₁ t ∈ positiveDiscriminantComplement A) :
    Nonempty (positiveZeroLocus A c₀ ≃ₜ positiveZeroLocus A c₁) := by
  obtain ⟨δ, hδ, ε, hε, hgrad_lb⟩ := exists_grad_lower_bound_on_segment hA hseg
  obtain ⟨⟨L, hL⟩, hcontV, ⟨K, hKV⟩⟩ := flowField_regularity hA c₀ c₁ hε
  let V : ℝ → (Fin n → ℝ) → (Fin n → ℝ) := flowField c₀ c₁ ε
  let W : ℝ → (Fin n → ℝ) → (Fin n → ℝ) := fun s u ↦ -V (1 - s) u
  have hKW (s : ℝ) : LipschitzWith K (W s) := (hKV (1 - s)).neg
  have hPL_V (u₀ : Fin n → ℝ) :
      IsPicardLindelof V (⟨0, le_rfl, zero_le_one⟩ : Set.Icc (0 : ℝ) 1) u₀ L 0 L K :=
    { lipschitzOnWith := fun t _ ↦ (hKV t).lipschitzOnWith
      continuousOn := fun u _ ↦ (hcontV u).continuousOn
      norm_le := fun t _ u _ ↦ hL t u
      mul_max_le := by simp }
  have hPL_W (w₀ : Fin n → ℝ) :
      IsPicardLindelof W (⟨0, le_rfl, zero_le_one⟩ : Set.Icc (0 : ℝ) 1) w₀ L 0 L K :=
    { lipschitzOnWith := fun s _ ↦ (hKW s).lipschitzOnWith
      continuousOn := fun u _ ↦
        ((hcontV u).comp (continuous_const.sub continuous_id)).neg.continuousOn
      norm_le := fun s _ u _ ↦ by simpa [W] using hL (1 - s) u
      mul_max_le := by simp }
  choose α hα0 hα' using fun u₀ ↦ (hPL_V u₀).exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  choose β hβ0 hβ' using fun w₀ ↦ (hPL_W w₀).exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  let fwd : (Fin n → ℝ) → (Fin n → ℝ) := fun u₀ ↦ α u₀ 1
  let bwd : (Fin n → ℝ) → (Fin n → ℝ) := fun w₀ ↦ β w₀ 1
  have hfwd_cont : Continuous fwd := by
    have hlip : LipschitzWith ⟨Real.exp K, (Real.exp_pos _).le⟩ fwd :=
      LipschitzWith.of_dist_le_mul fun u₀ v₀ ↦ by
        have hgr := dist_le_of_trajectories_ODE hKV
          (fun t ht ↦ (hα' u₀ t ht).continuousWithinAt)
          (fun t ht ↦ hasDerivWithinAt_Ici_of_Icc (hα' u₀) ht)
          (fun t ht ↦ (hα' v₀ t ht).continuousWithinAt)
          (fun t ht ↦ hasDerivWithinAt_Ici_of_Icc (hα' v₀) ht)
          (by rw [hα0 u₀, hα0 v₀]) 1 ⟨zero_le_one, le_rfl⟩
        change dist (α u₀ 1) (α v₀ 1) ≤ Real.exp K * dist u₀ v₀
        simpa only [sub_zero, mul_one, mul_comm (dist u₀ v₀)] using hgr
    exact hlip.continuous
  have hbwd_cont : Continuous bwd := by
    have hlip : LipschitzWith ⟨Real.exp K, (Real.exp_pos _).le⟩ bwd :=
      LipschitzWith.of_dist_le_mul fun u₀ v₀ ↦ by
        have hgr := dist_le_of_trajectories_ODE hKW
          (fun s hs ↦ (hβ' u₀ s hs).continuousWithinAt)
          (fun s hs ↦ hasDerivWithinAt_Ici_of_Icc (hβ' u₀) hs)
          (fun s hs ↦ (hβ' v₀ s hs).continuousWithinAt)
          (fun s hs ↦ hasDerivWithinAt_Ici_of_Icc (hβ' v₀) hs)
          (by rw [hβ0 u₀, hβ0 v₀]) 1 ⟨zero_le_one, le_rfl⟩
        change dist (β u₀ 1) (β v₀ 1) ≤ Real.exp K * dist u₀ v₀
        simpa only [sub_zero, mul_one, mul_comm (dist u₀ v₀)] using hgr
    exact hlip.continuous
  have hbwd_fwd (u₀ : Fin n → ℝ) : bwd (fwd u₀) = u₀ := by
    have hrev : ∀ s ∈ Set.Icc (0 : ℝ) 1,
        HasDerivWithinAt (fun τ ↦ α u₀ (1 - τ)) (W s (α u₀ (1 - s))) (Set.Icc 0 1) s :=
      fun s hs ↦ by
        have h1s : 1 - s ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hs.2], by linarith [hs.1]⟩
        have hc := HasDerivWithinAt.scomp s (hα' u₀ (1 - s) h1s)
          ((hasDerivWithinAt_const s (Set.Icc (0 : ℝ) 1) (1 : ℝ)).sub
            (hasDerivWithinAt_id s (Set.Icc (0 : ℝ) 1)))
          (fun τ hτ ↦ ⟨by linarith [hτ.2], by linarith [hτ.1]⟩)
        have hder : (0 - 1 : ℝ) • V (1 - s) (α u₀ (1 - s)) = W s (α u₀ (1 - s)) := by
          simp only [zero_sub, neg_one_smul, W]
        rw [hder] at hc
        exact hc
    have heq := ODE_solution_unique hKW
      (fun s hs ↦ (hβ' (fwd u₀) s hs).continuousWithinAt)
      (fun s hs ↦ hasDerivWithinAt_Ici_of_Icc (hβ' (fwd u₀)) hs)
      (fun s hs ↦ (hrev s hs).continuousWithinAt)
      (fun s hs ↦ hasDerivWithinAt_Ici_of_Icc hrev hs)
      (by simp [hβ0, fwd])
    have h1 := heq ⟨zero_le_one, le_rfl⟩
    simpa [bwd, hα0] using h1
  have hfwd_bwd (w₀ : Fin n → ℝ) : fwd (bwd w₀) = w₀ := by
    have hrev : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        HasDerivWithinAt (fun τ ↦ β w₀ (1 - τ)) (V t (β w₀ (1 - t))) (Set.Icc 0 1) t :=
      fun t ht ↦ by
        have h1t : 1 - t ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
        have hc := HasDerivWithinAt.scomp t (hβ' w₀ (1 - t) h1t)
          ((hasDerivWithinAt_const t (Set.Icc (0 : ℝ) 1) (1 : ℝ)).sub
            (hasDerivWithinAt_id t (Set.Icc (0 : ℝ) 1)))
          (fun τ hτ ↦ ⟨by linarith [hτ.2], by linarith [hτ.1]⟩)
        have hder : (0 - 1 : ℝ) • W (1 - t) (β w₀ (1 - t)) = V t (β w₀ (1 - t)) := by
          simp only [zero_sub, neg_one_smul, W, sub_sub_cancel, neg_neg]
        rw [hder] at hc
        exact hc
    have heq := ODE_solution_unique hKV
      (fun t ht ↦ (hα' (bwd w₀) t ht).continuousWithinAt)
      (fun t ht ↦ hasDerivWithinAt_Ici_of_Icc (hα' (bwd w₀)) ht)
      (fun t ht ↦ (hrev t ht).continuousWithinAt)
      (fun t ht ↦ hasDerivWithinAt_Ici_of_Icc hrev ht)
      (by simp [hα0, bwd])
    have h1 := heq ⟨zero_le_one, le_rfl⟩
    simpa [fwd, hβ0] using h1
  have hfwd_zero {u₀ : Fin n → ℝ} (hu₀ : normLogSig c₀ c₁ 0 u₀ = 0) :
      normLogSig c₀ c₁ 1 (fwd u₀) = 0 := by
    refine eq_zero_at_one_of_zero_at_zero (g := fun t ↦ normLogSig c₀ c₁ t (α u₀ t))
      (fun t ht ↦ (hasDerivWithinAt_normLogSig_comp hA c₀ c₁ (hasDerivWithinAt_id t _)
        (hα' u₀ t ht)).continuousWithinAt)
      (by simpa [hα0] using hu₀) hδ fun t ht hle ↦ ?_
    have hd := hasDerivWithinAt_normLogSig_comp hA c₀ c₁ (hasDerivWithinAt_id t _) (hα' u₀ t ht)
    have hge : ε ^ 2 ≤ normSqGrad c₀ c₁ t (α u₀ t) := hgrad_lb t ht (α u₀ t) hle
    have hpos : 0 < normSqGrad c₀ c₁ t (α u₀ t) := lt_of_lt_of_le (sq_pos_of_pos hε) hge
    have hsum : ∑ i : Fin n, gradNormLogSig c₀ c₁ t (α u₀ t) i * V t (α u₀ t) i =
        -dtNormLogSig c₀ c₁ (α u₀ t) := by
      simp only [V, flowField, clamp01_of_mem_Icc ht, max_eq_left hge]
      calc ∑ i : Fin n, gradNormLogSig c₀ c₁ t (α u₀ t) i *
            (-(dtNormLogSig c₀ c₁ (α u₀ t) / normSqGrad c₀ c₁ t (α u₀ t)) *
              gradNormLogSig c₀ c₁ t (α u₀ t) i)
          = -(dtNormLogSig c₀ c₁ (α u₀ t) / normSqGrad c₀ c₁ t (α u₀ t)) *
              ∑ i : Fin n, (gradNormLogSig c₀ c₁ t (α u₀ t) i) ^ 2 := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun i _ ↦ by ring
        _ = -dtNormLogSig c₀ c₁ (α u₀ t) := by
            change -(dtNormLogSig c₀ c₁ (α u₀ t) / normSqGrad c₀ c₁ t (α u₀ t)) *
              normSqGrad c₀ c₁ t (α u₀ t) = _
            field_simp [hpos.ne']
    have hder : (1 : ℝ) * dtNormLogSig c₀ c₁ (α u₀ t) +
        ∑ i : Fin n, gradNormLogSig c₀ c₁ (id t) (α u₀ t) i * V t (α u₀ t) i = 0 := by
      simp only [id_eq, one_mul, hsum, add_neg_cancel]
    rw [hder] at hd
    exact hd
  have hbwd_zero {w₀ : Fin n → ℝ} (hw₀ : normLogSig c₀ c₁ 1 w₀ = 0) :
      normLogSig c₀ c₁ 0 (bwd w₀) = 0 := by
    have h1 := eq_zero_at_one_of_zero_at_zero (g := fun s ↦ normLogSig c₀ c₁ (1 - s) (β w₀ s))
      (fun s hs ↦ (hasDerivWithinAt_normLogSig_comp hA c₀ c₁
        ((hasDerivWithinAt_const s _ (1 : ℝ)).sub (hasDerivWithinAt_id s _))
        (hβ' w₀ s hs)).continuousWithinAt)
      (by simpa [hβ0] using hw₀) hδ fun s hs hle ↦ ?_
    · simpa [bwd] using h1
    · have hsub_d : HasDerivWithinAt (fun τ : ℝ ↦ 1 - τ) (0 - 1) (Set.Icc 0 1) s :=
        (hasDerivWithinAt_const s (Set.Icc (0 : ℝ) 1) (1 : ℝ)).sub
          (hasDerivWithinAt_id s (Set.Icc (0 : ℝ) 1))
      have hd := hasDerivWithinAt_normLogSig_comp hA c₀ c₁ hsub_d (hβ' w₀ s hs)
      have h1s : 1 - s ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hs.2], by linarith [hs.1]⟩
      have hge : ε ^ 2 ≤ normSqGrad c₀ c₁ (1 - s) (β w₀ s) := hgrad_lb (1 - s) h1s (β w₀ s) hle
      have hpos : 0 < normSqGrad c₀ c₁ (1 - s) (β w₀ s) := lt_of_lt_of_le (sq_pos_of_pos hε) hge
      have hsum : ∑ i : Fin n, gradNormLogSig c₀ c₁ (1 - s) (β w₀ s) i * W s (β w₀ s) i =
          dtNormLogSig c₀ c₁ (β w₀ s) := by
        simp only [W, V, flowField, Pi.neg_apply, clamp01_of_mem_Icc h1s, max_eq_left hge,
          neg_mul, neg_neg]
        calc ∑ i : Fin n, gradNormLogSig c₀ c₁ (1 - s) (β w₀ s) i *
              (dtNormLogSig c₀ c₁ (β w₀ s) / normSqGrad c₀ c₁ (1 - s) (β w₀ s) *
                gradNormLogSig c₀ c₁ (1 - s) (β w₀ s) i)
            = (dtNormLogSig c₀ c₁ (β w₀ s) / normSqGrad c₀ c₁ (1 - s) (β w₀ s)) *
                ∑ i : Fin n, (gradNormLogSig c₀ c₁ (1 - s) (β w₀ s) i) ^ 2 := by
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun i _ ↦ by ring
          _ = dtNormLogSig c₀ c₁ (β w₀ s) := by
              change (dtNormLogSig c₀ c₁ (β w₀ s) / normSqGrad c₀ c₁ (1 - s) (β w₀ s)) *
                normSqGrad c₀ c₁ (1 - s) (β w₀ s) = _
              field_simp [hpos.ne']
      have hder : (0 - 1 : ℝ) * dtNormLogSig c₀ c₁ (β w₀ s) +
          ∑ i : Fin n, gradNormLogSig c₀ c₁ (1 - s) (β w₀ s) i * W s (β w₀ s) i = 0 := by
        rw [hsum]; ring
      rw [hder] at hd
      exact hd
  have hzero0 (u : Fin n → ℝ) :
      signomialEval A c₀ (fun i ↦ Real.exp (u i)) = 0 ↔ normLogSig c₀ c₁ 0 u = 0 := by
    have hZ : softmaxDenom A u ≠ 0 := (softmaxDenom_pos hA u).ne'
    have heq : normLogSig c₀ c₁ 0 u =
        signomialEval A c₀ (fun i ↦ Real.exp (u i)) / softmaxDenom A u := by
      simp only [normLogSig, coeffSeg, sub_zero, one_smul, zero_smul, add_zero, softmaxWt,
        signomialEval_def, monomialRpow_exp]
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun a _ ↦ (mul_div_assoc _ _ _).symm
    rw [heq, div_eq_zero_iff, or_iff_left hZ]
  have hzero1 (u : Fin n → ℝ) :
      signomialEval A c₁ (fun i ↦ Real.exp (u i)) = 0 ↔ normLogSig c₀ c₁ 1 u = 0 := by
    have hZ : softmaxDenom A u ≠ 0 := (softmaxDenom_pos hA u).ne'
    have heq : normLogSig c₀ c₁ 1 u =
        signomialEval A c₁ (fun i ↦ Real.exp (u i)) / softmaxDenom A u := by
      simp only [normLogSig, coeffSeg, sub_self, zero_smul, one_smul, zero_add, softmaxWt,
        signomialEval_def, monomialRpow_exp]
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun a _ ↦ (mul_div_assoc _ _ _).symm
    rw [heq, div_eq_zero_iff, or_iff_left hZ]
  have hmem1 {x : Fin n → ℝ} (hx : x ∈ positiveZeroLocus A c₀) :
      (fun i ↦ Real.exp (fwd (fun j ↦ Real.log (x j)) i)) ∈ positiveZeroLocus A c₁ := by
    rw [mem_positiveZeroLocus_iff] at hx ⊢
    refine ⟨exp_mem_posOrthant _, (hzero1 _).mpr (hfwd_zero ((hzero0 _).mp ?_))⟩
    have hxexp : (fun i ↦ Real.exp (Real.log (x i))) = x :=
      funext fun i ↦ Real.exp_log (mem_posOrthant_iff.mp hx.1 i)
    rw [hxexp]; exact hx.2
  have hmem0 {y : Fin n → ℝ} (hy : y ∈ positiveZeroLocus A c₁) :
      (fun i ↦ Real.exp (bwd (fun j ↦ Real.log (y j)) i)) ∈ positiveZeroLocus A c₀ := by
    rw [mem_positiveZeroLocus_iff] at hy ⊢
    refine ⟨exp_mem_posOrthant _, (hzero0 _).mpr (hbwd_zero ((hzero1 _).mp ?_))⟩
    have hyexp : (fun i ↦ Real.exp (Real.log (y i))) = y :=
      funext fun i ↦ Real.exp_log (mem_posOrthant_iff.mp hy.1 i)
    rw [hyexp]; exact hy.2
  refine ⟨{
    toFun := fun x ↦ ⟨fun i ↦ Real.exp (fwd (fun j ↦ Real.log (x.val j)) i), hmem1 x.property⟩
    invFun := fun y ↦ ⟨fun i ↦ Real.exp (bwd (fun j ↦ Real.log (y.val j)) i), hmem0 y.property⟩
    left_inv := fun x ↦ Subtype.ext <| funext fun i ↦ by
      dsimp only
      have hlog : (fun j ↦ Real.log (Real.exp (fwd (fun k ↦ Real.log (x.val k)) j))) =
          fwd (fun k ↦ Real.log (x.val k)) := funext fun j ↦ Real.log_exp _
      rw [hlog, hbwd_fwd,
        Real.exp_log (mem_posOrthant_iff.mp (mem_positiveZeroLocus_iff.mp x.property).1 i)]
    right_inv := fun y ↦ Subtype.ext <| funext fun i ↦ by
      dsimp only
      have hlog : (fun j ↦ Real.log (Real.exp (bwd (fun k ↦ Real.log (y.val k)) j))) =
          bwd (fun k ↦ Real.log (y.val k)) := funext fun j ↦ Real.log_exp _
      rw [hlog, hfwd_bwd,
        Real.exp_log (mem_posOrthant_iff.mp (mem_positiveZeroLocus_iff.mp y.property).1 i)]
    continuous_toFun := by
      refine Continuous.subtype_mk (continuous_pi fun i ↦ Real.continuous_exp.comp ?_) _
      refine (continuous_apply i).comp (hfwd_cont.comp (continuous_pi fun j ↦ ?_))
      exact continuous_iff_continuousAt.mpr fun x ↦
        (Real.continuousAt_log
          (mem_posOrthant_iff.mp (mem_positiveZeroLocus_iff.mp x.property).1 j).ne').comp
          (f := fun p : positiveZeroLocus A c₀ ↦ p.val j)
          (((continuous_apply j).comp continuous_subtypeVal).continuousAt)
    continuous_invFun := by
      refine Continuous.subtype_mk (continuous_pi fun i ↦ Real.continuous_exp.comp ?_) _
      refine (continuous_apply i).comp (hbwd_cont.comp (continuous_pi fun j ↦ ?_))
      exact continuous_iff_continuousAt.mpr fun y ↦
        (Real.continuousAt_log
          (mem_posOrthant_iff.mp (mem_positiveZeroLocus_iff.mp y.property).1 j).ne').comp
          (f := fun p : positiveZeroLocus A c₁ ↦ p.val j)
          (((continuous_apply j).comp continuous_subtypeVal).continuousAt)
  }⟩

/-! ### 5. Chamber isotopy theorem and wall-crossing corollaries -/

/-- **Bihan–Humbert–Tavenas chamber isotopy theorem** (F. Bihan, T. Humbert, and S. Tavenas,
*New bounds for the number of connected components of fewnomial hypersurfaces*, 2022,
Proposition 2.10): for every dimension `n`, finite exponent support `A : Finset (Fin n → ℝ)`,
and preconnected subset `U ⊆ positiveDiscriminantComplement A`, any two coefficient vectors
`c, c' ∈ U` define homeomorphic positive zero loci
`positiveZeroLocus A c ≃ₜ positiveZeroLocus A c'`. -/
theorem positiveZeroLocus_homeomorph_of_isPreconnected
    {n : ℕ} {A : Finset (Fin n → ℝ)} {U : Set (A → ℝ)}
    (hU : U ⊆ positiveDiscriminantComplement A) (hconn : IsPreconnected U)
    {c c' : A → ℝ} (hc : c ∈ U) (hc' : c' ∈ U) :
    Nonempty (positiveZeroLocus A c ≃ₜ positiveZeroLocus A c') := by
  by_cases hA : A.Nonempty
  · let W : Set (A → ℝ) := positiveDiscriminantComplement A
    let S : Set (A → ℝ) := {d ∈ W | Nonempty (positiveZeroLocus A c ≃ₜ positiveZeroLocus A d)}
    let T : Set (A → ℝ) := {d ∈ W | ¬ Nonempty (positiveZeroLocus A c ≃ₜ positiveZeroLocus A d)}
    have hball_hom {d₀ : A → ℝ} (hd₀ : d₀ ∈ W) :
        ∃ r > 0, Metric.ball d₀ r ⊆ W ∧
          ∀ d₁ ∈ Metric.ball d₀ r, Nonempty (positiveZeroLocus A d₀ ≃ₜ positiveZeroLocus A d₁) := by
      obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp (isOpen_positiveDiscriminantComplement A) d₀ hd₀
      refine ⟨r, hr, hsub, fun d₁ hd₁ ↦ positiveZeroLocus_homeomorph_of_segment hA fun t ht ↦ ?_⟩
      exact hsub ((convex_ball d₀ r) (Metric.mem_ball_self hr) hd₁ (sub_nonneg.mpr ht.2) ht.1
        (by ring))
    have hS_open : IsOpen S := Metric.isOpen_iff.mpr fun d₀ hd₀ ↦ by
      obtain ⟨r, hr, hsub, hhom⟩ := hball_hom hd₀.1
      refine ⟨r, hr, fun d₁ hd₁ ↦ ⟨hsub hd₁, ?_⟩⟩
      obtain ⟨e₁⟩ := hd₀.2
      obtain ⟨e₂⟩ := hhom d₁ hd₁
      exact ⟨e₁.trans e₂⟩
    have hT_open : IsOpen T := Metric.isOpen_iff.mpr fun d₀ hd₀ ↦ by
      obtain ⟨r, hr, hsub, hhom⟩ := hball_hom hd₀.1
      refine ⟨r, hr, fun d₁ hd₁ ↦ ⟨hsub hd₁, fun ⟨e₁⟩ ↦ ?_⟩⟩
      obtain ⟨e₂⟩ := hhom d₁ hd₁
      exact hd₀.2 ⟨e₁.trans e₂.symm⟩
    have hsub_ST : U ⊆ S ∪ T := fun d hd ↦ by
      by_cases h : Nonempty (positiveZeroLocus A c ≃ₜ positiveZeroLocus A d)
      · exact Or.inl ⟨hU hd, h⟩
      · exact Or.inr ⟨hU hd, h⟩
    by_contra hnot
    obtain ⟨d, _, hdS, hdT⟩ :=
      hconn S T hS_open hT_open hsub_ST ⟨c, hc, hU hc, ⟨Homeomorph.refl _⟩⟩ ⟨c', hc', hU hc', hnot⟩
    exact hdT.2 hdS.2
  · rw [Finset.not_nonempty_iff_eq_empty] at hA
    subst hA
    have heq : positiveZeroLocus (∅ : Finset (Fin n → ℝ)) c = positiveZeroLocus ∅ c' := by
      ext x; simp [positiveZeroLocus_def]
    exact ⟨Homeomorph.setCongr heq⟩

/-- Connected-component formulation: if `c ∈ positiveDiscriminantComplement A` and `c'` lies in
the connected component `connectedComponentIn (positiveDiscriminantComplement A) c`, then
`positiveZeroLocus A c` and `positiveZeroLocus A c'` are homeomorphic. -/
theorem positiveZeroLocus_homeomorph_of_sameComponent
    {n : ℕ} {A : Finset (Fin n → ℝ)} {c c' : A → ℝ}
    (hc : c ∈ positiveDiscriminantComplement A)
    (hc' : c' ∈ connectedComponentIn (positiveDiscriminantComplement A) c) :
    Nonempty (positiveZeroLocus A c ≃ₜ positiveZeroLocus A c') :=
  positiveZeroLocus_homeomorph_of_isPreconnected
    (connectedComponentIn_subset (positiveDiscriminantComplement A) c)
    isPreconnected_connectedComponentIn (mem_connectedComponentIn hc) hc'

/-- Invariance of nonemptiness of `positiveZeroLocus` along any preconnected subset `U` of
`positiveDiscriminantComplement A`. -/
theorem positiveZeroLocus_nonempty_iff_of_isPreconnected
    {n : ℕ} {A : Finset (Fin n → ℝ)} {U : Set (A → ℝ)}
    (hU : U ⊆ positiveDiscriminantComplement A) (hconn : IsPreconnected U)
    {c c' : A → ℝ} (hc : c ∈ U) (hc' : c' ∈ U) :
    (positiveZeroLocus A c).Nonempty ↔ (positiveZeroLocus A c').Nonempty := by
  obtain ⟨e⟩ := positiveZeroLocus_homeomorph_of_isPreconnected hU hconn hc hc'
  exact ⟨fun ⟨x, hx⟩ ↦ ⟨(e ⟨x, hx⟩).val, (e ⟨x, hx⟩).property⟩,
    fun ⟨x', hx'⟩ ↦ ⟨(e.symm ⟨x', hx'⟩).val, (e.symm ⟨x', hx'⟩).property⟩⟩

/-- Invariance of emptiness of `positiveZeroLocus` along any preconnected subset `U` of
`positiveDiscriminantComplement A`. -/
theorem positiveZeroLocus_eq_empty_iff_of_isPreconnected
    {n : ℕ} {A : Finset (Fin n → ℝ)} {U : Set (A → ℝ)}
    (hU : U ⊆ positiveDiscriminantComplement A) (hconn : IsPreconnected U)
    {c c' : A → ℝ} (hc : c ∈ U) (hc' : c' ∈ U) :
    positiveZeroLocus A c = ∅ ↔ positiveZeroLocus A c' = ∅ := by
  simp only [← Set.not_nonempty_iff_eq_empty]
  exact not_congr (positiveZeroLocus_nonempty_iff_of_isPreconnected hU hconn hc hc')

/-- Continuous-path chamber-wall crossing on a preconnected parameter set `S ⊆ ℝ`: if `γ` is
continuous on `S`, maps `S` into `nonzeroCoeffSpace A`, and realizes both an empty positive zero
locus at `t₀ ∈ S` and a nonempty positive zero locus at `t₁ ∈ S`, then `γ` meets
`positiveADiscriminantUnion A` at some `t ∈ S`. -/
theorem exists_mem_positiveADiscriminantUnion_of_continuousOn_preconnected
    {n : ℕ} {A : Finset (Fin n → ℝ)} {S : Set ℝ} (hS : IsPreconnected S)
    {γ : ℝ → (A → ℝ)} (hγcont : ContinuousOn γ S)
    (hγnz : ∀ t ∈ S, γ t ∈ nonzeroCoeffSpace A)
    {t₀ t₁ : ℝ} (ht₀ : t₀ ∈ S) (ht₁ : t₁ ∈ S)
    (hempty : positiveZeroLocus A (γ t₀) = ∅)
    (hnonempty : (positiveZeroLocus A (γ t₁)).Nonempty) :
    ∃ t ∈ S, γ t ∈ positiveADiscriminantUnion A := by
  by_contra hnot
  push Not at hnot
  have hU : γ '' S ⊆ positiveDiscriminantComplement A := by
    rintro _ ⟨t, ht, rfl⟩
    exact mem_positiveDiscriminantComplement_iff.mpr ⟨hγnz t ht, hnot t ht⟩
  have heq := positiveZeroLocus_eq_empty_iff_of_isPreconnected hU (hS.image γ hγcont)
    ⟨t₀, ht₀, rfl⟩ ⟨t₁, ht₁, rfl⟩
  have hempty₁ : positiveZeroLocus A (γ t₁) = ∅ := heq.mp hempty
  rw [hempty₁] at hnonempty
  exact Set.not_nonempty_empty hnonempty

/-- Continuous-path chamber-wall crossing on a closed interval `Set.Icc t₀ t₁` (`t₀ ≤ t₁`): if `γ`
is continuous on `Icc t₀ t₁`, stays inside `nonzeroCoeffSpace A`, has
`positiveZeroLocus A (γ t₀) = ∅`, and `(positiveZeroLocus A (γ t₁)).Nonempty`, then there exists
`t ∈ Set.Icc t₀ t₁` such that `γ t ∈ positiveADiscriminantUnion A`. -/
theorem exists_mem_positiveADiscriminantUnion_of_continuousOn
    {n : ℕ} {A : Finset (Fin n → ℝ)} {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁)
    {γ : ℝ → (A → ℝ)} (hγcont : ContinuousOn γ (Set.Icc t₀ t₁))
    (hγnz : ∀ t ∈ Set.Icc t₀ t₁, γ t ∈ nonzeroCoeffSpace A)
    (hempty : positiveZeroLocus A (γ t₀) = ∅)
    (hnonempty : (positiveZeroLocus A (γ t₁)).Nonempty) :
    ∃ t ∈ Set.Icc t₀ t₁, γ t ∈ positiveADiscriminantUnion A :=
  exists_mem_positiveADiscriminantUnion_of_continuousOn_preconnected
    (convex_Icc t₀ t₁).isPreconnected hγcont hγnz
    ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ hempty hnonempty

end Signomial
