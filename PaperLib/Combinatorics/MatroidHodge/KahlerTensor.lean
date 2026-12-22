module

public import PaperLib.Combinatorics.MatroidHodge.KahlerPackage
public import Mathlib.LinearAlgebra.QuadraticForm.Prod
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.Topology.MetricSpace.ProperSpace.Real

import Mathlib.Analysis.Normed.Field.ProperSpace
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.LocallyConstant.Basic
import TauCeti.LinearAlgebra.QuadraticForm.Radical
import TauCeti.LinearAlgebra.QuadraticForm.Signature

/-!
# Kähler Package Operations: Signature Continuity, Homotopy, and Orthogonal Direct Sums

Pure-algebraic and topological toolkit for the abstract Kähler package on internally `ℕ`-graded
finite-piece real algebras:

1. **Lower semicontinuity and homotopy invariance of inertia indices** (`sigPos`, `sigNeg`) for
   symmetric bilinear forms on finite-dimensional real vector spaces, yielding closedness of
   `sigPos ≤ r` and homotopy propagation of the Hodge–Riemann relations.
2. **Primitive splitting inertia** (`satisfiesHodgeRiemann_iff_sig`) and **homotopy propagation**
   of Hodge–Riemann along paths and line segments of Hard Lefschetz classes.
3. **Orthogonal shifted direct-sum preservation** (`satisfiesKahlerPackage_of_orthoDirectSum`),
   which powers both the tensor-product Kähler package and the semi-small decomposition of matroid
   Chow rings.
-/

@[expose] public section

open Set Finset Filter Topology
open scoped DirectSum

/-! ### 1. Lower Semicontinuity and Homotopy Invariance of Bilinear Signature -/

namespace LinearMap.BilinForm

section SignatureContinuity
variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]

omit [FiniteDimensional ℝ V] in
private lemma posDef_of_close_on_basis {n : ℕ} {B₀ : LinearMap.BilinForm ℝ V}
    (u : Fin n → V)
    (hpos : ∀ c : Fin n → ℝ, c ≠ 0 → 0 < B₀ (∑ i, c i • u i) (∑ i, c i • u i)) :
    ∃ δ > 0, ∀ B' : LinearMap.BilinForm ℝ V,
      (∀ i j, |B' (u i) (u j) - B₀ (u i) (u j)| < δ) →
      ∀ c : Fin n → ℝ, c ≠ 0 → 0 < B' (∑ i, c i • u i) (∑ i, c i • u i) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨1, zero_lt_one, fun _ _ c hc ↦ False.elim (hc (Subsingleton.elim c 0))⟩
  let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let q₀ : (Fin n → ℝ) → ℝ := fun c ↦ ∑ i, ∑ j, c i * c j * B₀ (u i) (u j)
  have hq₀_eq : ∀ (B' : LinearMap.BilinForm ℝ V) (c : Fin n → ℝ),
      B' (∑ i, c i • u i) (∑ i, c i • u i) = ∑ i, ∑ j, c i * c j * B' (u i) (u j) := by
    intro B' c
    rw [LinearMap.map_sum₂]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [LinearMap.map_smul₂, map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul, smul_eq_mul, smul_eq_mul]
    ring
  have hq₀_cont : Continuous q₀ := by
    refine continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun j _ ↦ ?_
    exact (((continuous_apply i).mul (continuous_apply j)).mul continuous_const)
  have hs_comp : IsCompact (Metric.sphere (0 : Fin n → ℝ) 1) := isCompact_sphere 0 1
  have hs_ne : (Metric.sphere (0 : Fin n → ℝ) 1).Nonempty := by
    refine ⟨fun _ ↦ (1 : ℝ), ?_⟩
    rw [Metric.mem_sphere, dist_zero_right, Pi.norm_def]
    simp [Finset.sup_const (Finset.univ_nonempty (α := Fin n))]
  obtain ⟨c₀, hc₀_mem, hc₀_min⟩ := hs_comp.exists_isMinOn hs_ne hq₀_cont.continuousOn
  have hc₀_ne : c₀ ≠ 0 := by
    intro h0; rw [Metric.mem_sphere, h0, dist_self] at hc₀_mem; linarith
  have hm_pos : 0 < q₀ c₀ := by dsimp only [q₀]; rw [← hq₀_eq B₀ c₀]; exact hpos c₀ hc₀_ne
  let m : ℝ := q₀ c₀
  have hN_pos : (0 : ℝ) < (n : ℝ) * (n : ℝ) := by positivity
  refine ⟨m / ((n : ℝ) * (n : ℝ)), div_pos hm_pos hN_pos, fun B' hclose c hc ↦ ?_⟩
  have hnorm_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc
  let c' : Fin n → ℝ := ‖c‖⁻¹ • c
  have hc'_mem : c' ∈ Metric.sphere (0 : Fin n → ℝ) 1 := by
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ hnorm_pos.ne']
  have hc'_le : ∀ i, |c' i| ≤ 1 := fun i ↦ by
    have h1 : ‖c' i‖ ≤ ‖c'‖ := norm_le_pi_norm c' i
    rw [Metric.mem_sphere, dist_zero_right] at hc'_mem
    simpa [Real.norm_eq_abs, hc'_mem] using h1
  have hdiff : |∑ i, ∑ j, c' i * c' j * (B' (u i) (u j) - B₀ (u i) (u j))| < m := by
    have hle1 : |∑ i, ∑ j, c' i * c' j * (B' (u i) (u j) - B₀ (u i) (u j))| ≤
        ∑ i : Fin n, ∑ j : Fin n, |c' i * c' j * (B' (u i) (u j) - B₀ (u i) (u j))| :=
      (Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun _ _ ↦ Finset.abs_sum_le_sum_abs _ _)
    have hlt2 : ∑ i : Fin n, ∑ j : Fin n, |c' i * c' j * (B' (u i) (u j) - B₀ (u i) (u j))| <
        ∑ _i : Fin n, ∑ _j : Fin n, m / ((n : ℝ) * (n : ℝ)) := by
      refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ ↦ ?_
      refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun j _ ↦ ?_
      rw [abs_mul, abs_mul]
      have hprod : |c' i| * |c' j| ≤ 1 := by
        simpa using mul_le_mul (hc'_le i) (hc'_le j) (abs_nonneg _) zero_le_one
      calc |c' i| * |c' j| * |B' (u i) (u j) - B₀ (u i) (u j)|
          ≤ 1 * |B' (u i) (u j) - B₀ (u i) (u j)| :=
            mul_le_mul_of_nonneg_right hprod (abs_nonneg _)
        _ < m / ((n : ℝ) * (n : ℝ)) := by rw [one_mul]; exact hclose i j
    have hsum_eq : ∑ _i : Fin n, ∑ _j : Fin n, (m / ((n : ℝ) * (n : ℝ))) = m := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp
    linarith
  have hB'_c' : 0 < B' (∑ i, c' i • u i) (∑ i, c' i • u i) := by
    rw [hq₀_eq B' c']
    have hmin : m ≤ q₀ c' := hc₀_min hc'_mem
    have hsplit : (∑ i, ∑ j, c' i * c' j * B' (u i) (u j)) - q₀ c' =
        ∑ i, ∑ j, c' i * c' j * (B' (u i) (u j) - B₀ (u i) (u j)) := by
      dsimp only [q₀]; rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_; ring
    linarith [(abs_lt.mp hdiff).1]
  have hscale : ∑ i, c' i • u i = ‖c‖⁻¹ • ∑ i, c i • u i := by
    rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [c', Pi.smul_apply, smul_smul]
  rw [hscale, LinearMap.map_smul₂, map_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc] at hB'_c'
  exact pos_of_mul_pos_right hB'_c' (mul_self_nonneg _)

/-- **Lower semicontinuity of `sigPos`**: if `B n → B₀` entrywise along a filter `l`, then
eventually `sigPos B₀.toQuadraticMap ≤ sigPos (B n).toQuadraticMap`. -/
theorem eventually_sigPos_le_of_tendsto {ι : Type*} {l : Filter ι}
    {B : ι → LinearMap.BilinForm ℝ V} {B₀ : LinearMap.BilinForm ℝ V}
    (htend : ∀ x y : V, Tendsto (fun n ↦ B n x y) l (nhds (B₀ x y))) :
    ∀ᶠ n in l, sigPos B₀.toQuadraticMap ≤ sigPos (B n).toQuadraticMap := by
  classical
  obtain ⟨U, hUrank, hUpos⟩ := QuadraticForm.exists_submodule_finrank_eq_sigPos_and_posDef
    B₀.toQuadraticMap
  let p : ℕ := sigPos B₀.toQuadraticMap
  let bU : Module.Basis (Fin p) ℝ U :=
    (Module.finBasis ℝ U).reindex (finCongr hUrank)
  let u : Fin p → V := fun i ↦ (bU i : V)
  have hpos_u : ∀ c : Fin p → ℝ, c ≠ 0 → 0 < B₀ (∑ i, c i • u i) (∑ i, c i • u i) := by
    intro c hc
    let w : U := ∑ i, c i • bU i
    have hw_ne : w ≠ 0 := fun h0 ↦ hc (funext fun i ↦
      Fintype.linearIndependent_iff.mp bU.linearIndependent c h0 i)
    have hw_val : (w : V) = ∑ i, c i • u i := by simp [w, u]
    simpa [hw_val] using hUpos w hw_ne
  obtain ⟨δ, hδ, hclose⟩ := posDef_of_close_on_basis u hpos_u
  have hev : ∀ᶠ n in l, ∀ i j : Fin p, |B n (u i) (u j) - B₀ (u i) (u j)| < δ := by
    rw [Filter.eventually_all]
    intro i
    rw [Filter.eventually_all]
    intro j
    have ht := (Metric.tendsto_nhds.mp (htend (u i) (u j))) δ hδ
    exact ht.mono fun n hn ↦ by simpa [Real.dist_eq] using hn
  refine hev.mono fun n hn ↦ ?_
  have hpos_n := hclose (B n) hn
  have hUpos_n : ((B n).toQuadraticMap.restrict U).PosDef := by
    intro w hw
    let c : Fin p → ℝ := fun i ↦ bU.repr w i
    have hc_ne : c ≠ 0 := fun h0 ↦ hw (bU.repr.injective (Finsupp.ext fun i ↦ by
      simpa [c] using congrFun h0 i))
    have hw_eq : (w : V) = ∑ i, c i • u i := by
      have h := congrArg Subtype.val (bU.sum_repr w).symm
      simpa only [Submodule.coe_sum, SetLike.val_smul] using h
    rw [QuadraticMap.restrict_apply, LinearMap.BilinMap.toQuadraticMap_apply, hw_eq]
    exact hpos_n c hc_ne
  rw [← hUrank]
  exact le_sigPos_of_posDef (B n).toQuadraticMap hUpos_n

/-- **Lower semicontinuity of `sigNeg`**: if `B n → B₀` entrywise along a filter `l`, then
eventually `sigNeg B₀.toQuadraticMap ≤ sigNeg (B n).toQuadraticMap`. -/
theorem eventually_sigNeg_le_of_tendsto {ι : Type*} {l : Filter ι}
    {B : ι → LinearMap.BilinForm ℝ V} {B₀ : LinearMap.BilinForm ℝ V}
    (htend : ∀ x y : V, Tendsto (fun n ↦ B n x y) l (nhds (B₀ x y))) :
    ∀ᶠ n in l, sigNeg B₀.toQuadraticMap ≤ sigNeg (B n).toQuadraticMap := by
  have h := eventually_sigPos_le_of_tendsto (B := fun n ↦ -B n) (B₀ := -B₀)
    (fun x y ↦ (htend x y).neg)
  refine h.mono fun n hn ↦ ?_
  simpa only [LinearMap.BilinMap.toQuadraticMap_neg, sigPos_neg] using hn

/-- **Closedness of `sigPos ≤ r`**: if `B n → B₀` along a nontrivial filter `l` and eventually
`sigPos (B n) ≤ r`, then `sigPos B₀ ≤ r`. -/
theorem sigPos_le_of_tendsto {ι : Type*} {l : Filter ι} [l.NeBot]
    {B : ι → LinearMap.BilinForm ℝ V} {B₀ : LinearMap.BilinForm ℝ V} {r : ℕ}
    (htend : ∀ x y : V, Tendsto (fun n ↦ B n x y) l (nhds (B₀ x y)))
    (hle : ∀ᶠ n in l, sigPos (B n).toQuadraticMap ≤ r) :
    sigPos B₀.toQuadraticMap ≤ r := by
  obtain ⟨n, h1, h2⟩ := ((eventually_sigPos_le_of_tendsto htend).and hle).exists
  exact h1.trans h2

/-- **Signature stability at a nondegenerate limit**: if `B n → B₀` entrywise along `l` and `B₀`
is symmetric and nondegenerate, then eventually `sigPos (B n) = sigPos B₀`,
`sigNeg (B n) = sigNeg B₀`, and `(B n).toQuadraticMap.radical = ⊥`. -/
theorem eventually_sig_eq_of_tendsto_nondegenerate {ι : Type*} {l : Filter ι}
    {B : ι → LinearMap.BilinForm ℝ V} {B₀ : LinearMap.BilinForm ℝ V}
    (htend : ∀ x y : V, Tendsto (fun n ↦ B n x y) l (nhds (B₀ x y)))
    (hsym₀ : B₀.IsSymm) (hnd₀ : B₀.Nondegenerate) :
    ∀ᶠ n in l, sigPos (B n).toQuadraticMap = sigPos B₀.toQuadraticMap ∧
      sigNeg (B n).toQuadraticMap = sigNeg B₀.toQuadraticMap ∧
      (B n).toQuadraticMap.radical = ⊥ := by
  let _ : Invertible (2 : ℝ) := invertibleOfNonzero (by norm_num)
  have hQnd₀ : B₀.toQuadraticMap.Nondegenerate :=
    hnd₀.toQuadraticMap (LinearMap.ext fun x ↦ LinearMap.ext fun y ↦ hsym₀.eq y x)
  have hsum₀ := QuadraticForm.sigPos_add_sigNeg_of_nondegenerate B₀.toQuadraticMap hQnd₀
  refine ((eventually_sigPos_le_of_tendsto htend).and (eventually_sigNeg_le_of_tendsto htend)).mono
    fun n ⟨hp, hq⟩ ↦ ?_
  have hsum_n := QuadraticForm.sigPos_add_sigNeg_add_radical (Q := (B n).toQuadraticMap)
  have hrad0 : Module.finrank ℝ (B n).toQuadraticMap.radical = 0 := by omega
  exact ⟨by omega, by omega, Submodule.finrank_eq_zero.mp hrad0⟩

/-- **Homotopy invariance of bilinear signature on `[0, 1]`**: a continuous family of nondegenerate
symmetric bilinear forms on a finite-dimensional real vector space has constant `sigPos` and
`sigNeg` on `[0, 1]`. -/
theorem sigPos_and_sigNeg_eq_of_continuousOn_nondegenerate
    (B : ℝ → LinearMap.BilinForm ℝ V)
    (hcont : ∀ x y : V, ContinuousOn (fun t ↦ B t x y) (Set.Icc 0 1))
    (hsym : ∀ t ∈ Set.Icc (0 : ℝ) 1, (B t).IsSymm)
    (hnd : ∀ t ∈ Set.Icc (0 : ℝ) 1, (B t).Nondegenerate) :
    sigPos (B 1).toQuadraticMap = sigPos (B 0).toQuadraticMap ∧
    sigNeg (B 1).toQuadraticMap = sigNeg (B 0).toQuadraticMap := by
  let f : Set.Icc (0 : ℝ) 1 → ℕ × ℕ :=
    fun t ↦ (sigPos (B t.val).toQuadraticMap, sigNeg (B t.val).toQuadraticMap)
  have hf_loc : IsLocallyConstant f := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro t₀
    have htend : ∀ x y : V, Tendsto (fun t : Set.Icc (0 : ℝ) 1 ↦ B t.val x y) (nhds t₀)
        (nhds (B t₀.val x y)) := fun x y ↦
      ((continuousOn_iff_continuous_domRestrict.mp (hcont x y)).continuousAt (x := t₀)).tendsto
    have hev := eventually_sig_eq_of_tendsto_nondegenerate (B :=
        fun t : Set.Icc (0 : ℝ) 1 ↦ B t.val)
      (B₀ := B t₀.val) htend (hsym t₀.val t₀.property) (hnd t₀.val t₀.property)
    exact hev.mono fun t ⟨hp, hq, _⟩ ↦ Prod.ext hp hq
  let _ : PreconnectedSpace (Set.Icc (0 : ℝ) 1) :=
    Subtype.preconnectedSpace (isPreconnected_Icc (a := (0 : ℝ)) (b := 1))
  have hEq := hf_loc.apply_eq_of_isPreconnected isPreconnected_univ
    (x := ⟨1, right_mem_Icc.mpr zero_le_one⟩) (y := ⟨0, left_mem_Icc.mpr zero_le_one⟩)
    (mem_univ _) (mem_univ _)
  exact ⟨congrArg Prod.fst hEq, congrArg Prod.snd hEq⟩

end SignatureContinuity
end LinearMap.BilinForm

/-! ### 2. Primitive Splitting Inertia and Homotopy Propagation of Hodge–Riemann -/

namespace GradedAlgebra

section HomotopyHR

variable {A : Type*} [CommRing A] [Algebra ℝ A]
variable (𝒜 : ℕ → Submodule ℝ A) [SetLike.GradedMonoid 𝒜] (d : ℕ)

/-- Under Poincaré duality and Hard Lefschetz, `lefschetzBilin 𝒜 d deg hℓ k hk` is nondegenerate. -/
theorem lefschetzBilin_nondegenerate_of_poincare_hardLefschetz {deg : 𝒜 d →ₗ[ℝ] ℝ}
    (hPD : SatisfiesPoincareDuality 𝒜 d deg) {ℓ : A} {hℓ : ℓ ∈ 𝒜 1}
    (hHL : SatisfiesHardLefschetz 𝒜 d hℓ) (k : ℕ) (hk : 2 * k ≤ d) :
    (lefschetzBilin 𝒜 d deg hℓ k hk).Nondegenerate := by
  have hleft : (lefschetzBilin 𝒜 d deg hℓ k hk).SeparatingLeft := by
    intro x hx
    have hzero : poincarePairing 𝒜 d deg (d - k) (Nat.sub_le d k)
        (lefschetzMap 𝒜 d hℓ k hk x) = 0 := by
      ext y
      have hy_mem : y.val ∈ 𝒜 k := by
        convert y.property
        omega
      have hxy := hx ⟨y.val, hy_mem⟩
      rw [poincarePairing_apply, LinearMap.zero_apply]
      rw [lefschetzBilin_apply] at hxy
      convert hxy using 2
      ext
      change (ℓ ^ (d - 2 * k) * x.val) * y.val = ℓ ^ (d - 2 * k) * (x.val * y.val)
      exact mul_assoc _ _ _
    have hLx : lefschetzMap 𝒜 d hℓ k hk x = 0 :=
      (hPD (d - k) (Nat.sub_le d k)).1 (hzero.trans (map_zero _).symm)
    exact (hHL k hk).1 (hLx.trans (map_zero _).symm)
  exact ⟨hleft, fun y hy ↦ hleft y fun x ↦ by
    rw [(isSymm_lefschetzBilin 𝒜 d deg hℓ k hk).eq]; exact hy x⟩

/-- Under Hard Lefschetz, `lefschetzPredMap 𝒜 hℓ hk1` is injective whenever `1 ≤ k` and
`2 * k ≤ d`. -/
lemma injective_lefschetzPredMap {ℓ : A} {hℓ : ℓ ∈ 𝒜 1}
    (hHL : SatisfiesHardLefschetz 𝒜 d hℓ) {k : ℕ} (hk1 : 1 ≤ k) (hk2 : 2 * k ≤ d) :
    Function.Injective (lefschetzPredMap 𝒜 hℓ hk1) := by
  intro u₁ u₂ hEq
  exact injective_lefschetzStepMap 𝒜 d hHL (k := k - 1) (by omega)
    ((LinearEquiv.ofEq _ _ (congrArg 𝒜 (Nat.sub_add_cancel hk1))).injective hEq)

/-- Under Hard Lefschetz, `𝒜 k` splits as `𝒜 (k - 1) × kahlerPrimitive 𝒜 d ℓ k` via
`(u, v) ↦ ℓ * u + v`. -/
noncomputable def lefschetzPrimitiveProdEquiv {ℓ : A} {hℓ : ℓ ∈ 𝒜 1}
    (hHL : SatisfiesHardLefschetz 𝒜 d hℓ) {k : ℕ} (hk1 : 1 ≤ k) (hk2 : 2 * k ≤ d) :
    (𝒜 (k - 1) × kahlerPrimitive 𝒜 d ℓ k) ≃ₗ[ℝ] 𝒜 k :=
  ((LinearEquiv.ofInjective (lefschetzPredMap 𝒜 hℓ hk1)
    (injective_lefschetzPredMap 𝒜 d hHL hk1 hk2)).prodCongr
      (LinearEquiv.refl ℝ (kahlerPrimitive 𝒜 d ℓ k))).trans
    (Submodule.prodEquivOfIsCompl _ _ (isCompl_map_mul_kahlerPrimitive 𝒜 d hHL hk1 hk2))

@[simp]
lemma lefschetzPrimitiveProdEquiv_apply {ℓ : A} {hℓ : ℓ ∈ 𝒜 1}
    (hHL : SatisfiesHardLefschetz 𝒜 d hℓ) {k : ℕ} (hk1 : 1 ≤ k) (hk2 : 2 * k ≤ d)
    (u : 𝒜 (k - 1)) (v : kahlerPrimitive 𝒜 d ℓ k) :
    lefschetzPrimitiveProdEquiv 𝒜 d hHL hk1 hk2 (u, v) =
      lefschetzPredMap 𝒜 hℓ hk1 u + v.val := rfl

/-- Orthogonal quadratic-form equivalence `Q_{ℓ, k} ≃ Q_{ℓ, k - 1} ⊕ Q_{ℓ, k}|_{P_ℓ^k}` for
`1 ≤ k` and `2 * k ≤ d` under Hard Lefschetz. -/
theorem lefschetzBilin_equivalent_prod_primitive (deg : 𝒜 d →ₗ[ℝ] ℝ) {ℓ : A} {hℓ : ℓ ∈ 𝒜 1}
    (hHL : SatisfiesHardLefschetz 𝒜 d hℓ) {k : ℕ} (hk1 : 1 ≤ k) (hk2 : 2 * k ≤ d) :
    ((lefschetzBilin 𝒜 d deg hℓ (k - 1) (by omega)).toQuadraticMap.prod
      ((lefschetzBilin 𝒜 d deg hℓ k hk2).toQuadraticMap.restrict
        (kahlerPrimitive 𝒜 d ℓ k))).Equivalent
      (lefschetzBilin 𝒜 d deg hℓ k hk2).toQuadraticMap := by
  refine ⟨{
    toLinearEquiv := lefschetzPrimitiveProdEquiv 𝒜 d hHL hk1 hk2
    map_app' := fun ⟨u, v⟩ ↦ ?_ }⟩
  change lefschetzBilin 𝒜 d deg hℓ k hk2 (lefschetzPredMap 𝒜 hℓ hk1 u + v.val)
      (lefschetzPredMap 𝒜 hℓ hk1 u + v.val) =
    lefschetzBilin 𝒜 d deg hℓ (k - 1) (by omega) u u +
      lefschetzBilin 𝒜 d deg hℓ k hk2 v.val v.val
  have hortho1 := lefschetzBilin_mul_eq_zero_of_mem_kahlerPrimitive 𝒜 d deg hℓ hk1 hk2 u v.property
  have hortho2 : lefschetzBilin 𝒜 d deg hℓ k hk2 v.val (lefschetzPredMap 𝒜 hℓ hk1 u) = 0 :=
    ((isSymm_lefschetzBilin 𝒜 d deg hℓ k hk2).eq _ _).trans hortho1
  have hstep : lefschetzBilin 𝒜 d deg hℓ k hk2
      (lefschetzPredMap 𝒜 hℓ hk1 u) (lefschetzPredMap 𝒜 hℓ hk1 u) =
      lefschetzBilin 𝒜 d deg hℓ (k - 1) (by omega) u u := by
    rw [lefschetzBilin_apply, lefschetzBilin_apply]
    congr 1; apply Subtype.ext
    change ℓ ^ (d - 2 * k) * ((ℓ * u.val) * (ℓ * u.val)) = ℓ ^ (d - 2 * (k - 1)) * (u.val * u.val)
    rw [show d - 2 * (k - 1) = (d - 2 * k) + 2 by omega, pow_add, sq]; ring
  simp only [map_add, LinearMap.add_apply, hortho1, hortho2, hstep, add_zero, zero_add]

/-- Additive `sigPos` recurrence across the primitive splitting under Hard Lefschetz. -/
theorem sigPos_lefschetzBilin_eq_add_primitive [∀ k, FiniteDimensional ℝ (𝒜 k)]
    (deg : 𝒜 d →ₗ[ℝ] ℝ) {ℓ : A} {hℓ : ℓ ∈ 𝒜 1} (hHL : SatisfiesHardLefschetz 𝒜 d hℓ)
    {k : ℕ} (hk1 : 1 ≤ k) (hk2 : 2 * k ≤ d) :
    sigPos (lefschetzBilin 𝒜 d deg hℓ k hk2).toQuadraticMap =
      sigPos (lefschetzBilin 𝒜 d deg hℓ (k - 1) (by omega)).toQuadraticMap +
        sigPos ((lefschetzBilin 𝒜 d deg hℓ k hk2).toQuadraticMap.restrict
          (kahlerPrimitive 𝒜 d ℓ k)) := by
  rw [← (lefschetzBilin_equivalent_prod_primitive 𝒜 d deg hHL hk1 hk2).sigPos_eq,
    QuadraticForm.sigPos_prod]

/-- Additive `sigNeg` recurrence across the primitive splitting under Hard Lefschetz. -/
theorem sigNeg_lefschetzBilin_eq_add_primitive [∀ k, FiniteDimensional ℝ (𝒜 k)]
    (deg : 𝒜 d →ₗ[ℝ] ℝ) {ℓ : A} {hℓ : ℓ ∈ 𝒜 1} (hHL : SatisfiesHardLefschetz 𝒜 d hℓ)
    {k : ℕ} (hk1 : 1 ≤ k) (hk2 : 2 * k ≤ d) :
    sigNeg (lefschetzBilin 𝒜 d deg hℓ k hk2).toQuadraticMap =
      sigNeg (lefschetzBilin 𝒜 d deg hℓ (k - 1) (by omega)).toQuadraticMap +
        sigNeg ((lefschetzBilin 𝒜 d deg hℓ k hk2).toQuadraticMap.restrict
          (kahlerPrimitive 𝒜 d ℓ k)) := by
  rw [← (lefschetzBilin_equivalent_prod_primitive 𝒜 d deg hHL hk1 hk2).sigNeg_eq,
    QuadraticForm.sigNeg_prod]

/-- Under Poincaré duality and Hard Lefschetz, the restriction of `Q_{ℓ, k}` to `P_ℓ^k` has
trivial radical. -/
lemma radical_restrict_kahlerPrimitive_eq_bot {deg : 𝒜 d →ₗ[ℝ] ℝ}
    (hPD : SatisfiesPoincareDuality 𝒜 d deg) {ℓ : A} {hℓ : ℓ ∈ 𝒜 1}
    (hHL : SatisfiesHardLefschetz 𝒜 d hℓ) {k : ℕ} (hk1 : 1 ≤ k) (hk2 : 2 * k ≤ d) :
    ((lefschetzBilin 𝒜 d deg hℓ k hk2).toQuadraticMap.restrict
      (kahlerPrimitive 𝒜 d ℓ k)).radical = ⊥ := by
  let _ : Invertible (2 : ℝ) := invertibleOfNonzero (by norm_num)
  have hnd : (lefschetzBilin 𝒜 d deg hℓ k hk2).Nondegenerate :=
    lefschetzBilin_nondegenerate_of_poincare_hardLefschetz 𝒜 d hPD hHL k hk2
  rw [eq_bot_iff]
  intro v hv
  rw [Submodule.mem_bot]
  apply Subtype.ext
  change v.val = 0
  refine hnd.1 v.val fun w ↦ ?_
  obtain ⟨⟨u, w'⟩, rfl⟩ := (lefschetzPrimitiveProdEquiv 𝒜 d hHL hk1 hk2).surjective w
  rw [lefschetzPrimitiveProdEquiv_apply, map_add]
  have h1 : lefschetzBilin 𝒜 d deg hℓ k hk2 v.val (lefschetzPredMap 𝒜 hℓ hk1 u) = 0 :=
    ((isSymm_lefschetzBilin 𝒜 d deg hℓ k hk2).eq _ _).trans
      (lefschetzBilin_mul_eq_zero_of_mem_kahlerPrimitive 𝒜 d deg hℓ hk1 hk2 u v.property)
  have h2 : lefschetzBilin 𝒜 d deg hℓ k hk2 v.val w'.val = 0 := by
    have ⟨hv0, hvadd⟩ := QuadraticMap.mem_radical_iff'.mp hv
    have hadd := hvadd w'
    simp only [QuadraticMap.restrict_apply, LinearMap.BilinMap.toQuadraticMap_apply,
      Submodule.coe_add, map_add, LinearMap.add_apply] at hv0 hadd
    have hsym := (isSymm_lefschetzBilin 𝒜 d deg hℓ k hk2).eq w'.val v.val
    linarith
  rw [h1, h2, add_zero]

/-- **Inertia Characterization of Hodge–Riemann**: under Poincaré duality, Hard Lefschetz,
`𝒜 (d + 1) = ⊥`, and finite-dimensional pieces, `SatisfiesHodgeRiemann` holds if and only if
`sigNeg Q_{ℓ, 0} = 0` and for `1 ≤ k`, `2 * k ≤ d`, `sigNeg Q_{ℓ, k} = sigNeg Q_{ℓ, k - 1}` when
`k` is even and `sigPos Q_{ℓ, k} = sigPos Q_{ℓ, k - 1}` when `k` is odd. -/
theorem satisfiesHodgeRiemann_iff_sig [∀ k, FiniteDimensional ℝ (𝒜 k)] (hvan : 𝒜 (d + 1) = ⊥)
    {deg : 𝒜 d →ₗ[ℝ] ℝ} (hPD : SatisfiesPoincareDuality 𝒜 d deg) {ℓ : A} {hℓ : ℓ ∈ 𝒜 1}
    (hHL : SatisfiesHardLefschetz 𝒜 d hℓ) :
    SatisfiesHodgeRiemann 𝒜 d deg hℓ ↔
      sigNeg (lefschetzBilin 𝒜 d deg hℓ 0 (Nat.zero_le d)).toQuadraticMap = 0 ∧
      ∀ (k : ℕ) (hk1 : 1 ≤ k) (hk2 : 2 * k ≤ d),
        (Even k → sigNeg (lefschetzBilin 𝒜 d deg hℓ k hk2).toQuadraticMap =
          sigNeg (lefschetzBilin 𝒜 d deg hℓ (k - 1) (by omega)).toQuadraticMap) ∧
        (Odd k → sigPos (lefschetzBilin 𝒜 d deg hℓ k hk2).toQuadraticMap =
          sigPos (lefschetzBilin 𝒜 d deg hℓ (k - 1) (by omega)).toQuadraticMap) := by
  let _ : Invertible (2 : ℝ) := invertibleOfNonzero (by norm_num)
  constructor
  · intro hHR
    refine ⟨?_, fun k hk1 hk2 ↦ ⟨fun hev ↦ ?_, fun hodd ↦ ?_⟩⟩
    · have hpos0 : (lefschetzBilin 𝒜 d deg hℓ 0 (Nat.zero_le d)).toQuadraticMap.PosDef := by
        intro x hx0
        have h := hHR 0 (Nat.zero_le d) x (by rw [kahlerPrimitive_zero_eq_top 𝒜 d hvan hℓ]; trivial)
          hx0
        simpa using h
      exact (QuadraticForm.posDef_iff_sigNeg_eq_zero_and_radical_eq_bot _).mp hpos0 |>.1
    · have hposP : ((lefschetzBilin 𝒜 d deg hℓ k hk2).toQuadraticMap.restrict
          (kahlerPrimitive 𝒜 d ℓ k)).PosDef := by
        intro v hv0
        have h := hHR k hk2 v.val v.property (fun h0 ↦ hv0 (Subtype.ext h0))
        rw [hev.neg_one_pow, one_mul] at h
        exact h
      have hneg0 := (QuadraticForm.posDef_iff_sigNeg_eq_zero_and_radical_eq_bot _).mp hposP |>.1
      rw [sigNeg_lefschetzBilin_eq_add_primitive 𝒜 d deg hHL hk1 hk2, hneg0, add_zero]
    · have hnegP : (-((lefschetzBilin 𝒜 d deg hℓ k hk2).toQuadraticMap.restrict
          (kahlerPrimitive 𝒜 d ℓ k))).PosDef := by
        intro v hv0
        have h := hHR k hk2 v.val v.property (fun h0 ↦ hv0 (Subtype.ext h0))
        rw [hodd.neg_one_pow, neg_one_mul] at h
        exact h
      have hpos0 := (QuadraticForm.posDef_iff_sigNeg_eq_zero_and_radical_eq_bot _).mp hnegP |>.1
      rw [sigNeg_neg] at hpos0
      rw [sigPos_lefschetzBilin_eq_add_primitive 𝒜 d deg hHL hk1 hk2, hpos0, add_zero]
  · rintro ⟨h0, hrec⟩ k hk x hxP hx0
    rcases Nat.eq_zero_or_pos k with rfl | hk1
    · have hnd0 : (lefschetzBilin 𝒜 d deg hℓ 0 (Nat.zero_le d)).Nondegenerate :=
        lefschetzBilin_nondegenerate_of_poincare_hardLefschetz 𝒜 d hPD hHL 0 (Nat.zero_le d)
      have hrad0 : (lefschetzBilin 𝒜 d deg hℓ 0 (Nat.zero_le d)).toQuadraticMap.radical = ⊥ :=
        (hnd0.toQuadraticMap (LinearMap.ext fun a ↦ LinearMap.ext fun b ↦
          (isSymm_lefschetzBilin 𝒜 d deg hℓ 0 (Nat.zero_le d)).eq b a)).radical_eq_bot
      have hpos0 := (QuadraticForm.posDef_iff_sigNeg_eq_zero_and_radical_eq_bot _).mpr ⟨h0, hrad0⟩
      simpa using hpos0 x hx0
    · have hradP := radical_restrict_kahlerPrimitive_eq_bot 𝒜 d hPD hHL hk1 hk
      rcases Nat.even_or_odd k with hev | hodd
      · have hnegP : sigNeg ((lefschetzBilin 𝒜 d deg hℓ k hk).toQuadraticMap.restrict
            (kahlerPrimitive 𝒜 d ℓ k)) = 0 := by
          have hadd := sigNeg_lefschetzBilin_eq_add_primitive 𝒜 d deg hHL hk1 hk
          have heq := (hrec k hk1 hk).1 hev
          omega
        have hposP := (QuadraticForm.posDef_iff_sigNeg_eq_zero_and_radical_eq_bot _).mpr
          ⟨hnegP, hradP⟩
        rw [hev.neg_one_pow, one_mul]
        exact hposP ⟨x, hxP⟩ (fun h ↦ hx0 (congrArg Subtype.val h))
      · have hposP : sigPos ((lefschetzBilin 𝒜 d deg hℓ k hk).toQuadraticMap.restrict
            (kahlerPrimitive 𝒜 d ℓ k)) = 0 := by
          have hadd := sigPos_lefschetzBilin_eq_add_primitive 𝒜 d deg hHL hk1 hk
          have heq := (hrec k hk1 hk).2 hodd
          omega
        have hnegP := (QuadraticForm.posDef_iff_sigNeg_eq_zero_and_radical_eq_bot
          (-((lefschetzBilin 𝒜 d deg hℓ k hk).toQuadraticMap.restrict
            (kahlerPrimitive 𝒜 d ℓ k)))).mpr
          ⟨by rw [sigNeg_neg]; exact hposP, by rw [QuadraticMap.radical_neg]; exact hradP⟩
        rw [hodd.neg_one_pow, neg_one_mul]
        exact hnegP ⟨x, hxP⟩ (fun h ↦ hx0 (congrArg Subtype.val h))

/-- **Homotopy Propagation of Hodge–Riemann**: if `ℓ : ℝ → A` is a path in `𝒜 1` such that
`t ↦ Q_{ℓ t, k}(x, y)` is continuous on `[0, 1]`, Hard Lefschetz holds along `[0, 1]`, and
Hodge–Riemann holds at `t = 0`, then Hodge–Riemann holds at `t = 1`. -/
theorem satisfiesHodgeRiemann_of_homotopy [∀ k, FiniteDimensional ℝ (𝒜 k)] (hvan : 𝒜 (d + 1) = ⊥)
    {deg : 𝒜 d →ₗ[ℝ] ℝ} (hPD : SatisfiesPoincareDuality 𝒜 d deg)
    (ℓ : ℝ → A) (hℓ : ∀ t : ℝ, ℓ t ∈ 𝒜 1)
    (hcont : ∀ (k : ℕ) (hk : 2 * k ≤ d) (x y : 𝒜 k),
      ContinuousOn (fun t ↦ lefschetzBilin 𝒜 d deg (hℓ t) k hk x y) (Set.Icc 0 1))
    (hHL : ∀ t ∈ Set.Icc (0 : ℝ) 1, SatisfiesHardLefschetz 𝒜 d (hℓ t))
    (hHR0 : SatisfiesHodgeRiemann 𝒜 d deg (hℓ 0)) :
    SatisfiesHodgeRiemann 𝒜 d deg (hℓ 1) := by
  have hsig : ∀ (k : ℕ) (hk : 2 * k ≤ d),
      sigPos (lefschetzBilin 𝒜 d deg (hℓ 1) k hk).toQuadraticMap =
        sigPos (lefschetzBilin 𝒜 d deg (hℓ 0) k hk).toQuadraticMap ∧
      sigNeg (lefschetzBilin 𝒜 d deg (hℓ 1) k hk).toQuadraticMap =
        sigNeg (lefschetzBilin 𝒜 d deg (hℓ 0) k hk).toQuadraticMap := fun k hk ↦
    LinearMap.BilinForm.sigPos_and_sigNeg_eq_of_continuousOn_nondegenerate
      (fun t ↦ lefschetzBilin 𝒜 d deg (hℓ t) k hk) (hcont k hk)
      (fun t _ ↦ isSymm_lefschetzBilin 𝒜 d deg (hℓ t) k hk)
      (fun t ht ↦ lefschetzBilin_nondegenerate_of_poincare_hardLefschetz 𝒜 d hPD (hHL t ht) k hk)
  have h0 := (satisfiesHodgeRiemann_iff_sig 𝒜 d hvan hPD
    (hHL 0 (left_mem_Icc.mpr zero_le_one))).mp hHR0
  rw [satisfiesHodgeRiemann_iff_sig 𝒜 d hvan hPD (hHL 1 (right_mem_Icc.mpr zero_le_one))]
  refine ⟨(hsig 0 (Nat.zero_le d)).2.trans h0.1, fun k hk1 hk2 ↦ ⟨fun hev ↦ ?_, fun hodd ↦ ?_⟩⟩
  · rw [(hsig k hk2).2, (hsig (k - 1) (by omega)).2]
    exact (h0.2 k hk1 hk2).1 hev
  · rw [(hsig k hk2).1, (hsig (k - 1) (by omega)).1]
    exact (h0.2 k hk1 hk2).2 hodd

/-- **Straight-Line Homotopy Propagation of Hodge–Riemann**: along `ℓ_t = (1 - t) • ℓ₀ + t • ℓ₁`,
if Hard Lefschetz holds for all `t ∈ [0, 1]` and Hodge–Riemann holds at `ℓ₀`, then Hodge–Riemann
holds at `ℓ₁`. -/
theorem satisfiesHodgeRiemann_of_line_homotopy [∀ k, FiniteDimensional ℝ (𝒜 k)]
    (hvan : 𝒜 (d + 1) = ⊥) {deg : 𝒜 d →ₗ[ℝ] ℝ} (hPD : SatisfiesPoincareDuality 𝒜 d deg)
    {ℓ₀ ℓ₁ : A} (hℓ₀ : ℓ₀ ∈ 𝒜 1) (hℓ₁ : ℓ₁ ∈ 𝒜 1)
    (hHL : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      SatisfiesHardLefschetz 𝒜 d
        (Submodule.add_mem _ (Submodule.smul_mem _ (1 - t) hℓ₀) (Submodule.smul_mem _ t hℓ₁)))
    (hHR0 : SatisfiesHodgeRiemann 𝒜 d deg hℓ₀) :
    SatisfiesHodgeRiemann 𝒜 d deg hℓ₁ := by
  let ℓ : ℝ → A := fun t ↦ (1 - t) • ℓ₀ + t • ℓ₁
  have hℓ : ∀ t : ℝ, ℓ t ∈ 𝒜 1 := fun t ↦
    Submodule.add_mem _ (Submodule.smul_mem _ (1 - t) hℓ₀) (Submodule.smul_mem _ t hℓ₁)
  have hcont : ∀ (k : ℕ) (hk : 2 * k ≤ d) (x y : 𝒜 k),
      ContinuousOn (fun t ↦ lefschetzBilin 𝒜 d deg (hℓ t) k hk x y) (Set.Icc 0 1) := by
    intro k hk x y
    let m : ℕ := d - 2 * k
    let mon : Fin (m + 1) → 𝒜 d := fun j ↦
      ⟨ℓ₀ ^ j.val * ℓ₁ ^ (m - j.val) * (x.val * y.val), by
        have hm1 := SetLike.GradedMul.mul_mem
          (pow_mem_of_mem_one 𝒜 hℓ₀ j.val) (pow_mem_of_mem_one 𝒜 hℓ₁ (m - j.val))
        have hm2 := SetLike.GradedMul.mul_mem hm1 (SetLike.GradedMul.mul_mem x.property y.property)
        have hj : j.val ≤ m := Nat.le_of_lt_succ j.isLt
        rwa [show j.val + (m - j.val) + (k + k) = d by omega] at hm2⟩
    have hexpand : ∀ t : ℝ, lefschetzBilin 𝒜 d deg (hℓ t) k hk x y =
        ∑ j : Fin (m + 1),
          ((m.choose j.val : ℝ) * (1 - t) ^ j.val * t ^ (m - j.val)) * deg (mon j) := by
      intro t
      rw [lefschetzBilin_apply]
      have hvec : (⟨ℓ t ^ m * (x.val * y.val),
          pow_sub_two_mul_mul_mem_top 𝒜 d (hℓ t) hk x.property y.property⟩ : 𝒜 d) =
          ∑ j : Fin (m + 1),
            ((m.choose j.val : ℝ) * (1 - t) ^ j.val * t ^ (m - j.val)) • mon j := by
        apply Subtype.ext
        change ((1 - t) • ℓ₀ + t • ℓ₁) ^ m * (x.val * y.val) = _
        rw [Submodule.coe_sum, add_pow, Finset.sum_mul]
        simp only [SetLike.val_smul]
        rw [Fin.sum_univ_eq_sum_range (fun j ↦ ((m.choose j : ℝ) * (1 - t) ^ j * t ^ (m - j)) •
          (ℓ₀ ^ j * ℓ₁ ^ (m - j) * (x.val * y.val)))]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [Algebra.smul_def, map_mul, map_pow, map_natCast]
        ring
      rw [hvec, map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_smul, smul_eq_mul]
    have hc : Continuous (fun t : ℝ ↦ lefschetzBilin 𝒜 d deg (hℓ t) k hk x y) := by
      simp_rw [hexpand]
      refine continuous_finsetSum _ fun j _ ↦ ?_
      exact (((continuous_const.mul ((continuous_const.sub continuous_id).pow j.val)).mul
        (continuous_id.pow (m - j.val))).mul continuous_const)
    exact hc.continuousOn
  have hHR0' : SatisfiesHodgeRiemann 𝒜 d deg (hℓ 0) := by
    convert hHR0 using 1
    simp [ℓ]
  have hHR1' := satisfiesHodgeRiemann_of_homotopy 𝒜 d hvan hPD ℓ hℓ hcont hHL hHR0'
  convert hHR1' using 1
  simp [ℓ]

end HomotopyHR

/-! ### 3. Orthogonal Shifted Direct-Sum Preservation of the Kähler Package -/

section OrthoDirectSum

variable {A : Type*} [CommRing A] [Algebra ℝ A]
variable (𝒜 : ℕ → Submodule ℝ A) [SetLike.GradedMonoid 𝒜] (d : ℕ)

/-- **Orthogonal Shifted Direct-Sum Kähler Package**: if `(A, 𝒜, d, deg, ℓ)` is covered in degrees
`≤ d` by a finite family of shifted graded `ℝ`-algebras `(B_i, ℬ_i, d_i, deg_i, ℓ_i)[-s_i]`
(`d_i + 2 s_i = d`) via `ℝ`-linear maps `f_i : B_i →ₗ[ℝ] A` that shift degrees by `s_i`,
intertwine `ℓ` with `ℓ_i`, and are Poincaré-orthogonal with sign `(-1)^{s_i}` on each summand,
and every summand satisfies the Kähler package and vanishes above `d_i`, then `(A, 𝒜, d, deg, ℓ)`
satisfies the Kähler package. -/
theorem satisfiesKahlerPackage_of_orthoDirectSum
    {ι : Type*} [Fintype ι]
    {B : ι → Type*} [∀ i, CommRing (B i)] [∀ i, Algebra ℝ (B i)]
    (ℬ : ∀ i, ℕ → Submodule ℝ (B i)) [∀ i, SetLike.GradedMonoid (ℬ i)]
    (dB s : ι → ℕ) (hdB : ∀ i, dB i + 2 * s i = d)
    (hvanB : ∀ i k, dB i < k → ℬ i k = ⊥)
    (deg : 𝒜 d →ₗ[ℝ] ℝ) {ℓ : A} (hℓ : ℓ ∈ 𝒜 1)
    (degB : ∀ i, ℬ i (dB i) →ₗ[ℝ] ℝ) (ℓB : ∀ i, B i) (hℓB : ∀ i, ℓB i ∈ ℬ i 1)
    (f : ∀ i, B i →ₗ[ℝ] A)
    (hdeg_f : ∀ i k (x : B i), x ∈ ℬ i k → f i x ∈ 𝒜 (k + s i))
    (hinter : ∀ i (x : B i), ℓ * f i x = f i (ℓB i * x))
    (hortho : ∀ i j, i ≠ j → ∀ (k₁ k₂ : ℕ) (hk : (k₁ + s i) + (k₂ + s j) = d)
      (x : B i) (y : B j) (hx : x ∈ ℬ i k₁) (hy : y ∈ ℬ j k₂),
      deg ⟨f i x * f j y, by
        have h := SetLike.GradedMul.mul_mem (hdeg_f i k₁ x hx) (hdeg_f j k₂ y hy)
        rwa [hk] at h⟩ = 0)
    (hdiag : ∀ i (k₁ k₂ : ℕ) (hk : k₁ + k₂ = dB i)
      (x y : B i) (hx : x ∈ ℬ i k₁) (hy : y ∈ ℬ i k₂),
      deg ⟨f i x * f i y, by
        have h := SetLike.GradedMul.mul_mem (hdeg_f i k₁ x hx) (hdeg_f i k₂ y hy)
        rwa [show k₁ + s i + (k₂ + s i) = d by have := hdB i; omega] at h⟩ =
        (-1 : ℝ) ^ s i * degB i ⟨x * y, by
          have h := SetLike.GradedMul.mul_mem hx hy
          rwa [hk] at h⟩)
    (hsurj : ∀ (k : ℕ), k ≤ d → ∀ z : 𝒜 k, ∃ x : ∀ i, B i,
      (∀ i, (s i ≤ k → x i ∈ ℬ i (k - s i)) ∧ (k < s i → x i = 0)) ∧
      z.val = ∑ i, f i (x i))
    (hKP : ∀ i, SatisfiesKahlerPackage (ℬ i) (dB i) (degB i) (hℓB i)) :
    SatisfiesKahlerPackage 𝒜 d deg hℓ := by
  classical
  have hinter_pow : ∀ i (n : ℕ) (x : B i), ℓ ^ n * f i x = f i (ℓB i ^ n * x) := by
    intro i n x
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', pow_succ', mul_assoc, mul_assoc, ih, hinter]
  have hf_mem : ∀ i (k : ℕ) (x : B i),
      ((s i ≤ k → x ∈ ℬ i (k - s i)) ∧ (k < s i → x = 0)) → f i x ∈ 𝒜 k := by
    intro i k x hx
    by_cases hsk : s i ≤ k
    · have h := hdeg_f i (k - s i) x (hx.1 hsk)
      rwa [Nat.sub_add_cancel hsk] at h
    · rw [hx.2 (by omega), map_zero]; exact (𝒜 k).zero_mem
  have hpair_sum : ∀ (k : ℕ) (hk : k ≤ d)
      (x y : ∀ i, B i)
      (hx : ∀ i, (s i ≤ k → x i ∈ ℬ i (k - s i)) ∧ (k < s i → x i = 0))
      (hy : ∀ i, (s i ≤ d - k → y i ∈ ℬ i (d - k - s i)) ∧ (d - k < s i → y i = 0)),
      deg ⟨(∑ i, f i (x i)) * (∑ j, f j (y j)),
        mul_mem_top_of_le 𝒜 d hk (Submodule.sum_mem _ fun i _ ↦ hf_mem i k (x i) (hx i))
          (Submodule.sum_mem _ fun j _ ↦ hf_mem j (d - k) (y j) (hy j))⟩ =
      ∑ i, if hsi : s i ≤ k ∧ k - s i ≤ dB i then
        (-1 : ℝ) ^ s i * degB i ⟨x i * y i, by
          have h1 := (hx i).1 hsi.1
          have h2 := (hy i).1 (by have := hdB i; omega)
          have hm := SetLike.GradedMul.mul_mem h1 h2
          rwa [show k - s i + (d - k - s i) = dB i by have := hdB i; omega] at hm⟩
      else 0 := by
    intro k hk x y hx hy
    have hmul_eq : (⟨(∑ i, f i (x i)) * (∑ j, f j (y j)),
        mul_mem_top_of_le 𝒜 d hk (Submodule.sum_mem _ fun i _ ↦ hf_mem i k (x i) (hx i))
          (Submodule.sum_mem _ fun j _ ↦ hf_mem j (d - k) (y j) (hy j))⟩ : 𝒜 d) =
        ∑ i, ∑ j, (⟨f i (x i) * f j (y j),
          mul_mem_top_of_le 𝒜 d hk (hf_mem i k (x i) (hx i))
            (hf_mem j (d - k) (y j) (hy j))⟩ : 𝒜 d) := by
      apply Subtype.ext
      simp only [Submodule.coe_sum]
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.mul_sum _ _ _
    rw [hmul_eq, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_sum]
    have hoff : ∀ j ∈ Finset.univ, j ≠ i →
        deg ⟨f i (x i) * f j (y j),
          mul_mem_top_of_le 𝒜 d hk (hf_mem i k (x i) (hx i))
            (hf_mem j (d - k) (y j) (hy j))⟩ = 0 := by
      intro j _ hji
      by_cases hsi : s i ≤ k
      · by_cases hsj : s j ≤ d - k
        · exact hortho i j hji.symm (k - s i) (d - k - s j) (by omega)
            (x i) (y j) ((hx i).1 hsi) ((hy j).1 hsj)
        · have hy0 : y j = 0 := (hy j).2 (by omega)
          convert map_zero deg
          simp [hy0]
      · have hx0 : x i = 0 := (hx i).2 (by omega)
        convert map_zero deg
        simp [hx0]
    rw [Finset.sum_eq_single i hoff (fun h ↦ absurd (Finset.mem_univ i) h)]
    by_cases hsi : s i ≤ k ∧ k - s i ≤ dB i
    · rw [dite_eq_left hsi]
      exact hdiag i (k - s i) (d - k - s i) (by have := hdB i; omega)
        (x i) (y i) ((hx i).1 hsi.1) ((hy i).1 (by have := hdB i; omega))
    · rw [dite_eq_right hsi]
      have hzero : x i = 0 := by
        by_cases h1 : s i ≤ k
        · have hgt : dB i < k - s i := by omega
          have hmem := (hx i).1 h1
          rwa [hvanB i _ hgt, Submodule.mem_bot] at hmem
        · exact (hx i).2 (by omega)
      convert map_zero deg
      simp [hzero]
  have hzero_of_pair : ∀ (k : ℕ) (hk : k ≤ d) (x : ∀ i, B i)
      (hx : ∀ i, (s i ≤ k → x i ∈ ℬ i (k - s i)) ∧ (k < s i → x i = 0)),
      (∀ wA : 𝒜 (d - k), deg ⟨(∑ i, f i (x i)) * wA.val,
        mul_mem_top_of_le 𝒜 d hk (Submodule.sum_mem _ fun i _ ↦ hf_mem i k (x i)
            (hx i)) wA.property⟩ =
        0) →
      ∀ i, x i = 0 := by
    intro k hk x hx hpairA i
    by_cases hsi : s i ≤ k ∧ k - s i ≤ dB i
    · have hPDi := (hKP i).1 (k - s i) hsi.2
      have hxi_mem : x i ∈ ℬ i (k - s i) := (hx i).1 hsi.1
      have hpair0 : poincarePairing (ℬ i) (dB i) (degB i) (k - s i) hsi.2 ⟨x i, hxi_mem⟩ = 0 := by
        ext w
        rw [LinearMap.zero_apply, poincarePairing_apply]
        let y : ∀ j, B j := fun j ↦ if hj : j = i then hj ▸ w.val else 0
        have hy : ∀ j, (s j ≤ d - k → y j ∈ ℬ j (d - k - s j)) ∧ (d - k < s j → y j = 0) := by
          intro j
          by_cases hj : j = i
          · subst hj
            have hdk : s j ≤ d - k := by have := hdB j; omega
            refine ⟨fun _ ↦ ?_, fun hlt ↦ by omega⟩
            simp only [y, dite_eq_left rfl]
            rw [show d - k - s j = dB j - (k - s j) by have := hdB j; omega]
            exact w.property
          · exact ⟨fun _ ↦ by simp [y, hj], fun _ ↦ by simp [y, hj]⟩
        let wA : 𝒜 (d - k) := ⟨∑ j, f j (y j),
          Submodule.sum_mem _ fun j _ ↦ hf_mem j (d - k) (y j) (hy j)⟩
        have h0 : deg ⟨(∑ j, f j (x j)) * (∑ j, f j (y j)),
            mul_mem_top_of_le 𝒜 d hk (Submodule.sum_mem _ fun j _ ↦ hf_mem j k (x j) (hx j))
              (Submodule.sum_mem _ fun j _ ↦ hf_mem j (d - k) (y j) (hy j))⟩ = 0 := hpairA wA
        rw [hpair_sum k hk x y hx hy] at h0
        have hrhs : (∑ j, if hsj : s j ≤ k ∧ k - s j ≤ dB j then
            (-1 : ℝ) ^ s j * degB j ⟨x j * y j, by
              have h1 := (hx j).1 hsj.1
              have h2 := (hy j).1 (by have := hdB j; omega)
              have hm := SetLike.GradedMul.mul_mem h1 h2
              rwa [show k - s j + (d - k - s j) = dB j by have := hdB j; omega] at hm⟩
            else 0) = (-1 : ℝ) ^ s i * degB i ⟨x i * w.val,
              mul_mem_top_of_le (ℬ i) (dB i) hsi.2 hxi_mem w.property⟩ := by
          rw [Finset.sum_eq_single i]
          · rw [dite_eq_left hsi]; congr 2; ext; simp [y]
          · intro j _ hji
            split_ifs with hsj
            · have hy0 : y j = 0 := by simp [y, hji]
              have hdeg0 : degB j ⟨x j * y j, by
                  have h1 := (hx j).1 hsj.1
                  have h2 := (hy j).1 (by have := hdB j; omega)
                  have hm := SetLike.GradedMul.mul_mem h1 h2
                  rwa [show k - s j + (d - k - s j) = dB j by have := hdB j; omega] at hm⟩ = 0 := by
                convert map_zero (degB j); simp [hy0]
              rw [hdeg0, mul_zero]
            · rfl
          · intro h; exact absurd (Finset.mem_univ i) h
        rw [hrhs] at h0
        exact (mul_eq_zero.mp h0).resolve_left (pow_ne_zero _ (by norm_num))
      exact congrArg Subtype.val (hPDi.1 (hpair0.trans (map_zero _).symm))
    · by_cases h1 : s i ≤ k
      · have hmem := (hx i).1 h1
        rwa [hvanB i _ (by omega), Submodule.mem_bot] at hmem
      · exact (hx i).2 (by omega)
  have hinj : ∀ (k : ℕ) (hk : k ≤ d) (x : ∀ i, B i)
      (hx : ∀ i, (s i ≤ k → x i ∈ ℬ i (k - s i)) ∧ (k < s i → x i = 0)),
      (∑ i, f i (x i)) = 0 → ∀ i, x i = 0 := fun k hk x hx hsum ↦
    hzero_of_pair k hk x hx fun wA ↦ by
      convert map_zero deg
      simp [hsum]
  refine ⟨?_, ?_, ?_⟩
  · -- Poincaré Duality
    intro k hk
    refine ⟨fun z₁ z₂ hEq ↦ ?_, fun φ ↦ ?_⟩
    · have hdiff : poincarePairing 𝒜 d deg k hk (z₁ - z₂) = 0 := by
        rw [map_sub, hEq, sub_self]
      obtain ⟨x, hx, hzx⟩ := hsurj k hk (z₁ - z₂)
      have hx0 : ∀ i, x i = 0 := hzero_of_pair k hk x hx fun wA ↦ by
        have h0 := LinearMap.congr_fun hdiff wA
        rw [poincarePairing_apply, LinearMap.zero_apply] at h0
        convert h0 using 2
        ext; exact congrArg (· * wA.val) hzx.symm
      exact sub_eq_zero.mp (Subtype.ext (hzx.trans (by simp [hx0])))
    · -- Surjectivity of poincarePairing
      have hex : ∀ i, ∃ xi : B i,
          ∃ hxi : (s i ≤ k → xi ∈ ℬ i (k - s i)) ∧ (k < s i → xi = 0),
          ∀ hsi : s i ≤ k ∧ k - s i ≤ dB i, ∀ w : ℬ i (dB i - (k - s i)),
            (-1 : ℝ) ^ s i * degB i ⟨xi * w.val,
              mul_mem_top_of_le (ℬ i) (dB i) hsi.2 (hxi.1 hsi.1) w.property⟩ =
            φ ⟨f i w.val, by
              have h := hdeg_f i (dB i - (k - s i)) w.val w.property
              rwa [show dB i - (k - s i) + s i = d - k by have := hdB i; omega] at h⟩ := by
        intro i
        by_cases hsi : s i ≤ k ∧ k - s i ≤ dB i
        · let ψ : ℬ i (dB i - (k - s i)) →ₗ[ℝ] ℝ :=
            ((-1 : ℝ) ^ s i) •
              { toFun := fun w ↦ φ ⟨f i w.val, by
                  have h := hdeg_f i (dB i - (k - s i)) w.val w.property
                  rwa [show dB i - (k - s i) + s i = d - k by have := hdB i; omega] at h⟩
                map_add' := fun w₁ w₂ ↦ by rw [← map_add]; congr 1; ext; exact map_add (f i) _ _
                map_smul' := fun c w ↦ by
                  have hfeq : (⟨f i (c • w.val), by
                      have h := hdeg_f i (dB i - (k -
                          s i)) (c • w.val) (Submodule.smul_mem _ c w.property)
                      rwa [show dB i - (k - s i) + s i = d - k by have := hdB i; omega] at h⟩ :
                      𝒜 (d - k)) = c • ⟨f i w.val, by
                      have h := hdeg_f i (dB i - (k - s i)) w.val w.property
                      rwa [show dB i - (k - s i) + s i = d - k by have := hdB i; omega] at h⟩ := by
                    ext; exact map_smul (f i) c w.val
                  change φ ⟨f i (c • w.val), _⟩ = c * φ ⟨f i w.val, _⟩
                  rw [hfeq, map_smul, smul_eq_mul] }
          obtain ⟨xi, hxi⟩ := ((hKP i).1 (k - s i) hsi.2).2 ψ
          refine ⟨xi.val, ⟨fun _ ↦ xi.property, fun hlt ↦ by omega⟩, fun _ w ↦ ?_⟩
          have hw := LinearMap.congr_fun hxi w
          rw [poincarePairing_apply] at hw
          dsimp only [ψ, LinearMap.smul_apply, smul_eq_mul] at hw
          rw [hw, ← mul_assoc, ← sq, ← pow_mul, mul_comm (s i) 2, pow_mul]
          norm_num
        · refine ⟨0, ⟨fun _ ↦ (ℬ i _).zero_mem, fun _ ↦ rfl⟩, fun h ↦ absurd h hsi⟩
      choose x hx hxeq using hex
      refine ⟨⟨∑ i, f i (x i), Submodule.sum_mem _ fun i _ ↦ hf_mem i k (x i) (hx i)⟩, ?_⟩
      ext z
      obtain ⟨y, hy, hzy⟩ := hsurj (d - k) (Nat.sub_le d k) z
      rw [poincarePairing_apply]
      have harg : (⟨(∑ i, f i (x i)) * z.val,
          mul_mem_top_of_le 𝒜 d hk (Submodule.sum_mem _ fun i _ ↦ hf_mem i k (x i)
              (hx i)) z.property⟩ :
          𝒜 d) =
          ⟨(∑ i, f i (x i)) * (∑ j, f j (y j)),
            mul_mem_top_of_le 𝒜 d hk (Submodule.sum_mem _ fun i _ ↦ hf_mem i k (x i) (hx i))
              (Submodule.sum_mem _ fun j _ ↦ hf_mem j (d - k) (y j) (hy j))⟩ := by
        ext; exact congrArg ((∑ i, f i (x i)) * ·) hzy
      rw [harg, hpair_sum k hk x y hx hy]
      have hz_eq : z = ∑ i, (⟨f i (y i), hf_mem i (d - k) (y i) (hy i)⟩ : 𝒜 (d - k)) := by
        ext; simpa [Submodule.coe_sum] using hzy
      rw [hz_eq, map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hsi : s i ≤ k ∧ k - s i ≤ dB i
      · rw [dite_eq_left hsi]
        have hyi : y i ∈ ℬ i (dB i - (k - s i)) := by
          have h := (hy i).1 (by have := hdB i; omega)
          rwa [show d - k - s i = dB i - (k - s i) by have := hdB i; omega] at h
        simpa using hxeq i hsi ⟨y i, hyi⟩
      · rw [dite_eq_right hsi]
        have hy0 : y i = 0 := by
          by_cases h1 : s i ≤ d - k
          · have h2 : dB i < d - k - s i := by have := hdB i; omega
            have hmem := (hy i).1 h1
            rwa [hvanB i _ h2, Submodule.mem_bot] at hmem
          · exact (hy i).2 (by omega)
        have : (⟨f i (y i), hf_mem i (d - k) (y i) (hy i)⟩ : 𝒜 (d - k)) = 0 := by
          ext; simp [hy0]
        rw [this, map_zero]
  · -- Hard Lefschetz
    intro k hk
    refine ⟨fun z₁ z₂ hEq ↦ ?_, fun w ↦ ?_⟩
    · have hL0 : ℓ ^ (d - 2 * k) * (z₁ - z₂).val = 0 := by
        have h := congrArg Subtype.val hEq
        simp only [coe_lefschetzMap_apply] at h
        rw [Submodule.coe_sub, mul_sub, sub_eq_zero]; exact h
      obtain ⟨x, hx, hzx⟩ := hsurj k (by omega) (z₁ - z₂)
      let y : ∀ i, B i := fun i ↦ if s i ≤ k then ℓB i ^ (d - 2 * k) * x i else 0
      have hy : ∀ i, (s i ≤ d - k → y i ∈ ℬ i (d - k - s i)) ∧ (d - k < s i → y i = 0) := by
        intro i
        by_cases hsk : s i ≤ k
        · refine ⟨fun _ ↦ ?_, fun hlt ↦ by omega⟩
          simp only [y, ite_eq_left hsk]
          have hm := SetLike.GradedMul.mul_mem
            (pow_mem_of_mem_one (ℬ i) (hℓB i) (d - 2 * k)) ((hx i).1 hsk)
          rwa [show d - 2 * k + (k - s i) = d - k - s i by omega] at hm
        · exact ⟨fun _ ↦ by simp [y, hsk], fun _ ↦ by simp [y, hsk]⟩
      have hsum_y : (∑ i, f i (y i)) = 0 := by
        have : (∑ i, f i (y i)) = ℓ ^ (d - 2 * k) * (z₁ - z₂).val := by
          rw [hzx, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          by_cases hsk : s i ≤ k
          · simp only [y, ite_eq_left hsk, hinter_pow]
          · simp only [y, ite_eq_right hsk, (hx i).2 (by omega), map_zero, mul_zero]
        rw [this, hL0]
      have hy0 := hinj (d - k) (Nat.sub_le d k) y hy hsum_y
      have hx0 : ∀ i, x i = 0 := fun i ↦ by
        by_cases hsk : s i ≤ k
        · have hkBi : 2 * (k - s i) ≤ dB i := by have := hdB i; omega
          have hHLi := (hKP i).2.1 (k - s i) hkBi
          have hLxi : lefschetzMap (ℬ i) (dB i) (hℓB i) (k - s i) hkBi
              ⟨x i, (hx i).1 hsk⟩ = 0 := by
            ext
            rw [coe_lefschetzMap_apply, Submodule.coe_zero,
              show dB i - 2 * (k - s i) = d - 2 * k by have := hdB i; omega]
            simpa [y, ite_eq_left hsk] using hy0 i
          exact congrArg Subtype.val (hHLi.1 (hLxi.trans (map_zero _).symm))
        · exact (hx i).2 (by omega)
      exact sub_eq_zero.mp (Subtype.ext (hzx.trans (by simp [hx0])))
    · -- Surjectivity of lefschetzMap
      obtain ⟨y, hy, hwy⟩ := hsurj (d - k) (Nat.sub_le d k) w
      have hex : ∀ i, ∃ xi : B i,
          ((s i ≤ k → xi ∈ ℬ i (k - s i)) ∧ (k < s i → xi = 0)) ∧
          ℓB i ^ (d - 2 * k) * xi = y i := by
        intro i
        by_cases hsk : s i ≤ k
        · have hkBi : 2 * (k - s i) ≤ dB i := by have := hdB i; omega
          have hyi : y i ∈ ℬ i (dB i - (k - s i)) := by
            have h := (hy i).1 (by omega)
            rwa [show d - k - s i = dB i - (k - s i) by have := hdB i; omega] at h
          obtain ⟨xi, hxi⟩ := ((hKP i).2.1 (k - s i) hkBi).2 ⟨y i, hyi⟩
          refine ⟨xi.val, ⟨fun _ ↦ xi.property, fun hlt ↦ by omega⟩, ?_⟩
          have hval := congrArg Subtype.val hxi
          rw [coe_lefschetzMap_apply,
            show dB i - 2 * (k - s i) = d - 2 * k by have := hdB i; omega] at hval
          exact hval
        · have hy0 : y i = 0 := by
            by_cases h1 : s i ≤ d - k
            · have h2 : dB i < d - k - s i := by have := hdB i; omega
              have hmem := (hy i).1 h1
              rwa [hvanB i _ h2, Submodule.mem_bot] at hmem
            · exact (hy i).2 (by omega)
          exact ⟨0, ⟨fun h ↦ absurd h hsk, fun _ ↦ rfl⟩, by simp [hy0]⟩
      choose x hx hxeq using hex
      refine ⟨⟨∑ i, f i (x i), Submodule.sum_mem _ fun i _ ↦ hf_mem i k (x i) (hx i)⟩, ?_⟩
      ext
      rw [coe_lefschetzMap_apply, Finset.mul_sum, hwy]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [hinter_pow, hxeq]
  · -- Hodge–Riemann
    intro k hk z hzP hz0
    obtain ⟨x, hx, hzx⟩ := hsurj k (by omega) z
    have hxP : ∀ i (hsk : s i ≤ k),
        (⟨x i, (hx i).1 hsk⟩ : ℬ i (k - s i)) ∈ kahlerPrimitive (ℬ i) (dB i) (ℓB i) (k - s i) := by
      intro i hsk
      rw [mem_kahlerPrimitive_iff,
        show dB i - 2 * (k - s i) + 1 = d - 2 * k + 1 by have := hdB i; omega]
      rcases Nat.eq_zero_or_pos k with rfl | hk1
      · have hsi0 : s i = 0 := by omega
        have hdBi : dB i = d := by have := hdB i; omega
        have hmem : ℓB i ^ (d - 2 * 0 + 1) * x i ∈ ℬ i (dB i + 1) := by
          have hm := SetLike.GradedMul.mul_mem
            (pow_mem_of_mem_one (ℬ i) (hℓB i) (d + 1)) ((hx i).1 hsk)
          rwa [show d + 1 + (0 - s i) = dB i + 1 by omega] at hm
        rwa [hvanB i (dB i + 1) (Nat.lt_succ_self _), Submodule.mem_bot] at hmem
      · let y : ∀ j, B j := fun j ↦ if s j ≤ k then ℓB j ^ (d - 2 * k + 1) * x j else 0
        have hy : ∀ j, (s j ≤ d - k + 1 → y j ∈ ℬ j (d - k + 1 - s j)) ∧
            (d - k + 1 < s j → y j = 0) := by
          intro j
          by_cases hsj : s j ≤ k
          · refine ⟨fun _ ↦ ?_, fun hlt ↦ by omega⟩
            simp only [y, ite_eq_left hsj]
            have hm := SetLike.GradedMul.mul_mem
              (pow_mem_of_mem_one (ℬ j) (hℓB j) (d - 2 * k + 1)) ((hx j).1 hsj)
            rwa [show d - 2 * k + 1 + (k - s j) = d - k + 1 - s j by omega] at hm
          · exact ⟨fun _ ↦ by simp [y, hsj], fun _ ↦ by simp [y, hsj]⟩
        have hsum_y : (∑ j, f j (y j)) = 0 := by
          have h1 : (∑ j, f j (y j)) = ℓ ^ (d - 2 * k + 1) * z.val := by
            rw [hzx, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            by_cases hsj : s j ≤ k
            · simp only [y, ite_eq_left hsj, hinter_pow]
            · simp only [y, ite_eq_right hsj, (hx j).2 (by omega), map_zero, mul_zero]
          rw [h1, (mem_kahlerPrimitive_iff 𝒜 d).mp hzP]
        have hy0 := hinj (d - k + 1) (by omega) y hy hsum_y i
        simpa [y, ite_eq_left hsk] using hy0
    let y : ∀ i, B i := fun i ↦ if s i ≤ k then ℓB i ^ (d - 2 * k) * x i else 0
    have hy : ∀ i, (s i ≤ d - k → y i ∈ ℬ i (d - k - s i)) ∧ (d - k < s i → y i = 0) := by
      intro i
      by_cases hsk : s i ≤ k
      · refine ⟨fun _ ↦ ?_, fun hlt ↦ by omega⟩
        simp only [y, ite_eq_left hsk]
        have hm := SetLike.GradedMul.mul_mem
          (pow_mem_of_mem_one (ℬ i) (hℓB i) (d - 2 * k)) ((hx i).1 hsk)
        rwa [show d - 2 * k + (k - s i) = d - k - s i by omega] at hm
      · exact ⟨fun _ ↦ by simp [y, hsk], fun _ ↦ by simp [y, hsk]⟩
    have hLz : ℓ ^ (d - 2 * k) * (z.val * z.val) = (∑ i, f i (x i)) * (∑ j, f j (y j)) := by
      calc ℓ ^ (d - 2 * k) * (z.val * z.val)
          = z.val * (ℓ ^ (d - 2 * k) * z.val) := by ring
        _ = (∑ i, f i (x i)) * (∑ j, f j (y j)) := by
            rw [hzx]; congr 1
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            by_cases hsj : s j ≤ k
            · simp only [y, ite_eq_left hsj, hinter_pow]
            · simp only [y, ite_eq_right hsj, (hx j).2 (by omega), map_zero, mul_zero]
    rw [lefschetzBilin_apply]
    have hdeg_eq : deg ⟨ℓ ^ (d - 2 * k) * (z.val * z.val),
        pow_sub_two_mul_mul_mem_top 𝒜 d hℓ hk z.property z.property⟩ =
        ∑ i, if hsi : s i ≤ k ∧ k - s i ≤ dB i then
          (-1 : ℝ) ^ s i * degB i ⟨x i * y i, by
            have h1 := (hx i).1 hsi.1
            have h2 := (hy i).1 (by have := hdB i; omega)
            have hm := SetLike.GradedMul.mul_mem h1 h2
            rwa [show k - s i + (d - k - s i) = dB i by have := hdB i; omega] at hm⟩
        else 0 := by
      convert hpair_sum k (by omega) x y hx hy using 2
      ext; exact hLz
    rw [hdeg_eq, Finset.mul_sum]
    have hhr_pos : ∀ i (hsi : s i ≤ k ∧ k - s i ≤ dB i), x i ≠ 0 →
        0 < (-1 : ℝ) ^ k * ((-1 : ℝ) ^ s i * degB i ⟨x i * y i, by
          have h1 := (hx i).1 hsi.1
          have h2 := (hy i).1 (by have := hdB i; omega)
          have hm := SetLike.GradedMul.mul_mem h1 h2
          rwa [show k - s i + (d - k - s i) = dB i by have := hdB i; omega] at hm⟩) := by
      intro i hsi hxi0
      have hhr := (hKP i).2.2 (k - s i) (by have := hdB i; omega) ⟨x i, (hx i).1 hsi.1⟩
        (hxP i hsi.1) (fun h ↦ hxi0 (congrArg Subtype.val h))
      rw [lefschetzBilin_apply] at hhr
      have hsign : (-1 : ℝ) ^ k * (-1 : ℝ) ^ s i = (-1 : ℝ) ^ (k - s i) := by
        rw [← pow_add, show k + s i = (k - s i) + 2 * s i by omega, pow_add, pow_mul]
        norm_num
      rw [← mul_assoc, hsign]
      convert hhr using 3
      ext; simp only [y, ite_eq_left hsi.1, show dB i - 2 * (k - s i) = d - 2 * k by
        have := hdB i; omega]
      ring
    have hterm_nn : ∀ i : ι, 0 ≤ (-1 : ℝ) ^ k * (if hsi : s i ≤ k ∧ k - s i ≤ dB i then
        (-1 : ℝ) ^ s i * degB i ⟨x i * y i, by
          have h1 := (hx i).1 hsi.1
          have h2 := (hy i).1 (by have := hdB i; omega)
          have hm := SetLike.GradedMul.mul_mem h1 h2
          rwa [show k - s i + (d - k - s i) = dB i by have := hdB i; omega] at hm⟩
        else 0) := by
      intro i
      split_ifs with hsi
      · by_cases hxi0 : x i = 0
        · have hdeg0 : degB i ⟨x i * y i, by
              have h1 := (hx i).1 hsi.1
              have h2 := (hy i).1 (by have := hdB i; omega)
              have hm := SetLike.GradedMul.mul_mem h1 h2
              rwa [show k - s i + (d - k - s i) = dB i by have := hdB i; omega] at hm⟩ = 0 := by
            convert map_zero (degB i); simp [hxi0]
          rw [hdeg0, mul_zero, mul_zero]
        · exact (hhr_pos i hsi hxi0).le
      · rw [mul_zero]
    obtain ⟨i₀, hi₀⟩ : ∃ i₀ : ι, x i₀ ≠ 0 := by
      by_contra! h
      exact hz0 (Subtype.ext (hzx.trans (by simp [h])))
    have hsi₀ : s i₀ ≤ k ∧ k - s i₀ ≤ dB i₀ := by
      have h1 : s i₀ ≤ k := by by_contra hlt; exact hi₀ ((hx i₀).2 (by omega))
      exact ⟨h1, by have := hdB i₀; omega⟩
    refine Finset.sum_pos' (fun i _ ↦ hterm_nn i) ⟨i₀, Finset.mem_univ i₀, ?_⟩
    rw [dite_eq_left hsi₀]
    exact hhr_pos i₀ hsi₀ hi₀

end OrthoDirectSum

end GradedAlgebra
