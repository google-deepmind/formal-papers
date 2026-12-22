module

public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Martingale.Basic

import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.Probability.Martingale.Basic

/-!
# Discrete-Time Kallenberg–Sztencel Planar Martingale Reduction

This module formalizes the discrete-time Kallenberg–Sztencel theorem (1991, Theorem 3.1): every
discrete-time martingale $M : \mathbb{N} \to \Omega \to E$ taking values in an arbitrary real
Hilbert space $E$ (without finite-dimensionality, separability, or second-countability assumptions)
admits, on an enlarged filtered probability space over any finite horizon $n \in \mathbb{N}$, a
planar martingale $N : \mathbb{N} \to \Omega' \to \mathbb{R}^2$ (`EuclideanSpace ℝ (Fin 2)`) whose
marginal norms $(\|N_k\|)_{k \le n}$ and increment norms $(\|N_{k+1} - N_k\|)_{k < n}$ have the
exact same joint distributions as those of $M$.

The construction adjoins $n$ independent fair Bernoulli coins (`ksCoinMeasure n` on `Fin n → Bool`)
with the coordinate filtration `ksCoinFiltration n`, normalizes Hilbert-space directions via
`ksUnitDir` (whose strong measurability holds without `[SecondCountableTopology E]` by a sequential
approximation limit via `stronglyMeasurable_of_tendsto`), and at each step $k < n$ decomposes the
increment $\Delta M_k = M_{k+1} - M_k$ along $u_k = \mathrm{ksUnitDir}(M_k)$ and its orthogonal
complement, rotating them onto the planar unit vector $w_k = \mathrm{ksPlanarUnit}(N_k)$ and its
perpendicular `ksPlanarOrtho w_k` multiplied by an independent Rademacher sign.

## Main declarations

* `MeasureTheory.ksCoinMeasure`, `MeasureTheory.measurePreserving_fst_ksCoinMeasure`,
  `MeasureTheory.ksCoinFiltration`, `MeasureTheory.ksProdFiltration`: enlarged fair-coin
  probability space, coordinate projection preservation, and product filtration.
* `MeasureTheory.ksPlanarOrtho`, `MeasureTheory.norm_ksPlanarOrtho`,
  `MeasureTheory.real_inner_ksPlanarOrtho`, `MeasureTheory.ksPlanarUnit`,
  `MeasureTheory.norm_ksPlanarUnit`, `MeasureTheory.norm_smul_ksPlanarUnit`: planar orthogonal
  rotation and everywhere-unit normalization on `EuclideanSpace ℝ (Fin 2)`.
* `MeasureTheory.ksUnitDir`, `MeasureTheory.stronglyMeasurable_ksUnitDir`: Hilbert-space unit
  direction and its separability-free strong measurability.
* `MeasureTheory.ksMartingale`, `MeasureTheory.norm_ksMartingale_eq`,
  `MeasureTheory.norm_ksMartingale_sub_eq`, `MeasureTheory.ksMartingale_zero_eq_zero`,
  `MeasureTheory.martingale_ksMartingale`: explicit planar reduction martingale and exact pathwise
  norm preservation.
* `MeasureTheory.identDistrib_norm_ksMartingale`,
  `MeasureTheory.identDistrib_norm_ksMartingale_at`,
  `MeasureTheory.identDistrib_norm_sub_ksMartingale`,
  `MeasureTheory.exists_martingale_finTwo_identDistrib_norm`: joint law identification and
  packaged planar martingale existence theorem.
* `MeasureTheory.exists_nontrivial_ksMartingale_finThree`,
  `MeasureTheory.exists_nonMartingale_ksMartingale_not_martingale`,
  `MeasureTheory.exists_deterministic_sign_not_martingale_finThree`: non-vacuity and sharpness
  witnesses on `EuclideanSpace ℝ (Fin 3)`.

## References

* Tomas Juškevičius, Matas Šileikis, *Concentration inequalities for vector-valued martingales*,
  arXiv:2610.31449 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Set
open scoped NNReal ENNReal Topology MeasureTheory ProbabilityTheory

namespace MeasureTheory

/-! ### Fair-coin product probability space and product filtration -/

section Enlargement

/-- Product of `n` independent fair Bernoulli measures on `Fin n → Bool`, assigning probability
`1 / 2` to `true` and `false` on each coordinate. -/
noncomputable def ksCoinMeasure (n : ℕ) : Measure (Fin n → Bool) :=
  Measure.pi fun _ : Fin n ↦
    ProbabilityTheory.bernoulliMeasure true false ⟨1 / 2, by constructor <;> norm_num⟩

/-- Definitional formula for `ksCoinMeasure`. -/
theorem ksCoinMeasure_def (n : ℕ) :
    ksCoinMeasure n = Measure.pi fun _ : Fin n ↦
      ProbabilityTheory.bernoulliMeasure true false ⟨1 / 2, by constructor <;> norm_num⟩ :=
  (rfl)

/-- `ksCoinMeasure n` is a probability measure for every horizon `n`. -/
instance instIsProbabilityMeasureKsCoinMeasure (n : ℕ) :
    IsProbabilityMeasure (ksCoinMeasure n) := by
  rw [ksCoinMeasure_def]
  infer_instance

/-- Measure of a measurable box under `ksCoinMeasure n`. -/
@[simp, grind =]
theorem ksCoinMeasure_pi (n : ℕ) (s : Fin n → Set Bool) :
    ksCoinMeasure n (Set.univ.pi s) =
      ∏ i : Fin n,
        ProbabilityTheory.bernoulliMeasure true false ⟨1 / 2, by constructor <;> norm_num⟩
          (s i) := by
  rw [ksCoinMeasure_def, Measure.pi_pi]

/-- Every singleton outcome in `Fin n → Bool` has `ksCoinMeasure n`-mass `(1 / 2) ^ n`. -/
@[simp, grind =]
theorem ksCoinMeasure_singleton (n : ℕ) (σ : Fin n → Bool) :
    ksCoinMeasure n {σ} = (1 / 2 : ℝ≥0∞) ^ n := by
  rw [ksCoinMeasure_def, Measure.pi_singleton]
  have hhalf : ∀ b : Bool,
      ProbabilityTheory.bernoulliMeasure true false ⟨1 / 2, by constructor <;> norm_num⟩ {b} =
        (1 / 2 : ℝ≥0∞) := fun b ↦ by
    cases b with
    | false =>
      rw [ProbabilityTheory.bernoulliMeasure_apply_of_notMem_of_mem _
        (measurableSet_singleton false) (by simp) (Set.mem_singleton false),
        show (1 / 2 : ℝ≥0∞) = ((2⁻¹ : ℝ≥0) : ℝ≥0∞) from by
          rw [ENNReal.coe_inv (by norm_num)]; norm_num,
        ENNReal.coe_inj, ← NNReal.coe_inj]
      simp [unitInterval.symm]; norm_num
    | true =>
      rw [ProbabilityTheory.bernoulliMeasure_apply_of_mem_of_notMem _
        (measurableSet_singleton true) (Set.mem_singleton true) (by simp),
        show (1 / 2 : ℝ≥0∞) = ((2⁻¹ : ℝ≥0) : ℝ≥0∞) from by
          rw [ENNReal.coe_inv (by norm_num)]; norm_num,
        ENNReal.coe_inj, ← NNReal.coe_inj]
      simp
  simp_rw [hhalf, Finset.prod_const, Finset.card_fin]

/-- Projecting onto the original space `Ω` preserves measure from `P.prod (ksCoinMeasure n)`
to `P`. -/
theorem measurePreserving_fst_ksCoinMeasure {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (n : ℕ) : MeasurePreserving Prod.fst (P.prod (ksCoinMeasure n)) P :=
  measurePreserving_fst

/-- The coordinate filtration on `Fin n → Bool` generated at time `k` by the first `k` coins
`σ i` with `(i : ℕ) < k` (trivial `⊥` at `k = 0`). -/
@[instance_reducible]
def ksCoinFiltration (n k : ℕ) : MeasurableSpace (Fin n → Bool) :=
  ⨆ (i : Fin n) (_ : (i : ℕ) < k), MeasurableSpace.comap (fun σ ↦ σ i) inferInstance

/-- Definitional formula for `ksCoinFiltration`. -/
theorem ksCoinFiltration_def (n k : ℕ) :
    ksCoinFiltration n k =
      ⨆ (i : Fin n) (_ : (i : ℕ) < k), MeasurableSpace.comap (fun σ ↦ σ i) inferInstance :=
  (rfl)

/-- At time `0`, `ksCoinFiltration n 0` is the trivial σ-algebra `⊥`. -/
@[simp, grind =]
theorem ksCoinFiltration_zero (n : ℕ) : ksCoinFiltration n 0 = ⊥ := by
  rw [ksCoinFiltration_def]
  exact le_antisymm (iSup₂_le fun i hi ↦ False.elim (Nat.not_lt_zero i hi)) bot_le

/-- `ksCoinFiltration n` is monotone in time. -/
theorem ksCoinFiltration_mono (n : ℕ) : Monotone (ksCoinFiltration n) := by
  intro k l hkl
  rw [ksCoinFiltration_def, ksCoinFiltration_def]
  exact iSup_mono fun i ↦ iSup_le fun hi ↦
    le_iSup (fun _ : (i : ℕ) < l ↦
      MeasurableSpace.comap (fun σ : Fin n → Bool ↦ σ i) inferInstance) (hi.trans_le hkl)

/-- Every σ-algebra `ksCoinFiltration n k` is a sub-σ-algebra of the product σ-algebra on
`Fin n → Bool`. -/
theorem ksCoinFiltration_le (n k : ℕ) :
    ksCoinFiltration n k ≤ (inferInstance : MeasurableSpace (Fin n → Bool)) := by
  rw [ksCoinFiltration_def]
  exact iSup₂_le fun i _ ↦ (measurable_pi_apply i).comap_le

/-- One-step update law for `ksCoinFiltration n (k + 1)`. -/
theorem ksCoinFiltration_succ (n k : ℕ) :
    ksCoinFiltration n (k + 1) =
      if hk : k < n then
        ksCoinFiltration n k ⊔ MeasurableSpace.comap (fun σ ↦ σ ⟨k, hk⟩) inferInstance
      else ksCoinFiltration n k := by
  split_ifs with hk
  · refine le_antisymm ?_ (sup_le (ksCoinFiltration_mono n k.le_succ) ?_)
    · rw [ksCoinFiltration_def]
      refine iSup₂_le fun i hi ↦ ?_
      rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with hlt | heq
      · exact le_sup_of_le_left (le_iSup_of_le i (le_iSup_of_le hlt le_rfl))
      · have hid : i = ⟨k, hk⟩ := Fin.ext heq; subst hid; exact le_sup_right
    · rw [ksCoinFiltration_def]
      exact le_iSup_of_le ⟨k, hk⟩ (le_iSup_of_le (Nat.lt_succ_self k) le_rfl)
  · refine le_antisymm ?_ (ksCoinFiltration_mono n k.le_succ)
    rw [ksCoinFiltration_def]
    exact iSup₂_le fun i _ ↦
      le_iSup_of_le i (le_iSup_of_le (i.isLt.trans_le (Nat.le_of_not_lt hk)) le_rfl)

/-- Every coin coordinate `σ ↦ σ i` with `(i : ℕ) < k` is measurable with respect to
`ksCoinFiltration n k`. -/
theorem measurable_eval_ksCoinFiltration (n k : ℕ) {i : Fin n} (hi : (i : ℕ) < k) :
    Measurable[ksCoinFiltration n k] (fun σ : Fin n → Bool ↦ σ i) := by
  rw [ksCoinFiltration_def]
  exact measurable_iff_comap_le.mpr (le_iSup_of_le i (le_iSup_of_le hi le_rfl))

@[instance_reducible]
private def ksCoordInvSigma (n k : ℕ) : MeasurableSpace (Fin n → Bool) where
  MeasurableSet' B :=
    ∀ σ τ : Fin n → Bool, (∀ i : Fin n, (i : ℕ) < k → σ i = τ i) → (σ ∈ B ↔ τ ∈ B)
  measurableSet_empty _ _ _ := Iff.rfl
  measurableSet_compl _ hB σ τ hst := (hB σ τ hst).not
  measurableSet_iUnion f hf σ τ hst := by
    simp only [Set.mem_iUnion]
    exact exists_congr fun i ↦ hf i σ τ hst

private theorem ksCoinFiltration_le_ksCoordInvSigma (n k : ℕ) :
    ksCoinFiltration n k ≤ ksCoordInvSigma n k := by
  rw [ksCoinFiltration_def]
  refine iSup₂_le fun i hi B hB ↦ ?_
  rcases hB with ⟨C, _, rfl⟩
  intro σ τ hst
  simp only [Set.mem_preimage, hst i hi]

private theorem mem_iff_of_measurableSet_ksCoinFiltration {n k : ℕ} {B : Set (Fin n → Bool)}
    (hB : MeasurableSet[ksCoinFiltration n k] B) {σ τ : Fin n → Bool}
    (hst : ∀ i : Fin n, (i : ℕ) < k → σ i = τ i) : σ ∈ B ↔ τ ∈ B :=
  ksCoinFiltration_le_ksCoordInvSigma n k B hB σ τ hst

private theorem eq_of_stronglyMeasurable_ksCoinFiltration {F : Type*} [TopologicalSpace F]
    [T2Space F] {n k : ℕ} {f : (Fin n → Bool) → F}
    (hf : StronglyMeasurable[ksCoinFiltration n k] f) {σ τ : Fin n → Bool}
    (hst : ∀ i : Fin n, (i : ℕ) < k → σ i = τ i) : f σ = f τ := by
  have happrox : ∀ m : ℕ, hf.approx m σ = hf.approx m τ := fun m ↦ by
    have hm : MeasurableSet[ksCoinFiltration n k] (hf.approx m ⁻¹' {hf.approx m σ}) :=
      @SimpleFunc.measurableSet_fiber (Fin n → Bool) F (ksCoinFiltration n k) (hf.approx m) _
    exact (mem_iff_of_measurableSet_ksCoinFiltration hm hst).mp rfl |>.symm
  have htend_τ : Tendsto (fun m ↦ hf.approx m σ) atTop (𝓝 (f τ)) := by
    simpa only [happrox] using hf.tendsto_approx τ
  exact tendsto_nhds_unique (hf.tendsto_approx σ) htend_τ

/-- Enlarged product filtration `(ℱ k).prod (ksCoinFiltration n k)` on `Ω × (Fin n → Bool)`. -/
def ksProdFiltration {Ω : Type*} {mΩ : MeasurableSpace Ω} (ℱ : Filtration ℕ mΩ) (n : ℕ) :
    Filtration ℕ (mΩ.prod (inferInstance : MeasurableSpace (Fin n → Bool))) where
  seq k := (ℱ k).prod (ksCoinFiltration n k)
  mono' _ _ hkl :=
    sup_le_sup (MeasurableSpace.comap_mono (ℱ.mono hkl))
      (MeasurableSpace.comap_mono (ksCoinFiltration_mono n hkl))
  le' k :=
    sup_le_sup (MeasurableSpace.comap_mono (ℱ.le k))
      (MeasurableSpace.comap_mono (ksCoinFiltration_le n k))

/-- Definitional formula for the sequence of σ-algebras in `ksProdFiltration`. -/
theorem ksProdFiltration_def {Ω : Type*} {mΩ : MeasurableSpace Ω} (ℱ : Filtration ℕ mΩ)
    (n : ℕ) : (ksProdFiltration ℱ n).seq = fun k ↦ (ℱ k).prod (ksCoinFiltration n k) :=
  (rfl)

/-- Evaluation of `ksProdFiltration` at time `k`. -/
@[simp, grind =]
theorem ksProdFiltration_apply {Ω : Type*} {mΩ : MeasurableSpace Ω} (ℱ : Filtration ℕ mΩ)
    (n k : ℕ) : ksProdFiltration ℱ n k = (ℱ k).prod (ksCoinFiltration n k) :=
  (rfl)

end Enlargement

/-! ### Planar orthogonal rotation and unit-direction normalization -/

section Geometry

/-- Quarter-turn orthogonal rotation `(-w₁, w₀)` on `EuclideanSpace ℝ (Fin 2)`. -/
def ksPlanarOrtho (w : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  !₂[-w 1, w 0]

/-- Definitional formula for `ksPlanarOrtho`. -/
theorem ksPlanarOrtho_def (w : EuclideanSpace ℝ (Fin 2)) :
    ksPlanarOrtho w = !₂[-w 1, w 0] :=
  (rfl)

/-- Zeroth coordinate of `ksPlanarOrtho w`. -/
@[simp, grind =]
theorem ksPlanarOrtho_apply_zero (w : EuclideanSpace ℝ (Fin 2)) :
    ksPlanarOrtho w 0 = -w 1 :=
  (rfl)

/-- First coordinate of `ksPlanarOrtho w`. -/
@[simp, grind =]
theorem ksPlanarOrtho_apply_one (w : EuclideanSpace ℝ (Fin 2)) :
    ksPlanarOrtho w 1 = w 0 :=
  (rfl)

/-- `ksPlanarOrtho` preserves the Euclidean norm on `EuclideanSpace ℝ (Fin 2)`. -/
@[simp, grind =]
theorem norm_ksPlanarOrtho (w : EuclideanSpace ℝ (Fin 2)) : ‖ksPlanarOrtho w‖ = ‖w‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  simp only [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, ksPlanarOrtho_apply_zero,
    ksPlanarOrtho_apply_one, neg_sq]
  ring

/-- `ksPlanarOrtho w` is orthogonal to `w`. -/
@[simp, grind =]
theorem real_inner_ksPlanarOrtho (w : EuclideanSpace ℝ (Fin 2)) :
    inner ℝ w (ksPlanarOrtho w) = 0 := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_two,
    ksPlanarOrtho_apply_zero, ksPlanarOrtho_apply_one]
  ring

/-- `w` is orthogonal to `ksPlanarOrtho w` on the left as well. -/
@[simp, grind =]
theorem real_inner_ksPlanarOrtho_left (w : EuclideanSpace ℝ (Fin 2)) :
    inner ℝ (ksPlanarOrtho w) w = 0 := by
  rw [real_inner_comm, real_inner_ksPlanarOrtho]

/-- Continuity of `ksPlanarOrtho` on `EuclideanSpace ℝ (Fin 2)`. -/
theorem continuous_ksPlanarOrtho : Continuous ksPlanarOrtho := by
  have hvec : Continuous (fun w : EuclideanSpace ℝ (Fin 2) ↦ ![-w 1, w 0]) := by
    refine continuous_pi fun i ↦ ?_
    fin_cases i
    · exact (PiLp.continuous_apply 2 _ 1).neg
    · exact PiLp.continuous_apply 2 _ 0
  exact (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp hvec

/-- Unit normalization of a Hilbert-space vector `x`, vanishing at `0`. -/
noncomputable def ksUnitDir {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (x : E) : E := by
  classical exact if x = 0 then 0 else ‖x‖⁻¹ • x

/-- Definitional formula for `ksUnitDir`. -/
theorem ksUnitDir_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (x : E) :
    ksUnitDir x = by classical exact if x = 0 then 0 else ‖x‖⁻¹ • x :=
  (rfl)

/-- At `0`, `ksUnitDir` vanishes. -/
@[simp, grind =]
theorem ksUnitDir_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    ksUnitDir (0 : E) = 0 := by
  classical simp [ksUnitDir_def]

/-- For nonzero `x`, `ksUnitDir x = ‖x‖⁻¹ • x`. -/
theorem ksUnitDir_of_ne_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x : E} (hx : x ≠ 0) : ksUnitDir x = ‖x‖⁻¹ • x := by
  classical simp [ksUnitDir_def, hx]

/-- Everywhere identity `ksUnitDir x = ‖x‖⁻¹ • x`, including at `x = 0` by `0⁻¹ = 0`. -/
theorem ksUnitDir_eq_inv_norm_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x : E) : ksUnitDir x = ‖x‖⁻¹ • x := by
  by_cases hx : x = 0
  · subst hx; simp
  · exact ksUnitDir_of_ne_zero hx

/-- Every nonzero vector normalizes to norm `1` under `ksUnitDir`. -/
theorem norm_ksUnitDir_of_ne_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x : E} (hx : x ≠ 0) : ‖ksUnitDir x‖ = 1 := by
  rw [ksUnitDir_of_ne_zero hx, norm_smul, norm_inv, norm_norm,
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]

/-- The norm of `ksUnitDir x` is at most `1` everywhere. -/
theorem norm_ksUnitDir_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (x : E) :
    ‖ksUnitDir x‖ ≤ 1 := by
  by_cases hx : x = 0
  · subst hx; simp
  · exact (norm_ksUnitDir_of_ne_zero hx).le

/-- Polar identity `‖x‖ • ksUnitDir x = x` for every `x`. -/
@[simp, grind =]
theorem norm_smul_ksUnitDir {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (x : E) :
    ‖x‖ • ksUnitDir x = x := by
  by_cases hx : x = 0
  · subst hx; simp
  · rw [ksUnitDir_of_ne_zero hx, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hx), one_smul]

/-- Strong measurability of `ksUnitDir ∘ f` in an arbitrary normed space `E`, without any
second-countability or measurability assumptions on `E`, proved via the continuous approximants
`(‖f ω‖ + (m + 1)⁻¹)⁻¹ • f ω` and `stronglyMeasurable_of_tendsto`. -/
theorem stronglyMeasurable_ksUnitDir {Ω E : Type*} {m : MeasurableSpace Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f : Ω → E} (hf : StronglyMeasurable[m] f) :
    StronglyMeasurable[m] (fun ω ↦ ksUnitDir (f ω)) := by
  let approx : ℕ → Ω → E := fun k ω ↦ (‖f ω‖ + ((k : ℝ) + 1)⁻¹)⁻¹ • f ω
  have happrox : ∀ k : ℕ, StronglyMeasurable[m] (approx k) := fun k ↦ by
    have hk : (0 : ℝ) < ((k : ℝ) + 1)⁻¹ := by positivity
    have hcont : Continuous fun v : E ↦ (‖v‖ + ((k : ℝ) + 1)⁻¹)⁻¹ • v :=
      Continuous.smul ((continuous_norm.add continuous_const).inv₀
        fun v ↦ (add_pos_of_nonneg_of_pos (norm_nonneg v) hk).ne') continuous_id
    exact hcont.comp_stronglyMeasurable hf
  refine stronglyMeasurable_of_tendsto atTop happrox (tendsto_pi_nhds.mpr fun ω ↦ ?_)
  by_cases hω : f ω = 0
  · simp only [approx, hω, smul_zero, ksUnitDir_zero]
    exact tendsto_const_nhds
  · rw [ksUnitDir_of_ne_zero hω]
    have hadd : Tendsto (fun k : ℕ ↦ ‖f ω‖ + ((k : ℝ) + 1)⁻¹) atTop (𝓝 (‖f ω‖ + 0)) :=
      (tendsto_const_nhds (x := ‖f ω‖)).add (by
        simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one] using
          tendsto_inv_atTop_zero.comp
            ((tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1)))
    rw [add_zero] at hadd
    exact (hadd.inv₀ (norm_ne_zero_iff.mpr hω)).smul tendsto_const_nhds

/-- Everywhere-unit normalization on `EuclideanSpace ℝ (Fin 2)`, defaulting to the first
standard basis vector `EuclideanSpace.single 0 1` at `0`. -/
noncomputable def ksPlanarUnit (w : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) := by
  classical exact if w = 0 then EuclideanSpace.single 0 (1 : ℝ) else ‖w‖⁻¹ • w

/-- Definitional formula for `ksPlanarUnit`. -/
theorem ksPlanarUnit_def (w : EuclideanSpace ℝ (Fin 2)) :
    ksPlanarUnit w =
      by classical exact if w = 0 then EuclideanSpace.single 0 (1 : ℝ) else ‖w‖⁻¹ • w :=
  (rfl)

/-- At `0`, `ksPlanarUnit` equals the first standard basis vector `EuclideanSpace.single 0 1`. -/
@[simp, grind =]
theorem ksPlanarUnit_zero : ksPlanarUnit 0 = EuclideanSpace.single 0 (1 : ℝ) := by
  classical simp [ksPlanarUnit_def]

/-- For nonzero planar vectors, `ksPlanarUnit w = ‖w‖⁻¹ • w`. -/
theorem ksPlanarUnit_of_ne_zero {w : EuclideanSpace ℝ (Fin 2)} (hw : w ≠ 0) :
    ksPlanarUnit w = ‖w‖⁻¹ • w := by
  classical simp [ksPlanarUnit_def, hw]

/-- `ksPlanarUnit w` has norm `1` everywhere, including at `w = 0`. -/
@[simp, grind =]
theorem norm_ksPlanarUnit (w : EuclideanSpace ℝ (Fin 2)) : ‖ksPlanarUnit w‖ = 1 := by
  by_cases hw : w = 0
  · subst hw
    rw [ksPlanarUnit_zero, PiLp.norm_single, norm_one]
  · rw [ksPlanarUnit_of_ne_zero hw, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw)]

/-- Everywhere polar decomposition `‖w‖ • ksPlanarUnit w = w`. -/
@[simp, grind =]
theorem norm_smul_ksPlanarUnit (w : EuclideanSpace ℝ (Fin 2)) : ‖w‖ • ksPlanarUnit w = w := by
  by_cases hw : w = 0
  · subst hw; simp
  · rw [ksPlanarUnit_of_ne_zero hw, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hw),
      one_smul]

/-- Strong measurability of `ksPlanarUnit ∘ g` with respect to an arbitrary σ-algebra `m`. -/
theorem stronglyMeasurable_ksPlanarUnit {Ω : Type*} {m : MeasurableSpace Ω}
    {g : Ω → EuclideanSpace ℝ (Fin 2)} (hg : StronglyMeasurable[m] g) :
    StronglyMeasurable[m] (fun ω ↦ ksPlanarUnit (g ω)) := by
  have hzero : MeasurableSet[m] {ω | g ω = 0} := hg.measurableSet_eq_fun stronglyMeasurable_const
  have heq : (fun ω ↦ ksPlanarUnit (g ω)) =
      fun ω ↦ if g ω = 0 then EuclideanSpace.single 0 (1 : ℝ) else ksUnitDir (g ω) := by
    ext ω
    by_cases hω : g ω = 0 <;> simp [hω, ksPlanarUnit_of_ne_zero, ksUnitDir_of_ne_zero]
  rw [heq]
  exact StronglyMeasurable.ite hzero stronglyMeasurable_const (stronglyMeasurable_ksUnitDir hg)

end Geometry

/-! ### Kallenberg–Sztencel planar reduction process, norm preservation, and martingale theorem -/

section KallenbergSztencelProcess

/-- Recursive Kallenberg–Sztencel planar reduction of a Hilbert-space process `M` over horizon
`n`, defined on `Ω × (Fin n → Bool)` and frozen after time `n`. -/
noncomputable def ksMartingale {Ω E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (M : ℕ → Ω → E) (n : ℕ) : ℕ → (Ω × (Fin n → Bool)) → EuclideanSpace ℝ (Fin 2)
  | 0 => fun p ↦ ‖M 0 p.1‖ • EuclideanSpace.single 0 (1 : ℝ)
  | k + 1 => fun p ↦
    if hk : k < n then
      let prev := ksMartingale M n k p
      let u := ksUnitDir (M k p.1)
      let dx := M (k + 1) p.1 - M k p.1
      let par := inner ℝ dx u
      let perpNorm := ‖dx - par • u‖
      let w := ksPlanarUnit prev
      let rad := if p.2 ⟨k, hk⟩ then (1 : ℝ) else -1
      prev + par • w + (rad * perpNorm) • ksPlanarOrtho w
    else ksMartingale M n k p

/-- Initial value of `ksMartingale` at time `0`. -/
@[simp, grind =]
theorem ksMartingale_zero {Ω E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (M : ℕ → Ω → E) (n : ℕ) (p : Ω × (Fin n → Bool)) :
    ksMartingale M n 0 p = ‖M 0 p.1‖ • EuclideanSpace.single 0 (1 : ℝ) :=
  (rfl)

/-- General recursive step equation for `ksMartingale`. -/
theorem ksMartingale_succ {Ω E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (M : ℕ → Ω → E) (n k : ℕ) (p : Ω × (Fin n → Bool)) :
    ksMartingale M n (k + 1) p =
      if hk : k < n then
        let prev := ksMartingale M n k p
        let u := ksUnitDir (M k p.1)
        let dx := M (k + 1) p.1 - M k p.1
        let par := inner ℝ dx u
        let perpNorm := ‖dx - par • u‖
        let w := ksPlanarUnit prev
        let rad := if p.2 ⟨k, hk⟩ then (1 : ℝ) else -1
        prev + par • w + (rad * perpNorm) • ksPlanarOrtho w
      else ksMartingale M n k p :=
  (rfl)

/-- Active recursive step for `ksMartingale` when `k < n`. -/
theorem ksMartingale_succ_of_lt {Ω E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (M : ℕ → Ω → E) {n k : ℕ} (hk : k < n) (p : Ω × (Fin n → Bool)) :
    ksMartingale M n (k + 1) p =
      let prev := ksMartingale M n k p
      let u := ksUnitDir (M k p.1)
      let dx := M (k + 1) p.1 - M k p.1
      let par := inner ℝ dx u
      let perpNorm := ‖dx - par • u‖
      let w := ksPlanarUnit prev
      let rad := if p.2 ⟨k, hk⟩ then (1 : ℝ) else -1
      prev + par • w + (rad * perpNorm) • ksPlanarOrtho w := by
  rw [ksMartingale_succ, dite_eq_left_of_eq_true (eq_true hk)]

/-- After horizon `n`, `ksMartingale` remains constant in time. -/
@[simp, grind =]
theorem ksMartingale_succ_of_le {Ω E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (M : ℕ → Ω → E) {n k : ℕ} (hk : n ≤ k) (p : Ω × (Fin n → Bool)) :
    ksMartingale M n (k + 1) p = ksMartingale M n k p := by
  rw [ksMartingale_succ, dite_eq_right_of_eq_false (eq_false (not_lt.mpr hk))]

/-- For all `k ≥ n`, `ksMartingale M n k = ksMartingale M n n`. -/
theorem ksMartingale_eq_of_le {Ω E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (M : ℕ → Ω → E) {n k : ℕ} (hk : n ≤ k) :
    ksMartingale M n k = ksMartingale M n n := by
  induction k, hk using Nat.le_induction with
  | base => rfl
  | succ m hm ih => ext p i; rw [ksMartingale_succ_of_le M hm, ih]

/-- If `M 0 p.1 = 0`, then `ksMartingale M n 0 p = 0`. -/
theorem ksMartingale_zero_eq_zero {Ω E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {M : ℕ → Ω → E} {n : ℕ} {p : Ω × (Fin n → Bool)} (h0 : M 0 p.1 = 0) :
    ksMartingale M n 0 p = 0 := by
  simp [h0]

private lemma norm_sq_add_ksPlanarOrtho (w : EuclideanSpace ℝ (Fin 2)) (a b : ℝ) :
    ‖a • w + b • ksPlanarOrtho w‖ ^ 2 = a ^ 2 * ‖w‖ ^ 2 + b ^ 2 * ‖w‖ ^ 2 := by
  simp only [norm_add_sq_real, norm_smul, norm_ksPlanarOrtho, real_inner_smul_left,
    real_inner_smul_right, real_inner_ksPlanarOrtho, mul_zero, add_zero, Real.norm_eq_abs,
    mul_pow, sq_abs]

private lemma norm_sq_ksUnitDir_decomp {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (x dx : E) :
    ‖dx‖ ^ 2 = (inner ℝ dx (ksUnitDir x)) ^ 2 +
      ‖dx - inner ℝ dx (ksUnitDir x) • ksUnitDir x‖ ^ 2 := by
  by_cases hx : x = 0
  · subst hx; simp
  · set u := ksUnitDir x; set par := inner ℝ dx u; set perp := dx - par • u
    have hu : ‖u‖ = 1 := norm_ksUnitDir_of_ne_zero hx
    have hinner : inner ℝ u perp = 0 := by
      simp only [perp, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, hu,
        one_pow, mul_one]
      rw [real_inner_comm]; exact sub_self par
    conv_lhs => rw [show dx = par • u + perp by simp [perp]]
    rw [norm_add_sq_real, norm_smul, hu, Real.norm_eq_abs, mul_one, sq_abs,
      real_inner_smul_left, hinner, mul_zero, mul_zero, add_zero]

private lemma norm_ksStep_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x y : E) (prev : EuclideanSpace ℝ (Fin 2)) (hprev_norm : ‖prev‖ = ‖x‖)
    {s : ℝ} (hs : s ^ 2 = 1) :
    let u := ksUnitDir x
    let dx := y - x
    let par := inner ℝ dx u
    let w := ksPlanarUnit prev
    ‖prev + par • w + (s * ‖dx - par • u‖) • ksPlanarOrtho w‖ = ‖y‖ := by
  intro u dx par w
  have hprev_eq : prev = ‖x‖ • w := hprev_norm ▸ (norm_smul_ksPlanarUnit prev).symm
  have hw_norm : ‖w‖ = 1 := norm_ksPlanarUnit prev
  have hdecomp : ‖x + dx‖ ^ 2 = (‖x‖ + par) ^ 2 + ‖dx - par • u‖ ^ 2 := by
    by_cases hx : x = 0
    · subst hx; simp [u, par]
    · set perp := dx - par • u
      have hu : ‖u‖ = 1 := norm_ksUnitDir_of_ne_zero hx
      have hinner : inner ℝ u perp = 0 := by
        simp only [perp, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, hu,
          one_pow, mul_one]
        rw [real_inner_comm]; exact sub_self par
      rw [show x + dx = (‖x‖ + par) • u + perp by
        dsimp only [par, perp]
        rw [add_smul, show ‖x‖ • u = x from norm_smul_ksUnitDir x, add_assoc, add_sub_cancel]
        simp [dx],
        norm_add_sq_real, norm_smul, hu, Real.norm_eq_abs, mul_one, sq_abs,
        real_inner_smul_left, hinner, mul_zero, mul_zero, add_zero]
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  calc
    ‖prev + par • w + (s * ‖dx - par • u‖) • ksPlanarOrtho w‖ ^ 2
        = ‖(‖x‖ + par) • w + (s * ‖dx - par • u‖) • ksPlanarOrtho w‖ ^ 2 := by
      rw [hprev_eq, add_smul]
    _ = (‖x‖ + par) ^ 2 * ‖w‖ ^ 2 + (s * ‖dx - par • u‖) ^ 2 * ‖w‖ ^ 2 :=
      norm_sq_add_ksPlanarOrtho w _ _
    _ = (‖x‖ + par) ^ 2 + ‖dx - par • u‖ ^ 2 := by
      rw [hw_norm, one_pow, mul_one, mul_one, mul_pow, hs, one_mul]
    _ = ‖x + dx‖ ^ 2 := hdecomp.symm
    _ = ‖y‖ ^ 2 := by simp [dx]

/-- **Pathwise norm preservation**: for every `k ≤ n` and every sample `p`,
`‖ksMartingale M n k p‖ = ‖M k p.1‖`. -/
theorem norm_ksMartingale_eq {Ω E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (M : ℕ → Ω → E) {n k : ℕ} (hk : k ≤ n) (p : Ω × (Fin n → Bool)) :
    ‖ksMartingale M n k p‖ = ‖M k p.1‖ := by
  induction k with
  | zero =>
    rw [ksMartingale_zero, norm_smul, PiLp.norm_single, norm_one, mul_one, Real.norm_eq_abs,
      abs_of_nonneg (norm_nonneg _)]
  | succ k ih =>
    have hlt : k < n := hk
    rw [ksMartingale_succ_of_lt M hlt]
    exact norm_ksStep_eq (M k p.1) (M (k + 1) p.1) (ksMartingale M n k p)
      (ih (Nat.le_of_lt hlt)) (by split_ifs <;> norm_num)

/-- **Pathwise increment-norm preservation**: for every `k < n` and every sample `p`,
`‖ksMartingale M n (k + 1) p - ksMartingale M n k p‖ = ‖M (k + 1) p.1 - M k p.1‖`. -/
theorem norm_ksMartingale_sub_eq {Ω E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (M : ℕ → Ω → E) {n k : ℕ} (hk : k < n) (p : Ω × (Fin n → Bool)) :
    ‖ksMartingale M n (k + 1) p - ksMartingale M n k p‖ = ‖M (k + 1) p.1 - M k p.1‖ := by
  rw [ksMartingale_succ_of_lt M hk]
  dsimp only
  set prev := ksMartingale M n k p; set w := ksPlanarUnit prev
  set u := ksUnitDir (M k p.1); set dx := M (k + 1) p.1 - M k p.1
  set par := inner ℝ dx u; set perpNorm := ‖dx - par • u‖
  set rad : ℝ := if p.2 ⟨k, hk⟩ then 1 else -1
  have hw_norm : ‖w‖ = 1 := norm_ksPlanarUnit prev
  have hrad_sq : rad ^ 2 = 1 := by dsimp only [rad]; split_ifs <;> norm_num
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  calc
    ‖prev + par • w + (rad * perpNorm) • ksPlanarOrtho w - prev‖ ^ 2
        = ‖par • w + (rad * perpNorm) • ksPlanarOrtho w‖ ^ 2 := by
      rw [add_assoc, add_sub_cancel_left]
    _ = par ^ 2 * ‖w‖ ^ 2 + (rad * perpNorm) ^ 2 * ‖w‖ ^ 2 := norm_sq_add_ksPlanarOrtho w _ _
    _ = par ^ 2 + perpNorm ^ 2 := by
      rw [hw_norm, one_pow, mul_one, mul_one, mul_pow, hrad_sq, one_mul]
    _ = ‖dx‖ ^ 2 := (norm_sq_ksUnitDir_decomp (M k p.1) dx).symm

/-- If `M` is strongly adapted to `ℱ`, then `ksMartingale M n` is strongly adapted to
`ksProdFiltration ℱ n`. -/
theorem stronglyAdapted_ksMartingale {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ℱ : Filtration ℕ mΩ} {M : ℕ → Ω → E} (hM : StronglyAdapted ℱ M) (n : ℕ) :
    StronglyAdapted (ksProdFiltration ℱ n) (ksMartingale M n) := by
  intro k
  induction k with
  | zero =>
    have hfst : Measurable[ksProdFiltration ℱ n 0, ℱ 0]
        (Prod.fst : Ω × (Fin n → Bool) → Ω) :=
      @measurable_fst _ _ (ℱ 0) (ksCoinFiltration n 0)
    rw [show ksMartingale M n 0 =
        fun p : Ω × (Fin n → Bool) ↦ ‖M 0 p.1‖ • EuclideanSpace.single 0 (1 : ℝ) from by
      ext p i; simp]
    exact ((hM 0).norm.comp_measurable hfst).smul_const (EuclideanSpace.single 0 (1 : ℝ))
  | succ k ih =>
    by_cases hk : k < n
    · have ih' := ih.mono ((ksProdFiltration ℱ n).mono k.le_succ)
      have hfst : Measurable[ksProdFiltration ℱ n (k + 1), ℱ (k + 1)]
          (Prod.fst : Ω × (Fin n → Bool) → Ω) :=
        @measurable_fst _ _ (ℱ (k + 1)) (ksCoinFiltration n (k + 1))
      have hsnd : Measurable[ksProdFiltration ℱ n (k + 1), ksCoinFiltration n (k + 1)]
          (Prod.snd : Ω × (Fin n → Bool) → Fin n → Bool) :=
        @measurable_snd _ _ (ℱ (k + 1)) (ksCoinFiltration n (k + 1))
      have hMk1 := (hM (k + 1)).comp_measurable hfst
      have hMk := ((hM k).mono (ℱ.mono k.le_succ)).comp_measurable hfst
      have hu := stronglyMeasurable_ksUnitDir hMk
      have hdx := hMk1.sub hMk
      have hpar := hdx.inner (𝕜 := ℝ) hu
      have hw := stronglyMeasurable_ksPlanarUnit ih'
      have hrad : StronglyMeasurable[ksProdFiltration ℱ n (k + 1)]
          (fun p : Ω × (Fin n → Bool) ↦ if p.2 ⟨k, hk⟩ then (1 : ℝ) else -1) :=
        StronglyMeasurable.ite (((measurable_eval_ksCoinFiltration n (k + 1)
          (Nat.lt_succ_self k)).comp hsnd) (measurableSet_singleton true))
          stronglyMeasurable_const stronglyMeasurable_const
      rw [show ksMartingale M n (k + 1) = fun p ↦
          ksMartingale M n k p +
            (inner ℝ (M (k + 1) p.1 - M k p.1) (ksUnitDir (M k p.1))) •
              ksPlanarUnit (ksMartingale M n k p) +
            ((if p.2 ⟨k, hk⟩ then (1 : ℝ) else -1) *
              ‖(M (k + 1) p.1 - M k p.1) -
                inner ℝ (M (k + 1) p.1 - M k p.1) (ksUnitDir (M k p.1)) •
                  ksUnitDir (M k p.1)‖) •
              ksPlanarOrtho (ksPlanarUnit (ksMartingale M n k p)) from by
        ext p i; rw [ksMartingale_succ_of_lt M hk]]
      exact (ih'.add (hpar.smul hw)).add
        ((hrad.mul (hdx.sub (hpar.smul hu)).norm).smul
          (continuous_ksPlanarOrtho.comp_stronglyMeasurable hw))
    · rw [show ksMartingale M n (k + 1) = ksMartingale M n k from by
        ext p i; rw [ksMartingale_succ_of_le M (Nat.le_of_not_lt hk)]]
      exact ih.mono ((ksProdFiltration ℱ n).mono k.le_succ)

/-- Every marginal of `ksMartingale M n` is integrable under `P.prod (ksCoinMeasure n)`. -/
theorem integrable_ksMartingale {Ω E : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ℱ : Filtration ℕ mΩ} {M : ℕ → Ω → E}
    (hM_adp : StronglyAdapted ℱ M) (hM_int : ∀ k, Integrable (M k) P) (n k : ℕ) :
    Integrable (ksMartingale M n k) (P.prod (ksCoinMeasure n)) := by
  have hsm := (stronglyAdapted_ksMartingale hM_adp n).stronglyMeasurable (i := k)
  rcases le_or_gt k n with hkn | hnk
  · refine ((hM_int k).norm.comp_fst (ksCoinMeasure n)).mono' hsm.aestronglyMeasurable
      (.of_forall fun p ↦ ?_)
    rw [norm_ksMartingale_eq M hkn p]
  · rw [ksMartingale_eq_of_le M hnk.le]
    have hsm_n := (stronglyAdapted_ksMartingale hM_adp n).stronglyMeasurable (i := n)
    refine ((hM_int n).norm.comp_fst (ksCoinMeasure n)).mono' hsm_n.aestronglyMeasurable
      (.of_forall fun p ↦ ?_)
    rw [norm_ksMartingale_eq M le_rfl p]

private lemma condExp_inner_ksUnitDir_sub_eq_zero {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {ℱ : Filtration ℕ mΩ} {M : ℕ → Ω → E} (hM : Martingale M ℱ P) (k : ℕ) :
    P[fun ω ↦ inner ℝ (M (k + 1) ω - M k ω) (ksUnitDir (M k ω)) | ℱ k] =ᵐ[P] 0 := by
  let u : Ω → E := fun ω ↦ ksUnitDir (M k ω)
  let dx : Ω → E := fun ω ↦ M (k + 1) ω - M k ω
  have hu_sm : StronglyMeasurable[ℱ k] u := stronglyMeasurable_ksUnitDir (hM.stronglyMeasurable k)
  have hdx_int : Integrable dx P := (hM.integrable (k + 1)).sub (hM.integrable k)
  have hdx_sm : StronglyMeasurable dx :=
    (hM.stronglyAdapted.stronglyMeasurable (i := k + 1)).sub hM.stronglyAdapted.stronglyMeasurable
  have hpar_int : Integrable (fun ω ↦ (innerSL ℝ) (u ω) (dx ω)) P := by
    refine hdx_int.norm.mono' ((hu_sm.mono (ℱ.le k)).inner (𝕜 := ℝ) hdx_sm).aestronglyMeasurable
      (.of_forall fun ω ↦ ?_)
    change |inner ℝ (u ω) (dx ω)| ≤ ‖dx ω‖
    calc
      |inner ℝ (u ω) (dx ω)| ≤ ‖u ω‖ * ‖dx ω‖ := abs_real_inner_le_norm _ _
      _ ≤ 1 * ‖dx ω‖ := mul_le_mul_of_nonneg_right (norm_ksUnitDir_le _) (norm_nonneg _)
      _ = ‖dx ω‖ := one_mul _
  have hpull := condExp_bilin_of_stronglyMeasurable_left (innerSL ℝ) hu_sm hpar_int hdx_int
  have hcond_dx : P[dx | ℱ k] =ᵐ[P] 0 := by
    refine (condExp_sub (hM.integrable (k + 1)) (hM.integrable k) (ℱ k)).trans ?_
    filter_upwards [hM.condExp_ae_eq (Nat.le_succ k),
      (condExp_of_stronglyMeasurable (ℱ.le k) (hM.stronglyMeasurable k)
        (hM.integrable k)).eventuallyEq] with ω h1 h2
    simp only [Pi.sub_apply, Pi.zero_apply, h1, h2, sub_self]
  rw [show (fun ω ↦ inner ℝ (M (k + 1) ω - M k ω) (ksUnitDir (M k ω))) =
      fun ω ↦ (innerSL ℝ) (u ω) (dx ω) from funext fun ω ↦ real_inner_comm _ _]
  filter_upwards [hpull, hcond_dx] with ω hp hz
  change P[fun ω ↦ (innerSL ℝ) (u ω) (dx ω) | ℱ k] ω = 0
  rw [hp, hz, Pi.zero_apply, innerSL_apply_apply, inner_zero_right]

private lemma setIntegral_ksMartingale_par_eq_zero {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {ℱ : Filtration ℕ mΩ} {M : ℕ → Ω → E} (hM : Martingale M ℱ P)
    (n k : ℕ) {A : Set (Ω × (Fin n → Bool))} (hA : MeasurableSet[ksProdFiltration ℱ n k] A) :
    ∫ p in A,
      (inner ℝ (M (k + 1) p.1 - M k p.1) (ksUnitDir (M k p.1))) •
        ksPlanarUnit (ksMartingale M n k p) ∂(P.prod (ksCoinMeasure n)) = 0 := by
  let par : Ω → ℝ := fun ω ↦ inner ℝ (M (k + 1) ω - M k ω) (ksUnitDir (M k ω))
  let w : Ω × (Fin n → Bool) → EuclideanSpace ℝ (Fin 2) :=
    fun p ↦ ksPlanarUnit (ksMartingale M n k p)
  have hw_sm : StronglyMeasurable[ksProdFiltration ℱ n k] w :=
    stronglyMeasurable_ksPlanarUnit ((stronglyAdapted_ksMartingale hM.stronglyAdapted n) k)
  have hdx_int : Integrable (fun ω ↦ M (k + 1) ω - M k ω) P :=
    (hM.integrable (k + 1)).sub (hM.integrable k)
  have hpar_sm : StronglyMeasurable[ℱ (k + 1)] par :=
    ((hM.stronglyMeasurable (k + 1)).sub
      ((hM.stronglyMeasurable k).mono (ℱ.mono k.le_succ))).inner (𝕜 := ℝ)
      (stronglyMeasurable_ksUnitDir ((hM.stronglyMeasurable k).mono (ℱ.mono k.le_succ)))
  have hpar_int : Integrable par P := by
    refine hdx_int.norm.mono' (hpar_sm.mono (ℱ.le (k + 1))).aestronglyMeasurable
      (.of_forall fun ω ↦ ?_)
    calc
      ‖par ω‖ = |inner ℝ (M (k + 1) ω - M k ω) (ksUnitDir (M k ω))| := Real.norm_eq_abs _
      _ ≤ ‖M (k + 1) ω - M k ω‖ * ‖ksUnitDir (M k ω)‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖M (k + 1) ω - M k ω‖ * 1 :=
        mul_le_mul_of_nonneg_left (norm_ksUnitDir_le _) (norm_nonneg _)
      _ = ‖M (k + 1) ω - M k ω‖ := mul_one _
  have hind_sm : StronglyMeasurable (A.indicator fun p ↦ par p.1 • w p) :=
    (((hpar_sm.mono (ℱ.le (k + 1))).comp_measurable measurable_fst).smul
      (hw_sm.mono ((ksProdFiltration ℱ n).le k))).indicator ((ksProdFiltration ℱ n).le k A hA)
  have hind_int : Integrable (A.indicator fun p ↦ par p.1 • w p) (P.prod (ksCoinMeasure n)) := by
    refine (hpar_int.norm.comp_fst (ksCoinMeasure n)).mono' hind_sm.aestronglyMeasurable
      (.of_forall fun p ↦ ?_)
    by_cases hp : p ∈ A
    · rw [Set.indicator_of_mem hp, norm_smul, show ‖w p‖ = 1 from norm_ksPlanarUnit _, mul_one]
    · simp [hp]
  rw [← integral_indicator ((ksProdFiltration ℱ n).le k A hA), integral_prod_symm _ hind_int]
  refine integral_eq_zero_of_ae (.of_forall fun σ ↦ ?_)
  let v : Ω → EuclideanSpace ℝ (Fin 2) := fun ω ↦ (A.indicator w) (ω, σ)
  have hv_sm : StronglyMeasurable[ℱ k] v :=
    (hw_sm.indicator hA).comp_measurable
      (@measurable_prodMk_right Ω (Fin n → Bool) (ℱ k) (ksCoinFiltration n k) σ)
  have hv_int : Integrable (fun ω ↦ par ω • v ω) P := by
    refine hpar_int.norm.mono'
      ((hpar_sm.mono (ℱ.le (k + 1))).smul (hv_sm.mono (ℱ.le k))).aestronglyMeasurable
      (.of_forall fun ω ↦ ?_)
    have hv_le : ‖v ω‖ ≤ 1 := by
      by_cases hmem : (ω, σ) ∈ A
      · simp [v, hmem, show ‖w (ω, σ)‖ = 1 from norm_ksPlanarUnit _]
      · simp [v, hmem]
    calc
      ‖par ω • v ω‖ = ‖par ω‖ * ‖v ω‖ := norm_smul _ _
      _ ≤ ‖par ω‖ * 1 := mul_le_mul_of_nonneg_left hv_le (norm_nonneg _)
      _ = ‖par ω‖ := mul_one _
  have hce : P[fun ω ↦ par ω • v ω | ℱ k] =ᵐ[P] 0 := by
    have hpull := condExp_smul_of_aestronglyMeasurable_right hpar_int hv_int
      hv_sm.aestronglyMeasurable
    filter_upwards [hpull, condExp_inner_ksUnitDir_sub_eq_zero hM k] with ω hp hpar0
    have hp' : P[par • v | ℱ k] ω = P[par | ℱ k] ω • v ω := hp
    change P[par • v | ℱ k] ω = 0
    rw [hp', hpar0, Pi.zero_apply, zero_smul]
  have heq_slice : (fun ω ↦ A.indicator (fun p ↦ par p.1 • w p) (ω, σ)) =
      fun ω ↦ par ω • v ω := by
    ext ω; by_cases hmem : (ω, σ) ∈ A <;> simp [v, hmem]
  change ∫ ω, A.indicator (fun p ↦ par p.1 • w p) (ω, σ) ∂P = 0
  rw [heq_slice, ← integral_condExp (ℱ.le k)]
  exact integral_eq_zero_of_ae hce

private lemma setIntegral_ksMartingale_orth_eq_zero {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ℱ : Filtration ℕ mΩ} {M : ℕ → Ω → E} (hM : StronglyAdapted ℱ M)
    (hM_int : ∀ k, Integrable (M k) P) (n : ℕ) {k : ℕ} (hk : k < n)
    {A : Set (Ω × (Fin n → Bool))} (hA : MeasurableSet[ksProdFiltration ℱ n k] A) :
    ∫ p in A,
      ((if p.2 ⟨k, hk⟩ then (1 : ℝ) else -1) *
        ‖(M (k + 1) p.1 - M k p.1) -
          inner ℝ (M (k + 1) p.1 - M k p.1) (ksUnitDir (M k p.1)) •
            ksUnitDir (M k p.1)‖) •
        ksPlanarOrtho (ksPlanarUnit (ksMartingale M n k p)) ∂(P.prod (ksCoinMeasure n)) = 0 := by
  classical
  let u : Ω → E := fun ω ↦ ksUnitDir (M k ω)
  let dx : Ω → E := fun ω ↦ M (k + 1) ω - M k ω
  let perpNorm : Ω → ℝ := fun ω ↦ ‖dx ω - inner ℝ (dx ω) (u ω) • u ω‖
  let w : Ω × (Fin n → Bool) → EuclideanSpace ℝ (Fin 2) :=
    fun p ↦ ksPlanarUnit (ksMartingale M n k p)
  let i₀ : Fin n := ⟨k, hk⟩
  let T : Ω × (Fin n → Bool) → EuclideanSpace ℝ (Fin 2) := fun p ↦
    ((if p.2 i₀ then (1 : ℝ) else -1) * perpNorm p.1) • ksPlanarOrtho (w p)
  have hw_sm : StronglyMeasurable[ksProdFiltration ℱ n k] w :=
    stronglyMeasurable_ksPlanarUnit ((stronglyAdapted_ksMartingale hM n) k)
  have hdx_sm : StronglyMeasurable dx :=
    (hM.stronglyMeasurable (i := k + 1)).sub hM.stronglyMeasurable
  have hu_sm : StronglyMeasurable u := stronglyMeasurable_ksUnitDir hM.stronglyMeasurable
  have hperp_sm : StronglyMeasurable perpNorm :=
    (hdx_sm.sub ((hdx_sm.inner (𝕜 := ℝ) hu_sm).smul hu_sm)).norm
  have hperp_int : Integrable perpNorm P := by
    refine ((hM_int (k + 1)).sub (hM_int k)).norm.mono' hperp_sm.aestronglyMeasurable
      (.of_forall fun ω ↦ ?_)
    have hsq : perpNorm ω ^ 2 ≤ ‖dx ω‖ ^ 2 := by
      dsimp only [perpNorm]
      linarith [norm_sq_ksUnitDir_decomp (M k ω) (dx ω), sq_nonneg (inner ℝ (dx ω) (u ω))]
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  have hT_sm : StronglyMeasurable T := by
    have hset_i₀ : MeasurableSet {p : Ω × (Fin n → Bool) | p.2 i₀ = true} := by
      change MeasurableSet ((fun p : Ω × (Fin n → Bool) ↦ p.2 i₀) ⁻¹' {true})
      exact ((measurable_pi_apply (X := fun _ : Fin n ↦ Bool) i₀).comp measurable_snd)
        (measurableSet_singleton true)
    have hrad_sm : StronglyMeasurable fun p : Ω × (Fin n → Bool) ↦
        if p.2 i₀ then (1 : ℝ) else -1 :=
      StronglyMeasurable.ite hset_i₀ stronglyMeasurable_const stronglyMeasurable_const
    exact ((hrad_sm.mul (hperp_sm.comp_measurable measurable_fst)).smul
      (continuous_ksPlanarOrtho.comp_stronglyMeasurable
        (hw_sm.mono ((ksProdFiltration ℱ n).le k))))
  have hT_int : Integrable (A.indicator T) (P.prod (ksCoinMeasure n)) := by
    refine (hperp_int.comp_fst (ksCoinMeasure n)).mono'
      (hT_sm.indicator ((ksProdFiltration ℱ n).le k A hA)).aestronglyMeasurable
      (.of_forall fun p ↦ ?_)
    by_cases hp : p ∈ A
    · have hrad_abs : |if p.2 i₀ then (1 : ℝ) else -1| = 1 := by split_ifs <;> norm_num
      rw [Set.indicator_of_mem hp]
      dsimp only [T]
      rw [norm_smul, norm_ksPlanarOrtho, show ‖w p‖ = 1 from norm_ksPlanarUnit _, mul_one,
        Real.norm_eq_abs, abs_mul, hrad_abs, one_mul, abs_of_nonneg (norm_nonneg _)]
    · rw [Set.indicator_of_notMem hp, norm_zero]
      exact norm_nonneg _
  rw [← integral_indicator ((ksProdFiltration ℱ n).le k A hA), integral_prod _ hT_int]
  refine integral_eq_zero_of_ae (.of_forall fun ω ↦ ?_)
  change ∫ σ, A.indicator T (ω, σ) ∂(ksCoinMeasure n) = 0
  let g : (Fin n → Bool) → EuclideanSpace ℝ (Fin 2) := fun σ ↦
    (if (ω, σ) ∈ A then perpNorm ω else 0) • ksPlanarOrtho (w (ω, σ))
  have hg_inv : ∀ σ τ : Fin n → Bool, (∀ j : Fin n, (j : ℕ) < k → σ j = τ j) → g σ = g τ := by
    intro σ τ hst
    have hA_slice : MeasurableSet[ksCoinFiltration n k] (Prod.mk ω ⁻¹' A) :=
      (@measurable_prodMk_left Ω (Fin n → Bool) (ℱ k) (ksCoinFiltration n k) ω) hA
    have hw_slice : StronglyMeasurable[ksCoinFiltration n k] (fun σ' ↦ w (ω, σ')) :=
      hw_sm.comp_measurable
        (@measurable_prodMk_left Ω (Fin n → Bool) (ℱ k) (ksCoinFiltration n k) ω)
    have hmem : (ω, σ) ∈ A ↔ (ω, τ) ∈ A :=
      mem_iff_of_measurableSet_ksCoinFiltration hA_slice hst
    simp only [g, hmem, eq_of_stronglyMeasurable_ksCoinFiltration hw_slice hst]
  have hind_eq : ∀ σ, A.indicator T (ω, σ) = (if σ i₀ then (1 : ℝ) else -1) • g σ := fun σ ↦ by
    by_cases hmem : (ω, σ) ∈ A
    · simp [T, g, hmem]
    · simp [T, g, hmem]
  let μCoin : Measure Bool :=
    ProbabilityTheory.bernoulliMeasure true false ⟨1 / 2, by constructor <;> norm_num⟩
  let e := MeasurableEquiv.piSplitAt i₀ (fun _ : Fin n ↦ Bool)
  have hmp : MeasurePreserving e (ksCoinMeasure n)
      (μCoin.prod (Measure.pi fun _ : {j : Fin n // j ≠ i₀} ↦ μCoin)) := by
    rw [ksCoinMeasure_def]
    exact TauCeti.measurePreserving_piSplitAt (fun _ : Fin n ↦ μCoin) i₀
  rw [← (hmp.symm e).integral_comp']
  have hslice_int : Integrable (fun q ↦ A.indicator T (ω, e.symm q))
      (μCoin.prod (Measure.pi fun _ : {j : Fin n // j ≠ i₀} ↦ μCoin)) := by
    have hsm_q : StronglyMeasurable (fun q ↦ A.indicator T (ω, e.symm q)) :=
      ((hT_sm.indicator ((ksProdFiltration ℱ n).le k A hA)).comp_measurable
        measurable_prodMk_left).comp_measurable e.symm.measurable
    refine (integrable_const (perpNorm ω)).mono' hsm_q.aestronglyMeasurable
      (.of_forall fun q ↦ ?_)
    rw [hind_eq (e.symm q), norm_smul, norm_smul, norm_ksPlanarOrtho,
      show ‖w (ω, e.symm q)‖ = 1 from norm_ksPlanarUnit _, mul_one]
    have hrad_abs : ‖if e.symm q i₀ then (1 : ℝ) else -1‖ = 1 := by
      rw [Real.norm_eq_abs]; split_ifs <;> norm_num
    rw [hrad_abs, one_mul]
    split_ifs
    · rw [Real.norm_of_nonneg (norm_nonneg _)]
    · rw [norm_zero]; exact norm_nonneg _
  rw [integral_prod_symm _ hslice_int]
  refine integral_eq_zero_of_ae (.of_forall fun τ ↦ ?_)
  change ∫ b, A.indicator T (ω, e.symm (b, τ)) ∂μCoin = 0
  have he_symm : ∀ q, e.symm q = (Equiv.piSplitAt i₀ (fun _ : Fin n ↦ Bool)).symm q := fun q ↦ by
    change e.toEquiv.symm q = _
    rw [MeasurableEquiv.piSplitAt_toEquiv]
  have hcoord_eq : ∀ b : Bool, (e.symm (b, τ)) i₀ = b := fun b ↦ by
    rw [he_symm]; simp
  have hg_const : ∀ b : Bool, g (e.symm (b, τ)) = g (e.symm (true, τ)) := fun b ↦ by
    refine hg_inv _ _ fun j hj ↦ ?_
    have hjne : j ≠ i₀ := fun h ↦ by have : (j : ℕ) = k := congrArg Fin.val h; omega
    rw [he_symm, he_symm]
    simp [Equiv.piSplitAt_symm_apply, hjne]
  have hfun : (fun b : Bool ↦ A.indicator T (ω, e.symm (b, τ))) =
      fun b ↦ (if b then (1 : ℝ) else -1) • g (e.symm (true, τ)) := by
    ext b; rw [hind_eq, hcoord_eq, hg_const]
  rw [hfun, ProbabilityTheory.integral_bernoulliMeasure]
  simp only [one_div]
  norm_num

/-- **Kallenberg–Sztencel martingale theorem**: if `M` is a martingale with respect to `ℱ` on a
probability space `(Ω, P)`, then `ksMartingale M n` is a planar martingale with respect to
`ksProdFiltration ℱ n` on `(Ω × (Fin n → Bool), P.prod (ksCoinMeasure n))`. -/
theorem martingale_ksMartingale {Ω E : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {ℱ : Filtration ℕ mΩ} {M : ℕ → Ω → E} (hM : Martingale M ℱ P) (n : ℕ) :
    Martingale (ksMartingale M n) (ksProdFiltration ℱ n) (P.prod (ksCoinMeasure n)) := by
  have hadp := stronglyAdapted_ksMartingale hM.stronglyAdapted n
  have hint := integrable_ksMartingale hM.stronglyAdapted hM.integrable n
  rw [hadp.martingale_iff_setIntegral_eq hint]
  intro s t hst A hA
  have hstep : ∀ k, ∀ B, MeasurableSet[ksProdFiltration ℱ n k] B →
      ∫ p in B, ksMartingale M n k p ∂(P.prod (ksCoinMeasure n)) =
        ∫ p in B, ksMartingale M n (k + 1) p ∂(P.prod (ksCoinMeasure n)) := by
    intro k B hB
    by_cases hk : k < n
    · refine Eq.symm (sub_eq_zero.mp ?_)
      rw [← integral_sub (hint (k + 1)).integrableOn (hint k).integrableOn]
      let parT : (Ω × (Fin n → Bool)) → EuclideanSpace ℝ (Fin 2) := fun p ↦
        (inner ℝ (M (k + 1) p.1 - M k p.1) (ksUnitDir (M k p.1))) •
          ksPlanarUnit (ksMartingale M n k p)
      let orthT : (Ω × (Fin n → Bool)) → EuclideanSpace ℝ (Fin 2) := fun p ↦
        ((if p.2 ⟨k, hk⟩ then (1 : ℝ) else -1) *
          ‖(M (k + 1) p.1 - M k p.1) -
            inner ℝ (M (k + 1) p.1 - M k p.1) (ksUnitDir (M k p.1)) •
              ksUnitDir (M k p.1)‖) •
          ksPlanarOrtho (ksPlanarUnit (ksMartingale M n k p))
      have hdiff : (fun p ↦ ksMartingale M n (k + 1) p - ksMartingale M n k p) =
          fun p ↦ parT p + orthT p := by
        ext p i; rw [ksMartingale_succ_of_lt M hk]; dsimp only [parT, orthT]; abel_nf
      have hpar_int : Integrable parT (P.prod (ksCoinMeasure n)) := by
        have hdx_int : Integrable (fun p : Ω × (Fin n → Bool) ↦ M (k + 1) p.1 - M k p.1)
            (P.prod (ksCoinMeasure n)) :=
          ((hM.integrable (k + 1)).sub (hM.integrable k)).comp_fst (ksCoinMeasure n)
        have hMk1 : StronglyMeasurable fun p : Ω × (Fin n → Bool) ↦ M (k + 1) p.1 :=
          hM.stronglyAdapted.stronglyMeasurable.comp_measurable measurable_fst
        have hMk : StronglyMeasurable fun p : Ω × (Fin n → Bool) ↦ M k p.1 :=
          hM.stronglyAdapted.stronglyMeasurable.comp_measurable measurable_fst
        have hsm : StronglyMeasurable parT :=
          ((hMk1.sub hMk).inner (𝕜 := ℝ) (stronglyMeasurable_ksUnitDir hMk)).smul
            (stronglyMeasurable_ksPlanarUnit (hadp.stronglyMeasurable (i := k)))
        refine hdx_int.norm.mono' hsm.aestronglyMeasurable (.of_forall fun p ↦ ?_)
        dsimp only [parT]
        rw [norm_smul, norm_ksPlanarUnit, mul_one, Real.norm_eq_abs]
        calc
          |inner ℝ (M (k + 1) p.1 - M k p.1) (ksUnitDir (M k p.1))|
              ≤ ‖M (k + 1) p.1 - M k p.1‖ * ‖ksUnitDir (M k p.1)‖ := abs_real_inner_le_norm _ _
          _ ≤ ‖M (k + 1) p.1 - M k p.1‖ * 1 :=
            mul_le_mul_of_nonneg_left (norm_ksUnitDir_le _) (norm_nonneg _)
          _ = ‖M (k + 1) p.1 - M k p.1‖ := mul_one _
      have horth_int : Integrable orthT (P.prod (ksCoinMeasure n)) := by
        rw [show orthT = (fun p ↦ ksMartingale M n (k + 1) p - ksMartingale M n k p) - parT from by
          ext p i; rw [hdiff]; simp]
        exact ((hint (k + 1)).sub (hint k)).sub hpar_int
      rw [hdiff, integral_add hpar_int.integrableOn horth_int.integrableOn,
        setIntegral_ksMartingale_par_eq_zero hM n k hB,
        setIntegral_ksMartingale_orth_eq_zero hM.stronglyAdapted hM.integrable n hk hB, add_zero]
    · rw [show ksMartingale M n (k + 1) = ksMartingale M n k from
        funext fun p ↦ ksMartingale_succ_of_le M (Nat.le_of_not_lt hk) p]
  induction t, hst using Nat.le_induction with
  | base => rfl
  | succ m hm ih =>
    exact ih.trans (hstep m A ((ksProdFiltration ℱ n).mono hm A hA))

end KallenbergSztencelProcess

/-! ### Joint law identification and packaged existence theorem -/

section ExistenceAndIdentDistrib

universe u

/-- The finite-horizon path-norm process `(k : Fin (n + 1)) ↦ ‖ksMartingale M n k p‖` on
`P.prod (ksCoinMeasure n)` has the exact same joint law as `(k : Fin (n + 1)) ↦ ‖M k ω‖` on `P`. -/
theorem identDistrib_norm_ksMartingale {Ω E : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n : ℕ} {M : ℕ → Ω → E} (hM : ∀ k ≤ n, StronglyMeasurable[mΩ] (M k)) :
    ProbabilityTheory.IdentDistrib
      (fun p (k : Fin (n + 1)) ↦ ‖ksMartingale M n k p‖)
      (fun ω (k : Fin (n + 1)) ↦ ‖M k ω‖)
      (P.prod (ksCoinMeasure n)) P := by
  have hg : Measurable (fun (ω : Ω) (k : Fin (n + 1)) ↦ ‖M k ω‖) :=
    measurable_pi_iff.mpr fun k ↦ (hM k (Nat.le_of_lt_succ k.isLt)).norm.measurable
  rw [show (fun (p : Ω × (Fin n → Bool)) (k : Fin (n + 1)) ↦ ‖ksMartingale M n k p‖) =
      (fun (ω : Ω) (k : Fin (n + 1)) ↦ ‖M k ω‖) ∘ Prod.fst from by
    ext p k; exact norm_ksMartingale_eq M (Nat.le_of_lt_succ k.isLt) p]
  refine ⟨(hg.comp measurable_fst).aemeasurable, hg.aemeasurable, ?_⟩
  rw [← Measure.map_map hg measurable_fst, (measurePreserving_fst_ksCoinMeasure P n).map_eq]

/-- Marginal norm identical distribution `‖ksMartingale M n k‖ =ᵈ ‖M k‖` at any single time
`k ≤ n`. -/
theorem identDistrib_norm_ksMartingale_at {Ω E : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n k : ℕ} (hk : k ≤ n) {M : ℕ → Ω → E} (hM : StronglyMeasurable[mΩ] (M k)) :
    ProbabilityTheory.IdentDistrib
      (fun p ↦ ‖ksMartingale M n k p‖) (fun ω ↦ ‖M k ω‖) (P.prod (ksCoinMeasure n)) P := by
  have hg : Measurable (fun ω : Ω ↦ ‖M k ω‖) := hM.norm.measurable
  rw [show (fun p : Ω × (Fin n → Bool) ↦ ‖ksMartingale M n k p‖) =
      (fun ω : Ω ↦ ‖M k ω‖) ∘ Prod.fst from by ext p; exact norm_ksMartingale_eq M hk p]
  refine ⟨(hg.comp measurable_fst).aemeasurable, hg.aemeasurable, ?_⟩
  rw [← Measure.map_map hg measurable_fst, (measurePreserving_fst_ksCoinMeasure P n).map_eq]

/-- The finite-horizon increment-norm process `(k : Fin n) ↦ ‖ksMartingale M n (k + 1) p -
ksMartingale M n k p‖` on `P.prod (ksCoinMeasure n)` has the exact same joint law as
`(k : Fin n) ↦ ‖M (k + 1) ω - M k ω‖` on `P`. -/
theorem identDistrib_norm_sub_ksMartingale {Ω E : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n : ℕ} {M : ℕ → Ω → E} (hM : ∀ k ≤ n, StronglyMeasurable[mΩ] (M k)) :
    ProbabilityTheory.IdentDistrib
      (fun p (k : Fin n) ↦ ‖ksMartingale M n (k + 1) p - ksMartingale M n k p‖)
      (fun ω (k : Fin n) ↦ ‖M (k + 1) ω - M k ω‖)
      (P.prod (ksCoinMeasure n)) P := by
  have hg : Measurable (fun (ω : Ω) (k : Fin n) ↦ ‖M (k + 1) ω - M k ω‖) :=
    measurable_pi_iff.mpr fun k ↦ ((hM (k + 1) k.isLt).sub (hM k k.isLt.le)).norm.measurable
  rw [show (fun (p : Ω × (Fin n → Bool)) (k : Fin n) ↦
        ‖ksMartingale M n (k + 1) p - ksMartingale M n k p‖) =
      (fun (ω : Ω) (k : Fin n) ↦ ‖M (k + 1) ω - M k ω‖) ∘ Prod.fst from by
    ext p k; exact norm_ksMartingale_sub_eq M k.isLt p]
  refine ⟨(hg.comp measurable_fst).aemeasurable, hg.aemeasurable, ?_⟩
  rw [← Measure.map_map hg measurable_fst, (measurePreserving_fst_ksCoinMeasure P n).map_eq]

/-- **Kallenberg–Sztencel planar martingale reduction (packaged existence theorem)**: for any
discrete-time martingale `M` taking values in an arbitrary real Hilbert space `E` and any horizon
`n : ℕ`, there exists a probability space `(Ω', mΩ', P')` (in the same universe as `Ω`), a
filtration `ℱ'`, and a planar martingale `N : ℕ → Ω' → EuclideanSpace ℝ (Fin 2)` preserving exact
and almost-sure initial vanishing, the joint law of `(‖M_k‖)_{k ≤ n}`, the joint law of
increment norms `(‖M_{k+1} - M_k‖)_{k < n}`, almost-sure increment-norm envelopes, and the
terminal norm distribution. -/
theorem exists_martingale_finTwo_identDistrib_norm {E : Type*} {Ω : Type u}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} {M : ℕ → Ω → E} (hM : Martingale M ℱ P) (n : ℕ) :
    ∃ (Ω' : Type u) (mΩ' : MeasurableSpace Ω') (P' : @Measure Ω' mΩ')
      (ℱ' : Filtration ℕ mΩ') (N : ℕ → Ω' → EuclideanSpace ℝ (Fin 2)),
      @IsProbabilityMeasure Ω' mΩ' P' ∧
      Martingale N ℱ' P' ∧
      ((∀ ω, M 0 ω = 0) → ∀ p, N 0 p = 0) ∧
      @ProbabilityTheory.IdentDistrib Ω' Ω (Fin (n + 1) → ℝ) mΩ' mΩ _
        (fun p (k : Fin (n + 1)) ↦ ‖N k p‖) (fun ω (k : Fin (n + 1)) ↦ ‖M k ω‖) P' P ∧
      @ProbabilityTheory.IdentDistrib Ω' Ω (Fin n → ℝ) mΩ' mΩ _
        (fun p (k : Fin n) ↦ ‖N (k + 1) p - N k p‖)
        (fun ω (k : Fin n) ↦ ‖M (k + 1) ω - M k ω‖) P' P ∧
      (∀ a : ℕ → ℝ, (∀ k < n, ∀ᵐ ω ∂P, ‖M (k + 1) ω - M k ω‖ ≤ a k) →
        ∀ k < n, ∀ᵐ p ∂P', ‖N (k + 1) p - N k p‖ ≤ a k) ∧
      @ProbabilityTheory.IdentDistrib Ω' Ω ℝ mΩ' mΩ _
        (fun p ↦ ‖N n p‖) (fun ω ↦ ‖M n ω‖) P' P ∧
      (M 0 =ᵐ[P] 0 → N 0 =ᵐ[P'] 0) := by
  have hM_sm : ∀ k ≤ n, StronglyMeasurable[mΩ] (M k) :=
    fun k _ ↦ hM.stronglyAdapted.stronglyMeasurable
  have hmp_fst : QuasiMeasurePreserving Prod.fst (P.prod (ksCoinMeasure n)) P :=
    (measurePreserving_fst_ksCoinMeasure P n).quasiMeasurePreserving
  refine ⟨Ω × (Fin n → Bool), inferInstance, P.prod (ksCoinMeasure n), ksProdFiltration ℱ n,
    ksMartingale M n, inferInstance, martingale_ksMartingale hM n,
    fun h0 p ↦ ksMartingale_zero_eq_zero (h0 p.1), identDistrib_norm_ksMartingale P hM_sm,
    identDistrib_norm_sub_ksMartingale P hM_sm, ?_,
    identDistrib_norm_ksMartingale_at P le_rfl (hM_sm n le_rfl), ?_⟩
  · intro a ha k hk
    filter_upwards [hmp_fst.tendsto_ae.eventually (ha k hk)] with p hp
    rwa [norm_ksMartingale_sub_eq M hk p]
  · intro h0
    filter_upwards [hmp_fst.tendsto_ae.eventually h0] with p hp
    exact ksMartingale_zero_eq_zero hp

end ExistenceAndIdentDistrib

/-! ### Non-vacuity and sharpness witnesses on `EuclideanSpace ℝ (Fin 3)` -/

section Witnesses

private noncomputable def fin3WitnessCoin : Measure Bool :=
  ProbabilityTheory.bernoulliMeasure true false ⟨1 / 2, by constructor <;> norm_num⟩

private instance instIsProbabilityMeasureFin3WitnessCoin :
    IsProbabilityMeasure fin3WitnessCoin := by
  rw [fin3WitnessCoin]
  infer_instance

private noncomputable def fin3WitnessUnif : Measure (Fin 3) :=
  (1 / 3 : ℝ≥0∞) • Measure.count

private instance instIsProbabilityMeasureFin3WitnessUnif :
    IsProbabilityMeasure fin3WitnessUnif := by
  refine ⟨?_⟩
  rw [fin3WitnessUnif]
  simp only [smul_apply, smul_eq_mul, Measure.count_univ, ENat.card_eq_coe_fintype_card,
    Fintype.card_fin]
  norm_num [one_div]
  exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

private noncomputable def fin3WitnessBaseMeasure : Measure (Bool × Fin 3) :=
  fin3WitnessCoin.prod fin3WitnessUnif

private instance instIsProbabilityMeasureFin3Witness :
    IsProbabilityMeasure fin3WitnessBaseMeasure := by
  rw [fin3WitnessBaseMeasure]
  infer_instance

private def fin3WitnessFiltration :
    Filtration ℕ (inferInstance : MeasurableSpace (Bool × Fin 3)) where
  seq k :=
    if k = 0 then ⊥
    else if k = 1 then MeasurableSpace.comap Prod.fst inferInstance
    else inferInstance
  mono' := by
    intro i j hij; dsimp only; split_ifs with hi0 hi1 hj0 hj1
    all_goals first
      | exact le_rfl
      | exact bot_le
      | exact (measurable_fst : Measurable (Prod.fst : Bool × Fin 3 → Bool)).comap_le
      | omega
  le' k := by
    split_ifs
    · exact bot_le
    · exact (measurable_fst : Measurable (Prod.fst : Bool × Fin 3 → Bool)).comap_le
    · exact le_rfl

private noncomputable def fin3WitnessVec (j : Fin 3) : EuclideanSpace ℝ (Fin 3) :=
  match j with
  | 0 => !₂[0, 1, 0]
  | 1 => !₂[0, -1, 1]
  | 2 => !₂[0, 0, -1]

private noncomputable def fin3WitnessMartingale :
    ℕ → (Bool × Fin 3) → EuclideanSpace ℝ (Fin 3)
  | 0 => fun _ ↦ 0
  | 1 => fun p ↦ if p.1 then !₂[1, 0, 0] else !₂[-1, 0, 0]
  | _ + 2 => fun p ↦ (if p.1 then !₂[1, 0, 0] else !₂[-1, 0, 0]) + fin3WitnessVec p.2

private lemma fin3WitnessVec_sum_zero :
    fin3WitnessVec 0 + fin3WitnessVec 1 + fin3WitnessVec 2 = 0 := by
  ext i; fin_cases i <;> simp [fin3WitnessVec]

private lemma fin3WitnessMartingale_martingale :
    Martingale fin3WitnessMartingale fin3WitnessFiltration fin3WitnessBaseMeasure := by
  classical
  have hadp : StronglyAdapted fin3WitnessFiltration fin3WitnessMartingale := fun k ↦ by
    rcases k with _ | _ | k
    · change StronglyMeasurable[⊥] (fun _ : Bool × Fin 3 ↦ (0 : EuclideanSpace ℝ (Fin 3)))
      exact stronglyMeasurable_zero
    · change StronglyMeasurable[MeasurableSpace.comap Prod.fst inferInstance]
        (fun p : Bool × Fin 3 ↦ if p.1 then !₂[1, 0, 0] else !₂[-1, 0, 0])
      exact StronglyMeasurable.ite
        ((measurable_iff_comap_le.mpr le_rfl) (measurableSet_singleton true))
        stronglyMeasurable_const stronglyMeasurable_const
    · change StronglyMeasurable[inferInstance] (fin3WitnessMartingale (k + 2))
      exact StronglyMeasurable.of_discrete
  have hint : ∀ k, Integrable (fin3WitnessMartingale k) fin3WitnessBaseMeasure := fun k ↦ by
    refine Integrable.of_bound ((hadp k).mono (fin3WitnessFiltration.le k)).aestronglyMeasurable 3
      (.of_forall fun p ↦ ?_)
    rcases k with _ | _ | k
    · simp [fin3WitnessMartingale]
    · rcases p with ⟨_ | _, _⟩ <;>
        simp [fin3WitnessMartingale, EuclideanSpace.norm_eq, Fin.sum_univ_three]
    · have h1 : ‖if p.1 then (!₂[1, 0, 0] : EuclideanSpace ℝ (Fin 3)) else !₂[-1, 0, 0]‖ ≤ 1 := by
        cases p.1 <;> simp [EuclideanSpace.norm_eq, Fin.sum_univ_three]
      have h2 : ‖fin3WitnessVec p.2‖ ≤ 2 := by
        rcases p with ⟨_, j⟩; fin_cases j
        · simp [fin3WitnessVec, EuclideanSpace.norm_eq, Fin.sum_univ_three]
        · simp only [fin3WitnessVec, EuclideanSpace.norm_eq, Fin.sum_univ_three]; norm_num
        · simp [fin3WitnessVec, EuclideanSpace.norm_eq, Fin.sum_univ_three]
      exact (norm_add_le _ _).trans (by linarith)
  rw [hadp.martingale_iff_setIntegral_eq hint]
  intro s t hst A hA
  have hstep : ∀ k, ∀ B, MeasurableSet[fin3WitnessFiltration k] B →
      ∫ p in B, fin3WitnessMartingale k p ∂fin3WitnessBaseMeasure =
        ∫ p in B, fin3WitnessMartingale (k + 1) p ∂fin3WitnessBaseMeasure := by
    intro k B hB
    rcases k with _ | _ | k
    · change MeasurableSet[⊥] B at hB
      rcases MeasurableSpace.measurableSet_bot_iff.mp hB with rfl | rfl
      · simp
      · simp only [Measure.restrict_univ, fin3WitnessMartingale, integral_zero]
        symm
        have h1 : Integrable (fun p : Bool × Fin 3 ↦
            if p.1 then (!₂[1, 0, 0] : EuclideanSpace ℝ (Fin 3)) else !₂[-1, 0, 0])
            (fin3WitnessCoin.prod fin3WitnessUnif) := by
          simpa only [fin3WitnessBaseMeasure, fin3WitnessMartingale] using hint 1
        rw [fin3WitnessBaseMeasure]
        change ∫ p : Bool × Fin 3,
          (if p.1 then (!₂[1, 0, 0] : EuclideanSpace ℝ (Fin 3)) else !₂[-1, 0, 0])
          ∂(fin3WitnessCoin.prod fin3WitnessUnif) = 0
        rw [integral_prod _ h1]
        simp only [integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, one_smul,
          fin3WitnessCoin, ProbabilityTheory.integral_bernoulliMeasure]
        ext i; fin_cases i <;> simp; norm_num
    · change MeasurableSet[MeasurableSpace.comap Prod.fst inferInstance] B at hB
      rcases hB with ⟨S, hS, rfl⟩
      refine Eq.symm (sub_eq_zero.mp ?_)
      rw [← integral_sub (hint 2).integrableOn (hint 1).integrableOn]
      have hdiff : (fun p : Bool × Fin 3 ↦
          fin3WitnessMartingale 2 p - fin3WitnessMartingale 1 p) = fun p ↦ fin3WitnessVec p.2 := by
        ext p i; simp [fin3WitnessMartingale]
      rw [hdiff, ← integral_indicator (measurable_fst hS)]
      rw [show ((Prod.fst ⁻¹' S).indicator fun p : Bool × Fin 3 ↦ fin3WitnessVec p.2) =
          fun p ↦ (if p.1 ∈ S then (1 : ℝ) else 0) • fin3WitnessVec p.2 from by
        ext p i; by_cases hp : p.1 ∈ S <;> simp [hp]]
      dsimp only
      rw [fin3WitnessBaseMeasure,
        integral_prod_smul (fun b : Bool ↦ if b ∈ S then (1 : ℝ) else 0) fin3WitnessVec]
      have hsum : ∫ j : Fin 3, fin3WitnessVec j ∂fin3WitnessUnif = 0 := by
        rw [fin3WitnessUnif, integral_smul_measure, integral_fintype]
        · simp only [measureReal_def, Measure.count_singleton, ENNReal.toReal_one, one_smul,
            Fin.sum_univ_three]
          rw [fin3WitnessVec_sum_zero, smul_zero]
        · exact Integrable.of_finite
      rw [hsum, smul_zero]
    · rfl
  induction t, hst using Nat.le_induction with
  | base => rfl
  | succ m hm ih => exact ih.trans (hstep m A (fin3WitnessFiltration.mono hm A hA))

/-- **Non-vacuity witness on `EuclideanSpace ℝ (Fin 3)`**: there exists an explicit centered
2-step martingale `M` in `ℝ³` whose second increment takes three pairwise distinct values spanning a
2-dimensional subspace orthogonal to `M 1`, whose Kallenberg–Sztencel planar reduction
`ksMartingale M 2` is a nontrivial planar martingale preserving pathwise norms, increment norms, and
joint norm distributions. -/
theorem exists_nontrivial_ksMartingale_finThree :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : @Measure Ω mΩ)
      (ℱ : Filtration ℕ mΩ) (M : ℕ → Ω → EuclideanSpace ℝ (Fin 3)),
      @IsProbabilityMeasure Ω mΩ P ∧
      Martingale M ℱ P ∧
      (∀ ω, M 0 ω = 0) ∧
      (∀ ω, inner ℝ (M 1 ω) (M 2 ω - M 1 ω) = 0) ∧
      (∃ ω₀ ω₁ ω₂ : Ω,
        M 2 ω₀ - M 1 ω₀ ≠ M 2 ω₁ - M 1 ω₁ ∧
        M 2 ω₁ - M 1 ω₁ ≠ M 2 ω₂ - M 1 ω₂ ∧
        M 2 ω₀ - M 1 ω₀ ≠ M 2 ω₂ - M 1 ω₂ ∧
        LinearIndependent ℝ ![M 2 ω₀ - M 1 ω₀, M 2 ω₂ - M 1 ω₂]) ∧
      Martingale (ksMartingale M 2) (ksProdFiltration ℱ 2) (P.prod (ksCoinMeasure 2)) ∧
      (∀ p, ksMartingale M 2 0 p = 0) ∧
      (∀ k ≤ 2, ∀ p, ‖ksMartingale M 2 k p‖ = ‖M k p.1‖) ∧
      (∀ k < 2, ∀ p, ‖ksMartingale M 2 (k + 1) p - ksMartingale M 2 k p‖ =
        ‖M (k + 1) p.1 - M k p.1‖) ∧
      0 < ∫ p, ‖ksMartingale M 2 2 p‖ ∂(P.prod (ksCoinMeasure 2)) := by
  refine ⟨Bool × Fin 3, inferInstance, fin3WitnessBaseMeasure, fin3WitnessFiltration,
    fin3WitnessMartingale, inferInstance, fin3WitnessMartingale_martingale, fun _ ↦ rfl, ?_, ?_,
    martingale_ksMartingale fin3WitnessMartingale_martingale 2,
    fun p ↦ ksMartingale_zero_eq_zero rfl,
    fun k hk p ↦ norm_ksMartingale_eq fin3WitnessMartingale hk p,
    fun k hk p ↦ norm_ksMartingale_sub_eq fin3WitnessMartingale hk p, ?_⟩
  · intro p
    rw [show fin3WitnessMartingale 2 p - fin3WitnessMartingale 1 p = fin3WitnessVec p.2 from by
      simp [fin3WitnessMartingale]]
    rcases p with ⟨_ | _, j⟩ <;> fin_cases j <;>
      simp [fin3WitnessMartingale, fin3WitnessVec, PiLp.inner_apply, Fin.sum_univ_three]
  · refine ⟨(true, 0), (true, 1), (true, 2), ?_, ?_, ?_, ?_⟩
    · intro h; have h1 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 1) h
      simp [fin3WitnessMartingale, fin3WitnessVec] at h1; norm_num at h1
    · intro h; have h1 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 1) h
      simp [fin3WitnessMartingale, fin3WitnessVec] at h1
    · intro h; have h1 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 1) h
      simp [fin3WitnessMartingale, fin3WitnessVec] at h1
    · rw [Fintype.linearIndependent_iff]
      intro c hc i
      rw [Fin.sum_univ_two, show fin3WitnessMartingale 2 (true, 0) -
          fin3WitnessMartingale 1 (true, 0) = fin3WitnessVec 0 from by simp [fin3WitnessMartingale],
        show fin3WitnessMartingale 2 (true, 2) - fin3WitnessMartingale 1 (true, 2) =
          fin3WitnessVec 2 from by simp [fin3WitnessMartingale]] at hc
      have hc1 : c 0 = 0 := by
        have h := congrArg (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 1) hc
        simpa [fin3WitnessVec] using h
      have hc2 : c 1 = 0 := by
        have h := congrArg (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 2) hc
        have h' : -c 1 = 0 := by simpa [fin3WitnessVec] using h
        linarith
      fin_cases i <;> [exact hc1; exact hc2]
  · have hid := identDistrib_norm_ksMartingale_at fin3WitnessBaseMeasure (n := 2) (k := 2) le_rfl
      (fin3WitnessMartingale_martingale.stronglyAdapted.stronglyMeasurable)
    rw [hid.integral_eq]
    have hge1 : ∀ p : Bool × Fin 3, 1 ≤ ‖fin3WitnessMartingale 2 p‖ := fun p ↦ by
      have hsq : (1 : ℝ) ≤ ‖fin3WitnessMartingale 2 p‖ ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
        have h0 : (fin3WitnessMartingale 2 p 0) ^ 2 = 1 := by
          rcases p with ⟨_ | _, j⟩ <;> fin_cases j <;> simp [fin3WitnessMartingale, fin3WitnessVec]
        nlinarith [sq_nonneg (fin3WitnessMartingale 2 p 1),
          sq_nonneg (fin3WitnessMartingale 2 p 2)]
      nlinarith [norm_nonneg (fin3WitnessMartingale 2 p)]
    calc
      (0 : ℝ) < 1 := zero_lt_one
      _ = ∫ _ : Bool × Fin 3, (1 : ℝ) ∂fin3WitnessBaseMeasure := by simp
      _ ≤ ∫ p, ‖fin3WitnessMartingale 2 p‖ ∂fin3WitnessBaseMeasure :=
        integral_mono (integrable_const 1) (fin3WitnessMartingale_martingale.integrable 2).norm hge1

/-- **Sharpness witness (necessity of the martingale property of `M`)**: for a deterministic
unit-step non-martingale `M` in `EuclideanSpace ℝ (Fin 3)` starting at `e₀`, `ksMartingale M 1`
preserves all norms, yet fails to be a martingale. -/
theorem exists_nonMartingale_ksMartingale_not_martingale :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : @Measure Ω mΩ)
      (ℱ : Filtration ℕ mΩ) (M : ℕ → Ω → EuclideanSpace ℝ (Fin 3)),
      @IsProbabilityMeasure Ω mΩ P ∧
      StronglyAdapted ℱ M ∧
      (∀ k, Integrable (M k) P) ∧
      ¬ Martingale M ℱ P ∧
      (∀ k ≤ 1, ∀ p, ‖ksMartingale M 1 k p‖ = ‖M k p.1‖) ∧
      ¬ Martingale (ksMartingale M 1) (ksProdFiltration ℱ 1) (P.prod (ksCoinMeasure 1)) := by
  let P : Measure Bool :=
    ProbabilityTheory.bernoulliMeasure true false ⟨1 / 2, by constructor <;> norm_num⟩
  let ℱ : Filtration ℕ (inferInstance : MeasurableSpace Bool) := ⊥
  let e₀ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 (1 : ℝ)
  let M : ℕ → Bool → EuclideanSpace ℝ (Fin 3) := fun k _ ↦ if k = 0 then e₀ else (2 : ℝ) • e₀
  refine ⟨Bool, inferInstance, P, ℱ, M, inferInstance,
    fun _ ↦ stronglyMeasurable_const, fun _ ↦ integrable_const _, ?_,
    fun k hk p ↦ norm_ksMartingale_eq M hk p, ?_⟩
  · intro hmg
    have heq := hmg.setIntegral_eq (Nat.zero_le 1) (s := Set.univ) MeasurableSet.univ
    simp only [Measure.restrict_univ, M, ite_true, one_ne_zero, ite_false,
      integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, one_smul] at heq
    have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 0) heq
    simp [e₀] at h0
  · intro hmg
    have heq := hmg.setIntegral_eq (Nat.zero_le 1) (s := Set.univ) MeasurableSet.univ
    have he₀_norm : ‖e₀‖ = 1 := by simp [e₀, PiLp.norm_single]
    have h0 : ∀ p, ksMartingale M 1 0 p = EuclideanSpace.single 0 (1 : ℝ) := fun p ↦ by
      simp [ksMartingale_zero, M, he₀_norm]
    have h1 : ∀ p, ksMartingale M 1 1 p = (2 : ℝ) • EuclideanSpace.single 0 (1 : ℝ) := fun p ↦ by
      rw [ksMartingale_succ_of_lt M Nat.zero_lt_one]
      have hdx : M 1 p.1 - M 0 p.1 = e₀ := by simp [M]; module
      have hu : ksUnitDir (M 0 p.1) = e₀ := by
        rw [show M 0 p.1 = e₀ from rfl, ksUnitDir_of_ne_zero (by
          intro h; have := congrArg (· 0) h; simp [e₀] at this), he₀_norm, inv_one, one_smul]
      have hpar : inner ℝ (M 1 p.1 - M 0 p.1) (ksUnitDir (M 0 p.1)) = 1 := by
        rw [hdx, hu, real_inner_self_eq_norm_sq, he₀_norm, one_pow]
      have hperp : ‖M 1 p.1 - M 0 p.1 - (1 : ℝ) • ksUnitDir (M 0 p.1)‖ = 0 := by
        rw [hdx, hu, one_smul, sub_self, norm_zero]
      have hw : ksPlanarUnit (ksMartingale M 1 0 p) = EuclideanSpace.single 0 (1 : ℝ) := by
        rw [h0 p, ksPlanarUnit_of_ne_zero (by intro h; have := congrArg (· 0) h; simp at this)]
        simp [PiLp.norm_single]
      dsimp only; rw [hpar, hperp, hw, h0 p]; simp [two_smul]
    simp only [Measure.restrict_univ, h0, h1, integral_const, measureReal_def, measure_univ,
      ENNReal.toReal_one, one_smul] at heq
    have hcoord := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) heq
    simp at hcoord

/-- **Sharpness witness (necessity of the Rademacher coin sign in the orthogonal step)**: on the
same `EuclideanSpace ℝ (Fin 3)` martingale `fin3WitnessMartingale`, omitting the Rademacher coin
sign `±1` from the orthogonal component preserves pathwise norms and adaptedness, yet fails the
martingale property because the expected orthogonal drift is strictly positive. -/
theorem exists_deterministic_sign_not_martingale_finThree :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : @Measure Ω mΩ)
      (ℱ : Filtration ℕ mΩ) (M : ℕ → Ω → EuclideanSpace ℝ (Fin 3))
      (Ndet : ℕ → Ω → EuclideanSpace ℝ (Fin 2)),
      @IsProbabilityMeasure Ω mΩ P ∧
      Martingale M ℱ P ∧
      StronglyAdapted ℱ Ndet ∧
      (∀ k ≤ 2, ∀ ω, ‖Ndet k ω‖ = ‖M k ω‖) ∧
      ¬ Martingale Ndet ℱ P := by
  let step : (Bool × Fin 3) → EuclideanSpace ℝ (Fin 2) → ℕ → EuclideanSpace ℝ (Fin 2) :=
    fun ω prev k ↦
      let u := ksUnitDir (fin3WitnessMartingale k ω)
      let dx := fin3WitnessMartingale (k + 1) ω - fin3WitnessMartingale k ω
      let par := inner ℝ dx u
      let w := ksPlanarUnit prev
      prev + par • w + ‖dx - par • u‖ • ksPlanarOrtho w
  let Ndet : ℕ → (Bool × Fin 3) → EuclideanSpace ℝ (Fin 2) := fun k ω ↦
    Nat.rec (‖fin3WitnessMartingale 0 ω‖ • EuclideanSpace.single 0 (1 : ℝ))
      (fun m prev ↦ step ω prev m) k
  refine ⟨Bool × Fin 3, inferInstance, fin3WitnessBaseMeasure, fin3WitnessFiltration,
    fin3WitnessMartingale, Ndet, inferInstance, fin3WitnessMartingale_martingale, ?_, ?_, ?_⟩
  · intro k
    induction k with
    | zero =>
      change StronglyMeasurable[fin3WitnessFiltration 0]
        (fun ω ↦ ‖fin3WitnessMartingale 0 ω‖ • EuclideanSpace.single 0 (1 : ℝ))
      simpa only [fin3WitnessMartingale, norm_zero, zero_smul] using stronglyMeasurable_const
    | succ k ih =>
      have ih' := ih.mono (fin3WitnessFiltration.mono k.le_succ)
      have hMk1 := fin3WitnessMartingale_martingale.stronglyMeasurable (k + 1)
      have hMk := (fin3WitnessMartingale_martingale.stronglyMeasurable k).mono
        (fin3WitnessFiltration.mono k.le_succ)
      have hu := stronglyMeasurable_ksUnitDir hMk
      have hdx := hMk1.sub hMk
      have hpar := hdx.inner (𝕜 := ℝ) hu
      have hw := stronglyMeasurable_ksPlanarUnit ih'
      exact (ih'.add (hpar.smul hw)).add
        ((hdx.sub (hpar.smul hu)).norm.smul (continuous_ksPlanarOrtho.comp_stronglyMeasurable hw))
  · intro k _ ω
    suffices ∀ m, ‖Ndet m ω‖ = ‖fin3WitnessMartingale m ω‖ from this k
    intro m
    induction m with
    | zero => simp [Ndet, fin3WitnessMartingale]
    | succ m ih =>
      change ‖step ω (Ndet m ω) m‖ = ‖fin3WitnessMartingale (m + 1) ω‖
      dsimp only [step]
      simpa only [one_mul] using norm_ksStep_eq (fin3WitnessMartingale m ω)
        (fin3WitnessMartingale (m + 1) ω) (Ndet m ω) ih (one_pow 2)
  · intro hmg
    let S : Set (Bool × Fin 3) := Prod.fst ⁻¹' ({true} : Set Bool)
    have hset : MeasurableSet[fin3WitnessFiltration 1] S :=
      ⟨{true}, measurableSet_singleton true, rfl⟩
    have heq := hmg.setIntegral_eq (Nat.le_succ 1) hset
    rw [show (Nat.succ 1 : ℕ) = 2 from rfl] at heq
    have hzero : ∫ ω in S, (Ndet 2 ω - Ndet 1 ω) ∂fin3WitnessBaseMeasure = 0 := by
      rw [integral_sub (hmg.integrable 2).integrableOn (hmg.integrable 1).integrableOn,
        ← heq, sub_self]
    have hnorm1 : ‖(!₂[1, 0, 0] : EuclideanSpace ℝ (Fin 3))‖ = 1 := by
      simp [EuclideanSpace.norm_eq, Fin.sum_univ_three]
    have hN1 : ∀ j : Fin 3, Ndet 1 (true, j) = EuclideanSpace.single 1 (1 : ℝ) := fun j ↦ by
      have hN0 : Ndet 0 (true, j) = 0 := by simp [Ndet, fin3WitnessMartingale]
      change step (true, j) (Ndet 0 (true, j)) 0 = EuclideanSpace.single 1 (1 : ℝ)
      dsimp only [step]
      rw [hN0, show fin3WitnessMartingale 0 (true, j) = 0 from rfl,
        show fin3WitnessMartingale 1 (true, j) = !₂[1, 0, 0] from rfl]
      simp only [ksUnitDir_zero, sub_zero, inner_zero_right, zero_smul, ksPlanarUnit_zero,
        zero_add, hnorm1, one_smul]
      ext i; fin_cases i <;> simp [ksPlanarOrtho]
    have hN2_coord : ∀ ω ∈ S, (Ndet 2 ω - Ndet 1 ω) 0 ≤ -1 := by
      rintro ⟨_ | _, j⟩ hω
      · simp [S] at hω
      · have hu1 : ksUnitDir (fin3WitnessMartingale 1 (true, j)) = !₂[1, 0, 0] := by
          rw [show fin3WitnessMartingale 1 (true, j) = !₂[1, 0, 0] from rfl,
            ksUnitDir_of_ne_zero (by intro h; have := congrArg (· 0) h; simp at this),
            hnorm1, inv_one, one_smul]
        have hpar : inner ℝ (fin3WitnessVec j) !₂[1, 0, 0] = 0 := by
          fin_cases j <;> simp [fin3WitnessVec, PiLp.inner_apply, Fin.sum_univ_three]
        have hw1 : ksPlanarUnit (EuclideanSpace.single 1 (1 : ℝ)) =
            EuclideanSpace.single 1 (1 : ℝ) := by
          rw [ksPlanarUnit_of_ne_zero (by intro h; have := congrArg (· 1) h; simp at this)]
          simp [PiLp.norm_single]
        have hnorm_ge : 1 ≤ ‖fin3WitnessVec j‖ := by
          have hsq : (1 : ℝ) ≤ ‖fin3WitnessVec j‖ ^ 2 := by
            rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
            fin_cases j <;> simp [fin3WitnessVec]
          nlinarith [norm_nonneg (fin3WitnessVec j)]
        change (step (true, j) (Ndet 1 (true, j)) 1 - Ndet 1 (true, j)) 0 ≤ -1
        dsimp only [step]
        rw [hN1 j, show fin3WitnessMartingale 2 (true, j) - fin3WitnessMartingale 1 (true, j) =
            fin3WitnessVec j from by simp [fin3WitnessMartingale], hu1, hpar]
        simp only [zero_smul, sub_zero, hw1, add_zero, add_sub_cancel_left, PiLp.smul_apply,
          smul_eq_mul, ksPlanarOrtho_apply_zero, PiLp.single_apply, Fin.isValue, ↓reduceIte,
          mul_neg, mul_one]
        exact neg_le_neg hnorm_ge
    have hcoord0 : (∫ ω in S, (Ndet 2 ω - Ndet 1 ω) ∂fin3WitnessBaseMeasure) 0 =
        ∫ ω in S, (Ndet 2 ω - Ndet 1 ω) 0 ∂fin3WitnessBaseMeasure := by
      simpa using ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).integral_comp_comm
        (((hmg.integrable 2).sub (hmg.integrable 1)).integrableOn (s := S))).symm
    have hle_int := setIntegral_mono_on
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).integrable_comp
        (((hmg.integrable 2).sub (hmg.integrable 1)).integrableOn (s := S)))
      (integrableOn_const (hs := measure_ne_top _ S))
      (fin3WitnessFiltration.le 1 S hset) hN2_coord
    have hS_pos : (0 : ℝ) < fin3WitnessBaseMeasure.real S := by
      rw [measureReal_def, fin3WitnessBaseMeasure,
        show S = ({true} : Set Bool) ×ˢ Set.univ from by ext ⟨b, j⟩; simp [S],
        Measure.prod_prod, measure_univ, mul_one, fin3WitnessCoin,
        ProbabilityTheory.bernoulliMeasure_apply_of_mem_of_notMem _
          (measurableSet_singleton true) (Set.mem_singleton true) (by simp),
        show ((unitInterval.toNNReal ⟨1 / 2, by constructor <;> norm_num⟩ : ℝ≥0) : ℝ≥0∞).toReal =
          1 / 2 from by simp]
      norm_num
    rw [hzero, PiLp.zero_apply] at hcoord0
    change ∫ ω in S, (Ndet 2 ω - Ndet 1 ω) 0 ∂fin3WitnessBaseMeasure ≤
      ∫ _ in S, (-1 : ℝ) ∂fin3WitnessBaseMeasure at hle_int
    rw [← hcoord0, setIntegral_const, smul_eq_mul, mul_neg_one] at hle_int
    linarith

end Witnesses

end MeasureTheory
