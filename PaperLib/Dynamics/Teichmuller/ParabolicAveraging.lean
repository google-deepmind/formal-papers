module

public import PaperLib.Dynamics.Homogeneous.Mautner
public import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Metrizable.Urysohn
import TauCeti.Topology.Algebra.Matrix.SpecialLinearGroup

/-!
# Upper-Triangular Parabolic Subgroup and Parabolic Følner Averaging

For Teichmüller and homogeneous dynamics on spaces acted upon by $\mathrm{SL}_2(\mathbb{R})$, this
module develops the algebraic, topological, and ergodic averaging theory of the connected
upper-triangular parabolic subgroup $P = \{\bigl(\begin{smallmatrix} a & s \\ 0 & a^{-1}
\end{smallmatrix}\bigr) \in \mathrm{SL}_2(\mathbb{R}) \mid a > 0,\, s \in \mathbb{R}\}$ generated
by $g_t = \mathrm{diag}(e^t, e^{-t})$ and $u_s = \bigl(\begin{smallmatrix} 1 & s \\ 0 & 1
\end{smallmatrix}\bigr)$, together with quantitative Følner invariance bounds and weak-$*$ cluster
point $P$-invariance for the parabolic average functional
\[
  I_{\mu_0, S_0, T}(\varphi) = \frac{1}{T} \int_0^T \left( \frac{1}{2 S_0} \int_{-S_0}^{S_0}
  \int_Y \varphi\bigl((g_t u_s) \cdot y\bigr)\, d\mu_0(y)\, ds \right) dt.
\]

## Main declarations

- `Dynamics.sl2GeodesicHom`, `Dynamics.sl2UpperHorocycleHom`: one-parameter homomorphisms into
  $\mathrm{SL}_2(\mathbb{R})$ built on `Dynamics.sl2Geodesic` and `Dynamics.sl2UpperHorocycle`
  from `PaperLib.Dynamics.Homogeneous.Mautner`.
- `Dynamics.upperParabolicSubgroup`, `Dynamics.upperParabolicElem`,
  `Dynamics.upperParabolicHomeomorph`: connected upper-triangular parabolic subgroup $P$, explicit
  matrix parametrization, and homeomorphism $\mathbb{R} \times \mathbb{R} \simeq_t P$.
- `Dynamics.isClosed_upperParabolicSubgroup`, `Dynamics.instConnectedSpaceUpperParabolicSubgroup`,
  `Dynamics.isConnected_upperParabolicSubgroup`,
  `Dynamics.closure_range_sl2Geodesic_union_upperHorocycle`: closedness, connectedness, generation
  of $P$ by $\{g_t\}_{t \in \mathbb{R}}$ and $\{u_s\}_{s \in \mathbb{R}}$.
- `Dynamics.parabolicFolnerAverage`, `Dynamics.parabolicOrbitAverage`: parabolic Følner average
  functional $I_{\mu_0, S_0, T}(\varphi)$ and its Dirac point-orbit specialization.
- `Dynamics.abs_parabolicFolnerAverage_sl2Geodesic_sub_le`,
  `Dynamics.abs_parabolicFolnerAverage_sl2UpperHorocycle_sub_le`: quantitative geodesic defect
  bound $2 |\tau| M / T$ and horocycle defect bound $|r| M / (2 S_0 T)$.
- `Dynamics.map_smul_eq_self_of_tendsto_parabolicFolnerAverage`,
  `Dynamics.isProbabilityMeasure_of_tendsto_parabolicFolnerAverage`,
  `Dynamics.support_subset_closure_orbit_of_tendsto_parabolicOrbitAverage`: $P$-invariance,
  probability normalization, and orbit-closure support containment of weak-$*$ cluster points on
  spaces with outer closed approximations (with Polish and second-countable locally compact
  Hausdorff specializations).
-/

public section

open BoundedContinuousFunction Filter MeasureTheory Set Topology
open scoped ENNReal MatrixGroups NNReal

namespace Dynamics

/-! ### 1. Geodesic and horocycle one-parameter subgroups of $\mathrm{SL}_2(\mathbb{R})$ -/

/-- Subtraction law $g_{s - t} = g_s g_t^{-1}$ for the Teichmüller geodesic flow. -/
@[simp, grind =] lemma sl2Geodesic_sub (s t : ℝ) :
    sl2Geodesic (s - t) = sl2Geodesic s * (sl2Geodesic t)⁻¹ := by
  rw [sub_eq_add_neg, sl2Geodesic_add, sl2Geodesic_inv]

/-- Bundled one-parameter group homomorphism $\mathrm{Multiplicative}\,\mathbb{R} \to*
\mathrm{SL}_2(\mathbb{R})$ for the Teichmüller geodesic flow. -/
noncomputable def sl2GeodesicHom : Multiplicative ℝ →* SL(2, ℝ) where
  toFun t := sl2Geodesic (Multiplicative.toAdd t)
  map_one' := sl2Geodesic_zero
  map_mul' s t := sl2Geodesic_add (Multiplicative.toAdd s) (Multiplicative.toAdd t)

/-- Definitional expansion of `Dynamics.sl2GeodesicHom`. -/
lemma sl2GeodesicHom_def (t : Multiplicative ℝ) :
    sl2GeodesicHom t = sl2Geodesic (Multiplicative.toAdd t) := by rw [sl2GeodesicHom]; rfl

/-- Evaluation of `Dynamics.sl2GeodesicHom` on `Multiplicative.ofAdd t`. -/
@[simp, grind =] lemma sl2GeodesicHom_ofAdd (t : ℝ) :
    sl2GeodesicHom (Multiplicative.ofAdd t) = sl2Geodesic t := by
  rw [sl2GeodesicHom_def, toAdd_ofAdd]

/-- Injectivity of the one-parameter geodesic map `Dynamics.sl2Geodesic`. -/
lemma sl2Geodesic_injective : Function.Injective sl2Geodesic :=
  fun _ _ h ↦ by simpa using congrArg (fun M ↦ M 0 0) h

/-- Equality characterization for `Dynamics.sl2Geodesic`. -/
@[simp, grind =] lemma sl2Geodesic_inj {s t : ℝ} :
    sl2Geodesic s = sl2Geodesic t ↔ s = t := sl2Geodesic_injective.eq_iff

/-- Continuity of the geodesic one-parameter map `Dynamics.sl2Geodesic`. -/
lemma continuous_sl2Geodesic : Continuous sl2Geodesic := by
  refine continuous_induced_rng.mpr (continuous_pi_iff.mpr fun i ↦ continuous_pi_iff.mpr fun j ↦ ?_)
  fin_cases i <;> fin_cases j
  · exact Real.continuous_exp.congr fun t ↦ (sl2Geodesic_apply t 0 0).symm
  · exact (continuous_const (y := (0 : ℝ))).congr fun t ↦ by
      change (0 : ℝ) = sl2Geodesic t 0 1; simp
  · exact (continuous_const (y := (0 : ℝ))).congr fun t ↦ by
      change (0 : ℝ) = sl2Geodesic t 1 0; simp
  · exact (Real.continuous_exp.comp continuous_neg).congr fun t ↦ by
      change Real.exp (-t) = sl2Geodesic t 1 1; simp

/-- Subtraction law $u_{r - s} = u_r u_s^{-1}$ for the upper horocycle flow. -/
@[simp, grind =] lemma sl2UpperHorocycle_sub (r s : ℝ) :
    sl2UpperHorocycle (r - s) = sl2UpperHorocycle r * (sl2UpperHorocycle s)⁻¹ := by
  rw [sub_eq_add_neg, sl2UpperHorocycle_add, sl2UpperHorocycle_inv]

/-- Bundled one-parameter group homomorphism $\mathrm{Multiplicative}\,\mathbb{R} \to*
\mathrm{SL}_2(\mathbb{R})$ for the upper horocycle flow. -/
def sl2UpperHorocycleHom : Multiplicative ℝ →* SL(2, ℝ) where
  toFun s := sl2UpperHorocycle (Multiplicative.toAdd s)
  map_one' := sl2UpperHorocycle_zero
  map_mul' r s := sl2UpperHorocycle_add (Multiplicative.toAdd r) (Multiplicative.toAdd s)

/-- Definitional expansion of `Dynamics.sl2UpperHorocycleHom`. -/
lemma sl2UpperHorocycleHom_def (s : Multiplicative ℝ) :
    sl2UpperHorocycleHom s = sl2UpperHorocycle (Multiplicative.toAdd s) := by
  rw [sl2UpperHorocycleHom]; rfl

/-- Evaluation of `Dynamics.sl2UpperHorocycleHom` on `Multiplicative.ofAdd s`. -/
@[simp, grind =] lemma sl2UpperHorocycleHom_ofAdd (s : ℝ) :
    sl2UpperHorocycleHom (Multiplicative.ofAdd s) = sl2UpperHorocycle s := by
  rw [sl2UpperHorocycleHom_def, toAdd_ofAdd]

/-- Injectivity of the upper horocycle map `Dynamics.sl2UpperHorocycle`. -/
lemma sl2UpperHorocycle_injective : Function.Injective sl2UpperHorocycle :=
  fun _ _ h ↦ by simpa using congrArg (fun M ↦ M 0 1) h

/-- Equality characterization for `Dynamics.sl2UpperHorocycle`. -/
@[simp, grind =] lemma sl2UpperHorocycle_inj {r s : ℝ} :
    sl2UpperHorocycle r = sl2UpperHorocycle s ↔ r = s := sl2UpperHorocycle_injective.eq_iff

/-- Horocycle–geodesic commutation law $u_r g_t = g_t u_{e^{-2t} r}$ in
$\mathrm{SL}_2(\mathbb{R})$. -/
theorem sl2UpperHorocycle_mul_sl2Geodesic (r t : ℝ) :
    sl2UpperHorocycle r * sl2Geodesic t =
      sl2Geodesic t * sl2UpperHorocycle (Real.exp (-2 * t) * r) := by
  have hexp : Real.exp t * (Real.exp (-(2 * t)) * r) = r * Real.exp (-t) := by
    rw [← mul_assoc, ← Real.exp_add]; ring_nf
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, neg_mul, hexp]

/-- Geodesic–horocycle commutation law $g_t u_s = u_{e^{2t} s} g_t$ in
$\mathrm{SL}_2(\mathbb{R})$. -/
theorem sl2Geodesic_mul_sl2UpperHorocycle (t s : ℝ) :
    sl2Geodesic t * sl2UpperHorocycle s =
      sl2UpperHorocycle (Real.exp (2 * t) * s) * sl2Geodesic t := by
  rw [sl2UpperHorocycle_mul_sl2Geodesic, ← mul_assoc, ← Real.exp_add]
  rw [show -2 * t + 2 * t = 0 by ring, Real.exp_zero, one_mul]

/-! ### 2. Connected upper-triangular parabolic subgroup $P \le \mathrm{SL}_2(\mathbb{R})$ -/

/-- The connected upper-triangular parabolic subgroup
$P = \{M \in \mathrm{SL}_2(\mathbb{R}) \mid M_{10} = 0 \wedge 0 < M_{00}\}$. -/
def upperParabolicSubgroup : Subgroup SL(2, ℝ) where
  carrier := {M : SL(2, ℝ) | M.val 1 0 = 0 ∧ 0 < M.val 0 0}
  one_mem' := by simp
  mul_mem' {M N} hM hN := by
    refine ⟨by simp [Matrix.mul_apply, Fin.sum_univ_two, hM.1, hN.1], ?_⟩
    simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two, hN.1,
      mul_zero, add_zero]
    exact mul_pos hM.2 hN.2
  inv_mem' {M} hM := by
    have hdet : M.val 0 0 * M.val 1 1 = 1 := by
      have h := M.det_coe; rwa [Matrix.det_fin_two, hM.1, mul_zero, sub_zero] at h
    have h11 : 0 < M.val 1 1 := pos_of_mul_pos_right (hdet.symm ▸ zero_lt_one) hM.2.le
    exact ⟨by simp [Matrix.adjugate_fin_two, hM.1], by simpa [Matrix.adjugate_fin_two] using h11⟩

/-- Definitional carrier formula for `Dynamics.upperParabolicSubgroup`. -/
lemma upperParabolicSubgroup_def :
    (upperParabolicSubgroup : Set SL(2, ℝ)) = {M : SL(2, ℝ) | M.val 1 0 = 0 ∧ 0 < M.val 0 0} := by
  rw [upperParabolicSubgroup]; rfl

/-- Membership characterization for `Dynamics.upperParabolicSubgroup`. -/
@[simp, grind =] lemma mem_upperParabolicSubgroup_iff {M : SL(2, ℝ)} :
    M ∈ upperParabolicSubgroup ↔ M.val 1 0 = 0 ∧ 0 < M.val 0 0 := by
  rw [← SetLike.mem_coe, upperParabolicSubgroup_def]; rfl

/-- Every matrix `M ∈ upperParabolicSubgroup` satisfies `M 1 1 = (M 0 0)⁻¹`. -/
lemma apply_one_one_eq_inv_of_mem_upperParabolicSubgroup {M : SL(2, ℝ)}
    (hM : M ∈ upperParabolicSubgroup) : M.val 1 1 = (M.val 0 0)⁻¹ := by
  have hdet := M.det_coe; rw [Matrix.det_fin_two, hM.1, mul_zero, sub_zero] at hdet
  exact eq_inv_of_mul_eq_one_right hdet

/-- Every geodesic flow element `sl2Geodesic t` lies in `upperParabolicSubgroup`. -/
lemma sl2Geodesic_mem_upperParabolicSubgroup (t : ℝ) :
    sl2Geodesic t ∈ upperParabolicSubgroup :=
  ⟨by simp, by simpa using Real.exp_pos t⟩

/-- Every upper horocycle element `sl2UpperHorocycle s` lies in `upperParabolicSubgroup`. -/
lemma sl2UpperHorocycle_mem_upperParabolicSubgroup (s : ℝ) :
    sl2UpperHorocycle s ∈ upperParabolicSubgroup :=
  ⟨by simp, by simp⟩

/-- Explicit upper-triangular parabolic matrix
$\bigl(\begin{smallmatrix} e^t & s \\ 0 & e^{-t} \end{smallmatrix}\bigr) \in P$ for $(t, s) \in
\mathbb{R}^2$. -/
noncomputable def upperParabolicElem (t s : ℝ) : upperParabolicSubgroup :=
  ⟨⟨Matrix.of fun i j : Fin 2 ↦
      if i = 0 ∧ j = 0 then Real.exp t else if i = 0 ∧ j = 1 then s
      else if i = 1 ∧ j = 1 then Real.exp (-t) else 0,
    by rw [Matrix.det_fin_two]; simp [← Real.exp_add]⟩, ⟨rfl, Real.exp_pos t⟩⟩

/-- Matrix entry formula for `Dynamics.upperParabolicElem`. -/
lemma upperParabolicElem_def (t s : ℝ) :
    ((upperParabolicElem t s : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) =
      Matrix.of fun i j : Fin 2 ↦
        if i = 0 ∧ j = 0 then Real.exp t else if i = 0 ∧ j = 1 then s
        else if i = 1 ∧ j = 1 then Real.exp (-t) else 0 := by rw [upperParabolicElem]

/-- Entrywise evaluation of `Dynamics.upperParabolicElem`. -/
@[simp, grind =] lemma upperParabolicElem_apply (t s : ℝ) (i j : Fin 2) :
    (upperParabolicElem t s : SL(2, ℝ)) i j =
      if i = 0 ∧ j = 0 then Real.exp t else if i = 0 ∧ j = 1 then s
      else if i = 1 ∧ j = 1 then Real.exp (-t) else 0 := by rw [upperParabolicElem]; rfl

/-- At parameters `(0, 0)`, `Dynamics.upperParabolicElem` equals the identity `1`. -/
@[simp, grind =] lemma upperParabolicElem_zero_zero : upperParabolicElem 0 0 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Right-horocycle factorization
$\bigl(\begin{smallmatrix} e^t & s \\ 0 & e^{-t} \end{smallmatrix}\bigr) = g_t u_{e^{-t} s}$ in
$\mathrm{SL}_2(\mathbb{R})$. -/
theorem upperParabolicElem_eq_geodesic_mul_horocycle (t s : ℝ) :
    (upperParabolicElem t s : SL(2, ℝ)) =
      sl2Geodesic t * sl2UpperHorocycle (Real.exp (-t) * s) := by
  have hexp : Real.exp t * (Real.exp (-t) * s) = s := by
    rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, hexp]

/-- Left-horocycle factorization
$\bigl(\begin{smallmatrix} e^t & s \\ 0 & e^{-t} \end{smallmatrix}\bigr) = u_{e^t s} g_t$ in
$\mathrm{SL}_2(\mathbb{R})$. -/
theorem upperParabolicElem_eq_horocycle_mul_geodesic (t s : ℝ) :
    (upperParabolicElem t s : SL(2, ℝ)) =
      sl2UpperHorocycle (Real.exp t * s) * sl2Geodesic t := by
  have hexp : Real.exp t * s * Real.exp (-t) = s := by
    calc
      Real.exp t * s * Real.exp (-t) = (Real.exp t * Real.exp (-t)) * s := by ring
      _ = s := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, hexp]

/-- Unique right-horocycle factorization $p = g_t u_u$ of every element $p \in P$. -/
theorem eq_sl2Geodesic_mul_sl2UpperHorocycle_iff {p : SL(2, ℝ)}
    (hp : p ∈ upperParabolicSubgroup) {t u : ℝ} :
    p = sl2Geodesic t * sl2UpperHorocycle u ↔
      Real.exp t = p.val 0 0 ∧ Real.exp t * u = p.val 0 1 := by
  refine ⟨by rintro rfl; simp [Matrix.mul_apply], fun ⟨ht, hu⟩ ↦ ?_⟩
  have h11 : p.val 1 1 = (p.val 0 0)⁻¹ := apply_one_one_eq_inv_of_mem_upperParabolicSubgroup hp
  have hneg : Real.exp (-t) = (p.val 0 0)⁻¹ := by rw [Real.exp_neg, ht]
  have h01 : p.val 0 1 = p.val 0 0 * u := by rw [← hu, ht]
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, hp.1, h11, ht, h01, hneg]

/-- Unique left-horocycle factorization $p = u_v g_t$ of every element $p \in P$. -/
theorem eq_sl2UpperHorocycle_mul_sl2Geodesic_iff {p : SL(2, ℝ)}
    (hp : p ∈ upperParabolicSubgroup) {v t : ℝ} :
    p = sl2UpperHorocycle v * sl2Geodesic t ↔
      Real.exp t = p.val 0 0 ∧ Real.exp (-t) * v = p.val 0 1 := by
  refine ⟨by rintro rfl; simp [Matrix.mul_apply, mul_comm], fun ⟨ht, hv⟩ ↦ ?_⟩
  have h11 : p.val 1 1 = (p.val 0 0)⁻¹ := apply_one_one_eq_inv_of_mem_upperParabolicSubgroup hp
  have hneg : Real.exp (-t) = (p.val 0 0)⁻¹ := by rw [Real.exp_neg, ht]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, hp.1, h11, ht, hneg, ← hv, mul_comm]

private lemma continuous_sl2_entry (i j : Fin 2) : Continuous (fun M : SL(2, ℝ) ↦ M.val i j) :=
  (continuous_apply j).comp ((continuous_apply i).comp continuous_subtypeVal)

/-- Explicit homeomorphism $(t, s) \mapsto
\bigl(\begin{smallmatrix} e^t & s \\ 0 & e^{-t} \end{smallmatrix}\bigr)$ from $\mathbb{R} \times
\mathbb{R}$ onto the upper-triangular parabolic subgroup $P$. -/
noncomputable def upperParabolicHomeomorph : ℝ × ℝ ≃ₜ upperParabolicSubgroup where
  toFun p := upperParabolicElem p.1 p.2
  invFun M := (Real.log (M.val.val 0 0), M.val.val 0 1)
  left_inv p := by ext <;> simp [upperParabolicElem]
  right_inv M := by
    rcases M with ⟨M, hM⟩
    have h11 : M.val 1 1 = (M.val 0 0)⁻¹ := apply_one_one_eq_inv_of_mem_upperParabolicSubgroup hM
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [upperParabolicElem, Real.exp_log hM.2, Real.exp_neg, hM.1, h11]
  continuous_toFun := by
    refine Continuous.subtype_mk (continuous_induced_rng.mpr ?_) _
    refine continuous_pi_iff.mpr fun i ↦ continuous_pi_iff.mpr fun j ↦ ?_
    fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue]
    exacts [Real.continuous_exp.comp continuous_fst, continuous_snd, continuous_const,
      Real.continuous_exp.comp continuous_fst.neg]
  continuous_invFun := by
    let f00 : upperParabolicSubgroup → ℝ := fun M ↦ M.val.val 0 0
    have h00 : Continuous f00 := (continuous_sl2_entry 0 0).comp continuous_subtypeVal
    have h01 : Continuous (fun M : upperParabolicSubgroup ↦ M.val.val 0 1) :=
      (continuous_sl2_entry 0 1).comp continuous_subtypeVal
    exact Continuous.prodMk (continuous_iff_continuousAt.mpr fun M ↦
      ContinuousAt.comp (g := Real.log) (f := f00)
        (Real.continuousAt_log M.property.2.ne') h00.continuousAt) h01

/-- Forward evaluation of `Dynamics.upperParabolicHomeomorph`. -/
@[simp, grind =] lemma upperParabolicHomeomorph_apply (p : ℝ × ℝ) :
    upperParabolicHomeomorph p = upperParabolicElem p.1 p.2 := by rw [upperParabolicHomeomorph]; rfl

/-- The second coordinate of `upperParabolicHomeomorph.symm M` is the `(0, 1)` entry `M 0 1`. -/
@[simp, grind =] lemma upperParabolicHomeomorph_symm_snd (M : upperParabolicSubgroup) :
    (upperParabolicHomeomorph.symm M).2 = M.val.val 0 1 := by rw [upperParabolicHomeomorph]; rfl

/-- Exponentiating the first coordinate of `upperParabolicHomeomorph.symm M` recovers `M 0 0`. -/
@[simp, grind =] lemma exp_upperParabolicHomeomorph_symm_fst (M : upperParabolicSubgroup) :
    Real.exp (upperParabolicHomeomorph.symm M).1 = M.val.val 0 0 := by
  have h : (upperParabolicHomeomorph.symm M).1 = Real.log (M.val.val 0 0) := by
    rw [upperParabolicHomeomorph]; rfl
  rw [h, Real.exp_log M.property.2]

/-- The upper-triangular parabolic subgroup $P$ is closed in $\mathrm{SL}_2(\mathbb{R})$. -/
theorem isClosed_upperParabolicSubgroup : IsClosed (upperParabolicSubgroup : Set SL(2, ℝ)) := by
  have h_eq : (upperParabolicSubgroup : Set SL(2, ℝ)) =
      {M : SL(2, ℝ) | M.val 1 0 = 0 ∧ 0 ≤ M.val 0 0} := by
    ext M; refine ⟨fun h ↦ ⟨h.1, h.2.le⟩, fun h ↦ ⟨h.1, lt_of_le_of_ne h.2 fun h0 ↦ ?_⟩⟩
    have hdet := M.det_coe; rw [Matrix.det_fin_two, h.1, ← h0] at hdet; norm_num at hdet
  rw [h_eq]
  exact (isClosed_eq (continuous_sl2_entry 1 0) continuous_const).inter
    (isClosed_le continuous_const (continuous_sl2_entry 0 0))

/-- The upper-triangular parabolic subgroup $P$ is path-connected as a topological space. -/
instance instPathConnectedSpaceUpperParabolicSubgroup :
    PathConnectedSpace upperParabolicSubgroup :=
  upperParabolicHomeomorph.surjective.pathConnectedSpace upperParabolicHomeomorph.continuous

/-- The upper-triangular parabolic subgroup $P$ is connected as a topological space. -/
instance instConnectedSpaceUpperParabolicSubgroup : ConnectedSpace upperParabolicSubgroup :=
  inferInstance

/-- The carrier of `upperParabolicSubgroup` is a connected subset of $\mathrm{SL}_2(\mathbb{R})$. -/
theorem isConnected_upperParabolicSubgroup :
    IsConnected (upperParabolicSubgroup : Set SL(2, ℝ)) :=
  isConnected_iff_connectedSpace.mpr instConnectedSpaceUpperParabolicSubgroup

/-- The geodesic subgroup $\{g_t\}_{t \in \mathbb{R}}$ and horocycle subgroup $\{u_s\}_{s \in
\mathbb{R}}$ generate `upperParabolicSubgroup`. -/
theorem closure_range_sl2Geodesic_union_upperHorocycle :
    Subgroup.closure (Set.range sl2Geodesic ∪ Set.range sl2UpperHorocycle) =
      upperParabolicSubgroup := by
  refine le_antisymm ((Subgroup.closure_le _).mpr ?_) fun M hM ↦ ?_
  · rintro M (⟨t, rfl⟩ | ⟨s, rfl⟩)
    · exact sl2Geodesic_mem_upperParabolicSubgroup t
    · exact sl2UpperHorocycle_mem_upperParabolicSubgroup s
  · have hfac : M = sl2Geodesic (Real.log (M.val 0 0)) *
        sl2UpperHorocycle ((M.val 0 0)⁻¹ * M.val 0 1) := by
      rw [eq_sl2Geodesic_mul_sl2UpperHorocycle_iff hM]
      exact ⟨Real.exp_log hM.2, by rw [Real.exp_log hM.2, mul_inv_cancel_left₀ hM.2.ne']⟩
    rw [hfac]
    exact Subgroup.mul_mem _
      (Subgroup.subset_closure (Or.inl ⟨Real.log (M.val 0 0), rfl⟩))
      (Subgroup.subset_closure (Or.inr ⟨(M.val 0 0)⁻¹ * M.val 0 1, rfl⟩))

/-! ### 3. Parabolic Følner average functional and quantitative invariance defect bounds -/

section FolnerDefs

variable {Y : Type*} [MeasurableSpace Y] [MulAction SL(2, ℝ) Y]

/-- The parabolic Følner average functional
$I_{\mu_0, S_0, T}(\varphi) = T^{-1} \int_0^T (2 S_0)^{-1} \int_{-S_0}^{S_0} \int_Y \varphi((g_t
u_s) \cdot y)\, d\mu_0(y)\, ds\, dt$ associated to an initial measure $\mu_0$ on $Y$ and parameters
$S_0, T \in \mathbb{R}$. -/
noncomputable def parabolicFolnerAverage (μ₀ : Measure Y) (S₀ T : ℝ) (φ : Y → ℝ) : ℝ :=
  T⁻¹ * ∫ t in (0 : ℝ)..T, (2 * S₀)⁻¹ * ∫ s in (-S₀)..S₀,
    ∫ y, φ ((sl2Geodesic t * sl2UpperHorocycle s) • y) ∂μ₀

/-- Definitional expansion of `Dynamics.parabolicFolnerAverage`. -/
lemma parabolicFolnerAverage_def (μ₀ : Measure Y) (S₀ T : ℝ) (φ : Y → ℝ) :
    parabolicFolnerAverage μ₀ S₀ T φ = T⁻¹ * ∫ t in (0 : ℝ)..T, (2 * S₀)⁻¹ * ∫ s in (-S₀)..S₀,
      ∫ y, φ ((sl2Geodesic t * sl2UpperHorocycle s) • y) ∂μ₀ := by
  rw [parabolicFolnerAverage]

/-- The parabolic Følner average of the zero observable vanishes. -/
@[simp, grind =] lemma parabolicFolnerAverage_zero (μ₀ : Measure Y) (S₀ T : ℝ) :
    parabolicFolnerAverage μ₀ S₀ T (fun _ ↦ (0 : ℝ)) = 0 := by simp [parabolicFolnerAverage_def]

/-- For a probability measure `μ₀` and nonzero parameters `S₀, T`, the parabolic Følner average of
a constant function `c` equals `c`. -/
lemma parabolicFolnerAverage_const (μ₀ : Measure Y) [IsProbabilityMeasure μ₀]
    {S₀ T : ℝ} (hS₀ : S₀ ≠ 0) (hT : T ≠ 0) (c : ℝ) :
    parabolicFolnerAverage μ₀ S₀ T (fun _ ↦ c) = c := by
  have h2S : 2 * S₀ ≠ 0 := mul_ne_zero two_ne_zero hS₀
  simp only [parabolicFolnerAverage_def, integral_const, Measure.real_def, measure_univ,
    ENNReal.toReal_one, intervalIntegral.integral_const, sub_neg_eq_add, sub_zero, smul_eq_mul,
    one_mul]
  rw [← two_mul]; field_simp

/-- Point-orbit parabolic Følner average $I_{\delta_x, S_0, T}(\varphi)$ starting from a Dirac mass
at $x \in Y$. -/
noncomputable def parabolicOrbitAverage (x : Y) (S₀ T : ℝ) (φ : Y → ℝ) : ℝ :=
  parabolicFolnerAverage (Measure.dirac x) S₀ T φ

/-- Definitional expansion of `Dynamics.parabolicOrbitAverage`. -/
lemma parabolicOrbitAverage_def (x : Y) (S₀ T : ℝ) (φ : Y → ℝ) :
    parabolicOrbitAverage x S₀ T φ = parabolicFolnerAverage (Measure.dirac x) S₀ T φ := by
  rw [parabolicOrbitAverage]

/-- Explicit double-integral formula for `Dynamics.parabolicOrbitAverage` when singletons are
measurable. -/
@[simp, grind =] lemma parabolicOrbitAverage_eq [MeasurableSingletonClass Y]
    (x : Y) (S₀ T : ℝ) (φ : Y → ℝ) :
    parabolicOrbitAverage x S₀ T φ = T⁻¹ * ∫ t in (0 : ℝ)..T, (2 * S₀)⁻¹ * ∫ s in (-S₀)..S₀,
      φ ((sl2Geodesic t * sl2UpperHorocycle s) • x) := by
  rw [parabolicOrbitAverage_def, parabolicFolnerAverage_def]; simp_rw [integral_dirac]

end FolnerDefs

private lemma shift_intervalIntegral_sub_le {f : ℝ → ℝ} {M : ℝ}
    (hf_int : ∀ a b : ℝ, IntervalIntegrable f volume a b)
    (hf_bdd : ∀ x : ℝ, |f x| ≤ M) {a b d : ℝ} :
    |(∫ x in a..b, f (x + d)) - ∫ x in a..b, f x| ≤ 2 * |d| * M := by
  rw [intervalIntegral.integral_comp_add_right,
    intervalIntegral.integral_interval_sub_interval_comm' (hf_int _ _) (hf_int _ _) (hf_int _ _)]
  have hb (c : ℝ) : |∫ x in c..(c + d), f x| ≤ M * |d| := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := c) (b := c + d)
      (C := M) (f := f) fun x _ ↦ by simpa only [Real.norm_eq_abs] using hf_bdd x
    simpa only [Real.norm_eq_abs, add_sub_cancel_left] using h
  linarith [abs_sub (∫ x in b..(b + d), f x) (∫ x in a..(a + d), f x), hb b, hb a]

private lemma integral_exp_neg_two_eq (T : ℝ) :
    ∫ t in (0 : ℝ)..T, Real.exp (-2 * t) = (1 - Real.exp (-2 * T)) / 2 := by
  have hderiv : ∀ t ∈ uIcc (0 : ℝ) T,
      HasDerivAt (fun x : ℝ ↦ -(1 / 2 : ℝ) * Real.exp (-2 * x)) (Real.exp (-2 * t)) t := by
    intro t _
    have h1 : HasDerivAt (fun x : ℝ ↦ -2 * x) (-2 * 1) t := (hasDerivAt_id t).const_mul (-2)
    have h2 : HasDerivAt (fun x : ℝ ↦ -(1 / 2 : ℝ) * Real.exp (-2 * x))
        (-(1 / 2 : ℝ) * (Real.exp (-2 * t) * (-2 * 1))) t := h1.exp.const_mul (-(1 / 2 : ℝ))
    convert h2 using 1; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 T)]
  simp only [mul_zero, Real.exp_zero, mul_one]; ring

private lemma abs_parabolicInnerIntegral_le {Y : Type*} [MeasurableSpace Y] [MulAction SL(2, ℝ) Y]
    (μ₀ : Measure Y) [IsProbabilityMeasure μ₀]
    {φ : Y → ℝ} {M : ℝ} (hM : ∀ y, |φ y| ≤ M) (t s : ℝ) :
    |∫ y, φ ((sl2Geodesic t * sl2UpperHorocycle s) • y) ∂μ₀| ≤ M := by
  have h := norm_integral_le_of_norm_le_const (μ := μ₀) (C := M)
    (f := fun y ↦ φ ((sl2Geodesic t * sl2UpperHorocycle s) • y))
    (ae_of_all _ fun y ↦ by simpa only [Real.norm_eq_abs] using hM _)
  simpa only [Real.norm_eq_abs, Measure.real_def, measure_univ, ENNReal.toReal_one, mul_one] using h

private lemma abs_parabolicHorocycleAvg_le {Y : Type*} [MeasurableSpace Y] [MulAction SL(2, ℝ) Y]
    (μ₀ : Measure Y) [IsProbabilityMeasure μ₀]
    {S₀ : ℝ} (hS₀ : 0 < S₀) {φ : Y → ℝ} {M : ℝ} (hM : ∀ y, |φ y| ≤ M) (t : ℝ) :
    |(2 * S₀)⁻¹ * ∫ s in (-S₀)..S₀,
      ∫ y, φ ((sl2Geodesic t * sl2UpperHorocycle s) • y) ∂μ₀| ≤ M := by
  rw [abs_mul, abs_of_pos (inv_pos.mpr (by positivity))]
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := -S₀) (b := S₀) (C := M)
    (f := fun s ↦ ∫ y, φ ((sl2Geodesic t * sl2UpperHorocycle s) • y) ∂μ₀)
    fun s _ ↦ by simpa only [Real.norm_eq_abs] using abs_parabolicInnerIntegral_le μ₀ hM t s
  have hlen : |S₀ - (-S₀)| = 2 * S₀ := by
    rw [sub_neg_eq_add, ← two_mul, abs_of_pos (by positivity)]
  rw [Real.norm_eq_abs, hlen] at h
  calc
    (2 * S₀)⁻¹ * |∫ s in (-S₀)..S₀, ∫ y, φ ((sl2Geodesic t * sl2UpperHorocycle s) • y) ∂μ₀|
      ≤ (2 * S₀)⁻¹ * (M * (2 * S₀)) :=
        mul_le_mul_of_nonneg_left h (inv_nonneg.mpr (by positivity))
    _ = M := by field_simp

section DefectBounds

variable {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y]
  [MulAction SL(2, ℝ) Y] [ContinuousSMul SL(2, ℝ) Y]

private lemma intervalIntegrable_parabolicInnerIntegral (μ₀ : Measure Y) [IsProbabilityMeasure μ₀]
    {φ : Y → ℝ} (hφ : Measurable φ) {M : ℝ} (hM : ∀ y, |φ y| ≤ M) (t a b : ℝ) :
    IntervalIntegrable
      (fun s ↦ ∫ y, φ ((sl2Geodesic t * sl2UpperHorocycle s) • y) ∂μ₀) volume a b := by
  have hcont : Continuous (fun p : ℝ × Y ↦ (sl2Geodesic t * sl2UpperHorocycle p.1) • p.2) :=
    (continuous_const.mul (continuous_sl2UpperHorocycle.comp continuous_fst)).smul continuous_snd
  have hm : Measurable (fun s : ℝ ↦
      ∫ y, φ ((sl2Geodesic t * sl2UpperHorocycle s) • y) ∂μ₀) :=
    (hφ.comp hcont.measurable).stronglyMeasurable.integral_prod_right'.measurable
  refine (IntegrableOn.of_bound measure_Icc_lt_top hm.aestronglyMeasurable M ?_).intervalIntegrable
  refine ae_restrict_of_forall_mem measurableSet_uIcc fun s _ ↦ ?_
  simpa only [Real.norm_eq_abs] using abs_parabolicInnerIntegral_le μ₀ hM t s

private lemma intervalIntegrable_parabolicHorocycleAvg (μ₀ : Measure Y) [IsProbabilityMeasure μ₀]
    {S₀ : ℝ} (hS₀ : 0 < S₀) {φ : Y → ℝ} (hφ : Measurable φ) {M : ℝ} (hM : ∀ y, |φ y| ≤ M)
    (a b : ℝ) :
    IntervalIntegrable (fun t : ℝ ↦ (2 * S₀)⁻¹ * ∫ s in (-S₀)..S₀,
      ∫ y, φ ((sl2Geodesic t * sl2UpperHorocycle s) • y) ∂μ₀) volume a b := by
  have hcont : Continuous (fun q : (ℝ × ℝ) × Y ↦
      (sl2Geodesic q.1.1 * sl2UpperHorocycle q.1.2) • q.2) :=
    ((continuous_sl2Geodesic.comp (continuous_fst.comp continuous_fst)).mul
      (continuous_sl2UpperHorocycle.comp (continuous_snd.comp continuous_fst))).smul continuous_snd
  have hm_pair : StronglyMeasurable (fun p : ℝ × ℝ ↦
      ∫ y, φ ((sl2Geodesic p.1 * sl2UpperHorocycle p.2) • y) ∂μ₀) :=
    (hφ.comp hcont.measurable).stronglyMeasurable.integral_prod_right'
  have hm : Measurable (fun t : ℝ ↦ (2 * S₀)⁻¹ * ∫ s in (-S₀)..S₀,
      ∫ y, φ ((sl2Geodesic t * sl2UpperHorocycle s) • y) ∂μ₀) := by
    refine Measurable.const_mul ?_ _
    simp only [intervalIntegral.intervalIntegral_eq_integral_uIoc, smul_eq_mul]
    exact Measurable.const_mul hm_pair.integral_prod_right'.measurable _
  refine (IntegrableOn.of_bound measure_Icc_lt_top hm.aestronglyMeasurable M ?_).intervalIntegrable
  refine ae_restrict_of_forall_mem measurableSet_uIcc fun t _ ↦ ?_
  simpa only [Real.norm_eq_abs] using abs_parabolicHorocycleAvg_le μ₀ hS₀ hM t

/-- Quantitative geodesic Følner defect bound: for any bounded Borel function $\varphi : Y \to
\mathbb{R}$ with $|\varphi(y)| \le M$, probability measure $\mu_0$, $S_0 > 0$, $T > 0$, and
$\tau \in \mathbb{R}$, $|I_{\mu_0, S_0, T}(\varphi \circ g_\tau) - I_{\mu_0, S_0, T}(\varphi)| \le
2 |\tau| M / T$. -/
theorem abs_parabolicFolnerAverage_sl2Geodesic_sub_le (μ₀ : Measure Y)
    [IsProbabilityMeasure μ₀] {S₀ T : ℝ} (hS₀ : 0 < S₀) (hT : 0 < T)
    {φ : Y → ℝ} (hφ : Measurable φ) {M : ℝ} (hM : ∀ y, |φ y| ≤ M) (τ : ℝ) :
    |parabolicFolnerAverage μ₀ S₀ T (fun y ↦ φ (sl2Geodesic τ • y)) -
        parabolicFolnerAverage μ₀ S₀ T φ| ≤ 2 * |τ| * M / T := by
  let F : ℝ → ℝ := fun t ↦ (2 * S₀)⁻¹ * ∫ s in (-S₀)..S₀,
    ∫ y, φ ((sl2Geodesic t * sl2UpperHorocycle s) • y) ∂μ₀
  have hshift (t : ℝ) :
      ((2 * S₀)⁻¹ * ∫ s in (-S₀)..S₀,
        ∫ y, φ (sl2Geodesic τ • ((sl2Geodesic t * sl2UpperHorocycle s) • y)) ∂μ₀) =
        F (t + τ) := by
    dsimp [F]; congr 1; refine intervalIntegral.integral_congr fun s _ ↦ ?_
    congr 1; ext y; rw [← mul_smul, ← mul_assoc, ← sl2Geodesic_add, add_comm τ t]
  have hrew : parabolicFolnerAverage μ₀ S₀ T (fun y ↦ φ (sl2Geodesic τ • y)) -
      parabolicFolnerAverage μ₀ S₀ T φ =
      T⁻¹ * ((∫ t in (0 : ℝ)..T, F (t + τ)) - ∫ t in (0 : ℝ)..T, F t) := by
    simp only [parabolicFolnerAverage_def, hshift, F, ← mul_sub]
  rw [hrew, abs_mul, abs_of_pos (inv_pos.mpr hT), div_eq_inv_mul]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hT.le)
  exact shift_intervalIntegral_sub_le
    (fun a b ↦ intervalIntegrable_parabolicHorocycleAvg μ₀ hS₀ hφ hM a b)
    (fun t ↦ abs_parabolicHorocycleAvg_le μ₀ hS₀ hM t)

/-- Quantitative horocycle Følner defect bound: for any bounded Borel function $\varphi : Y \to
\mathbb{R}$ with $|\varphi(y)| \le M$, probability measure $\mu_0$, $S_0 > 0$, $T > 0$, and
$r \in \mathbb{R}$, $|I_{\mu_0, S_0, T}(\varphi \circ u_r) - I_{\mu_0, S_0, T}(\varphi)| \le
|r| M / (2 S_0 T)$. -/
theorem abs_parabolicFolnerAverage_sl2UpperHorocycle_sub_le (μ₀ : Measure Y)
    [IsProbabilityMeasure μ₀] {S₀ T : ℝ} (hS₀ : 0 < S₀) (hT : 0 < T)
    {φ : Y → ℝ} (hφ : Measurable φ) {M : ℝ} (hM : ∀ y, |φ y| ≤ M) (r : ℝ) :
    |parabolicFolnerAverage μ₀ S₀ T (fun y ↦ φ (sl2UpperHorocycle r • y)) -
        parabolicFolnerAverage μ₀ S₀ T φ| ≤ |r| * M / (2 * S₀ * T) := by
  obtain ⟨y₀⟩ := nonempty_of_isProbabilityMeasure μ₀
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM y₀)
  have hφ_r : Measurable (fun y ↦ φ (sl2UpperHorocycle r • y)) :=
    hφ.comp (continuous_const.smul continuous_id).measurable
  have hM_r : ∀ y, |φ (sl2UpperHorocycle r • y)| ≤ M := fun _ ↦ hM _
  let G₁ : ℝ → ℝ := fun t ↦ (2 * S₀)⁻¹ * ∫ s in (-S₀)..S₀,
    ∫ y, φ (sl2UpperHorocycle r • ((sl2Geodesic t * sl2UpperHorocycle s) • y)) ∂μ₀
  let G₀ : ℝ → ℝ := fun t ↦ (2 * S₀)⁻¹ * ∫ s in (-S₀)..S₀,
    ∫ y, φ ((sl2Geodesic t * sl2UpperHorocycle s) • y) ∂μ₀
  have hpoint (t : ℝ) : |G₁ t - G₀ t| ≤ |r| * M / S₀ * Real.exp (-2 * t) := by
    let H : ℝ → ℝ := fun s ↦ ∫ y, φ ((sl2Geodesic t * sl2UpperHorocycle s) • y) ∂μ₀
    have hG₁ : G₁ t = (2 * S₀)⁻¹ * ∫ s in (-S₀)..S₀, H (s + Real.exp (-2 * t) * r) := by
      dsimp [G₁, H]; congr 1; refine intervalIntegral.integral_congr fun s _ ↦ ?_
      congr 1; ext y
      rw [← mul_smul, ← mul_assoc, sl2UpperHorocycle_mul_sl2Geodesic, mul_assoc,
        ← sl2UpperHorocycle_add, add_comm]
    have hdiff : G₁ t - G₀ t =
        (2 * S₀)⁻¹ * ((∫ s in (-S₀)..S₀, H (s + Real.exp (-2 * t) * r)) -
          ∫ s in (-S₀)..S₀, H s) := by rw [hG₁]; dsimp [G₀, H]; ring
    rw [hdiff, abs_mul, abs_of_pos (inv_pos.mpr (by positivity))]
    have hs := shift_intervalIntegral_sub_le (a := -S₀) (b := S₀) (d := Real.exp (-2 * t) * r)
      (fun a b ↦ intervalIntegrable_parabolicInnerIntegral μ₀ hφ hM t a b)
      (fun s ↦ abs_parabolicInnerIntegral_le μ₀ hM t s)
    calc
      (2 * S₀)⁻¹ * |(∫ s in (-S₀)..S₀, H (s + Real.exp (-2 * t) * r)) - ∫ s in (-S₀)..S₀, H s|
        ≤ (2 * S₀)⁻¹ * (2 * |Real.exp (-2 * t) * r| * M) :=
          mul_le_mul_of_nonneg_left hs (inv_nonneg.mpr (by positivity))
      _ = |r| * M / S₀ * Real.exp (-2 * t) := by
          rw [abs_mul, abs_of_pos (Real.exp_pos _)]; field_simp
  have hint₁ : IntervalIntegrable G₁ volume 0 T :=
    intervalIntegrable_parabolicHorocycleAvg μ₀ hS₀ hφ_r hM_r 0 T
  have hint₀ : IntervalIntegrable G₀ volume 0 T :=
    intervalIntegrable_parabolicHorocycleAvg μ₀ hS₀ hφ hM 0 T
  have hsub : parabolicFolnerAverage μ₀ S₀ T (fun y ↦ φ (sl2UpperHorocycle r • y)) -
      parabolicFolnerAverage μ₀ S₀ T φ = T⁻¹ * ∫ t in (0 : ℝ)..T, (G₁ t - G₀ t) := by
    rw [parabolicFolnerAverage_def, parabolicFolnerAverage_def, ← mul_sub,
      ← intervalIntegral.integral_sub hint₁ hint₀]
  rw [hsub, abs_mul, abs_of_pos (inv_pos.mpr hT)]
  have hint_exp : IntervalIntegrable (fun t ↦ |r| * M / S₀ * Real.exp (-2 * t)) volume 0 T :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).const_mul _).intervalIntegrable
      0 T
  have hnorm_le : |∫ t in (0 : ℝ)..T, (G₁ t - G₀ t)| ≤ ∫ t in (0 : ℝ)..T, |G₁ t - G₀ t| := by
    simpa only [Real.norm_eq_abs] using
      intervalIntegral.norm_integral_le_integral_norm (f := fun t ↦ G₁ t - G₀ t) (μ := volume) hT.le
  have hmono : |∫ t in (0 : ℝ)..T, (G₁ t - G₀ t)| ≤
      ∫ t in (0 : ℝ)..T, (|r| * M / S₀ * Real.exp (-2 * t)) :=
    hnorm_le.trans (intervalIntegral.integral_mono_on hT.le (hint₁.sub hint₀).norm hint_exp
      fun t _ ↦ hpoint t)
  rw [intervalIntegral.integral_const_mul, integral_exp_neg_two_eq] at hmono
  have hexp_le : (1 - Real.exp (-2 * T)) / 2 ≤ 1 / 2 := by linarith [Real.exp_pos (-2 * T)]
  have hbound : |∫ t in (0 : ℝ)..T, (G₁ t - G₀ t)| ≤ |r| * M / S₀ * (1 / 2) :=
    hmono.trans (mul_le_mul_of_nonneg_left hexp_le (by positivity))
  calc
    T⁻¹ * |∫ t in (0 : ℝ)..T, (G₁ t - G₀ t)|
      ≤ T⁻¹ * (|r| * M / S₀ * (1 / 2)) := mul_le_mul_of_nonneg_left hbound (inv_nonneg.mpr hT.le)
    _ = |r| * M / (2 * S₀ * T) := by field_simp

end DefectBounds

/-! ### 4. Weak-$*$ cluster point $P$-invariance and orbit-closure support -/

private lemma support_subset_of_forall_integral_eq_zero {Y : Type*} [TopologicalSpace Y]
    [HasOuterApproxClosed Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
    {ν : Measure Y} [IsFiniteMeasure ν] {C : Set Y} (hC : IsClosed C)
    (h_vanish : ∀ ψ : Y →ᵇ ℝ, (∀ z ∈ C, ψ z = 0) → ∫ y, ψ y ∂ν = 0) :
    ν.support ⊆ C := by
  refine Measure.support_subset_of_isClosed hC ?_
  rw [mem_ae_iff]
  have hint_appr (n : ℕ) : Integrable (fun y ↦ (hC.apprSeq n y : ℝ)) ν :=
    Integrable.of_bound (NNReal.continuous_coe.comp (hC.apprSeq n).continuous).aestronglyMeasurable
      1 (ae_of_all _ fun y ↦ by
        simpa [Real.norm_eq_abs, abs_of_nonneg (NNReal.coe_nonneg _)] using
          HasOuterApproxClosed.apprSeq_apply_le_one hC n y)
  have happr (n : ℕ) : ∫ y, (hC.apprSeq n y : ℝ) ∂ν = ν.real univ := by
    let ψ : Y →ᵇ ℝ := 1 - ⟨⟨fun y ↦ (hC.apprSeq n y : ℝ),
        NNReal.continuous_coe.comp (hC.apprSeq n).continuous⟩, (hC.apprSeq n).map_bounded'⟩
    have hψ (y : Y) : ψ y = 1 - (hC.apprSeq n y : ℝ) := rfl
    have h0 : ∫ y, ψ y ∂ν = 0 := h_vanish ψ fun z hz ↦ by
      rw [hψ, HasOuterApproxClosed.apprSeq_apply_eq_one hC n hz, NNReal.coe_one, sub_self]
    simp_rw [hψ] at h0
    rw [integral_sub (integrable_const 1) (hint_appr n)] at h0
    have hconst : ∫ y, (1 : ℝ) ∂ν = ν.real univ := by simp
    linarith
  have hl (n : ℕ) : ∫⁻ y, (hC.apprSeq n y : ℝ≥0∞) ∂ν = ν univ := by
    rw [lintegral_coe_eq_integral _ (hint_appr n), happr n, Measure.real_def,
      ENNReal.ofReal_toReal (measure_ne_top ν univ)]
  have hlim := HasOuterApproxClosed.tendsto_lintegral_apprSeq hC ν
  simp_rw [hl] at hlim
  have hC_eq : ν C = ν univ := tendsto_nhds_unique hlim tendsto_const_nhds
  rw [measure_compl hC.measurableSet (measure_ne_top ν C), hC_eq, tsub_self]

private lemma tendsto_sub_zero_of_inv_Tseq {Tseq : ℕ → ℝ} (hT_lim : Tendsto Tseq atTop atTop)
    (C : ℝ) : Tendsto (fun k ↦ C / Tseq k) atTop (𝓝 0) := by
  simpa only [Function.comp_def, div_eq_mul_inv, mul_zero] using
    (tendsto_inv_atTop_zero.comp hT_lim).const_mul C

section Normalization

variable {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y] [MulAction SL(2, ℝ) Y]

/-- If parabolic Følner averages of a Borel probability measure $\mu_0$ converge against bounded
continuous functions to a measure $\nu$ along an eventually positive sequence $T_k > 0$, then
$\nu$ is a probability measure. -/
theorem isProbabilityMeasure_of_tendsto_parabolicFolnerAverage
    {μ₀ : Measure Y} [IsProbabilityMeasure μ₀] {S₀ : ℝ} (hS₀ : 0 < S₀)
    {Tseq : ℕ → ℝ} (hT_pos : ∀ k, 0 < Tseq k) {ν : Measure Y}
    (hlim : ∀ ψ : Y →ᵇ ℝ, Tendsto (fun k ↦ parabolicFolnerAverage μ₀ S₀ (Tseq k) ψ)
      atTop (𝓝 (∫ y, ψ y ∂ν))) :
    IsProbabilityMeasure ν := by
  refine ⟨?_⟩
  have h1 := hlim 1
  simp_rw [show ∀ k, parabolicFolnerAverage μ₀ S₀ (Tseq k) (1 : Y →ᵇ ℝ) = 1 from
    fun k ↦ parabolicFolnerAverage_const μ₀ hS₀.ne' (hT_pos k).ne' 1] at h1
  have hint : ∫ y, (1 : Y →ᵇ ℝ) y ∂ν = 1 := tendsto_nhds_unique h1 tendsto_const_nhds
  simp only [FunLike.coe_one, Pi.one_apply, integral_const, smul_eq_mul, mul_one,
    Measure.real_def] at hint
  exact (ENNReal.toReal_eq_one_iff (ν univ)).mp hint

end Normalization

section OrbitSupport

variable {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
  [MulAction SL(2, ℝ) Y] [ContinuousSMul SL(2, ℝ) Y]

/-- When $\mu_0 = \delta_x$, any weak-$*$ limit $\nu$ of `parabolicOrbitAverage x S₀ (Tseq k)` on a
space with outer closed approximations has topological support contained in the parabolic orbit
closure $\overline{P \cdot x}$. -/
theorem support_subset_closure_orbit_of_tendsto_parabolicOrbitAverage [HasOuterApproxClosed Y]
    {x : Y} {S₀ : ℝ} {Tseq : ℕ → ℝ} {ν : Measure Y} [IsFiniteMeasure ν]
    (hlim : ∀ ψ : Y →ᵇ ℝ, Tendsto (fun k ↦ parabolicOrbitAverage x S₀ (Tseq k) ψ)
      atTop (𝓝 (∫ y, ψ y ∂ν))) :
    ν.support ⊆ closure (MulAction.orbit upperParabolicSubgroup x) := by
  refine support_subset_of_forall_integral_eq_zero isClosed_closure fun ψ hψ ↦ ?_
  have hmem (t s : ℝ) : (sl2Geodesic t * sl2UpperHorocycle s) • x ∈
      closure (MulAction.orbit upperParabolicSubgroup x) :=
    subset_closure ⟨⟨sl2Geodesic t * sl2UpperHorocycle s,
      upperParabolicSubgroup.mul_mem (sl2Geodesic_mem_upperParabolicSubgroup t)
        (sl2UpperHorocycle_mem_upperParabolicSubgroup s)⟩, rfl⟩
  have hzero (k : ℕ) : parabolicOrbitAverage x S₀ (Tseq k) ψ = 0 := by
    rw [parabolicOrbitAverage_def, parabolicFolnerAverage_def]
    have hin (t s : ℝ) :
        ∫ y, ψ ((sl2Geodesic t * sl2UpperHorocycle s) • y) ∂Measure.dirac x = 0 :=
      (integral_dirac' _ x
        (ψ.continuous.comp (continuous_const.smul continuous_id)).stronglyMeasurable).trans
        (hψ _ (hmem t s))
    simp [hin]
  have hconst := hlim ψ; simp_rw [hzero] at hconst
  exact tendsto_nhds_unique hconst tendsto_const_nhds

/-- Polish-space specialization of parabolic orbit-closure support containment. -/
theorem support_subset_closure_orbit_of_tendsto_parabolicOrbitAverage_polish [PolishSpace Y]
    {x : Y} {S₀ : ℝ} {Tseq : ℕ → ℝ} {ν : Measure Y} [IsFiniteMeasure ν]
    (hlim : ∀ ψ : Y →ᵇ ℝ, Tendsto (fun k ↦ parabolicOrbitAverage x S₀ (Tseq k) ψ)
      atTop (𝓝 (∫ y, ψ y ∂ν))) :
    ν.support ⊆ closure (MulAction.orbit upperParabolicSubgroup x) :=
  support_subset_closure_orbit_of_tendsto_parabolicOrbitAverage hlim

/-- Second-countable locally compact Hausdorff specialization of parabolic orbit-closure support
containment. -/
theorem support_subset_closure_orbit_of_tendsto_parabolicOrbitAverage_locallyCompact
    [SecondCountableTopology Y] [LocallyCompactSpace Y] [T2Space Y]
    {x : Y} {S₀ : ℝ} {Tseq : ℕ → ℝ} {ν : Measure Y} [IsFiniteMeasure ν]
    (hlim : ∀ ψ : Y →ᵇ ℝ, Tendsto (fun k ↦ parabolicOrbitAverage x S₀ (Tseq k) ψ)
      atTop (𝓝 (∫ y, ψ y ∂ν))) :
    ν.support ⊆ closure (MulAction.orbit upperParabolicSubgroup x) :=
  support_subset_closure_orbit_of_tendsto_parabolicOrbitAverage hlim

end OrbitSupport

private def smulBoundedContinuous {Y : Type*} [TopologicalSpace Y] [MulAction SL(2, ℝ) Y]
    [ContinuousSMul SL(2, ℝ) Y] (g : SL(2, ℝ)) (ψ : Y →ᵇ ℝ) : Y →ᵇ ℝ :=
  ψ.compContinuous ⟨fun y ↦ g • y, continuous_const.smul continuous_id⟩

@[simp] private lemma coe_smulBoundedContinuous {Y : Type*} [TopologicalSpace Y]
    [MulAction SL(2, ℝ) Y] [ContinuousSMul SL(2, ℝ) Y] (g : SL(2, ℝ)) (ψ : Y →ᵇ ℝ) :
    (smulBoundedContinuous g ψ : Y → ℝ) = fun y ↦ ψ (g • y) := rfl

section WeakStarInvariance

variable {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y]
  [MulAction SL(2, ℝ) Y] [ContinuousSMul SL(2, ℝ) Y]

private lemma map_smul_eq_self_of_forall_integral [HasOuterApproxClosed Y]
    {ν : Measure Y} [IsFiniteMeasure ν] {g : SL(2, ℝ)}
    (heq : ∀ ψ : Y →ᵇ ℝ, ∫ y, ψ (g • y) ∂ν = ∫ y, ψ y ∂ν) :
    Measure.map (fun y ↦ g • y) ν = ν := by
  have hg_meas : Measurable (fun y : Y ↦ g • y) := (continuous_const.smul continuous_id).measurable
  have hfin : IsFiniteMeasure (Measure.map (fun y ↦ g • y) ν) :=
    ⟨by rw [Measure.map_apply hg_meas MeasurableSet.univ]; exact measure_lt_top ν _⟩
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun ψ ↦ ?_
  rw [integral_map hg_meas.aemeasurable ψ.continuous.aestronglyMeasurable]
  exact heq ψ

/-- Any weak-$*$ limit $\nu$ of parabolic Følner averages $I_{\mu_0, S_0, T_k}$ along $T_k \to
+\infty$ ($T_k > 0$) on a Borel space with outer closed approximations is invariant under every
$p \in P$. -/
theorem map_smul_eq_self_of_tendsto_parabolicFolnerAverage [HasOuterApproxClosed Y]
    {μ₀ : Measure Y} [IsProbabilityMeasure μ₀] {S₀ : ℝ} (hS₀ : 0 < S₀)
    {Tseq : ℕ → ℝ} (hT_pos : ∀ k, 0 < Tseq k) (hT_lim : Tendsto Tseq atTop atTop)
    {ν : Measure Y} [IsFiniteMeasure ν]
    (hlim : ∀ ψ : Y →ᵇ ℝ, Tendsto (fun k ↦ parabolicFolnerAverage μ₀ S₀ (Tseq k) ψ)
      atTop (𝓝 (∫ y, ψ y ∂ν))) :
    ∀ p ∈ upperParabolicSubgroup, Measure.map (fun y ↦ p • y) ν = ν := by
  have hgeo (τ : ℝ) : Measure.map (fun y ↦ sl2Geodesic τ • y) ν = ν := by
    refine map_smul_eq_self_of_forall_integral fun ψ ↦ ?_
    let ψ_τ := smulBoundedContinuous (sl2Geodesic τ) ψ
    have hdiff : Tendsto (fun k ↦ parabolicFolnerAverage μ₀ S₀ (Tseq k) ψ_τ -
        parabolicFolnerAverage μ₀ S₀ (Tseq k) ψ) atTop (𝓝 0) := by
      refine squeeze_zero_norm (fun k ↦ ?_) (tendsto_sub_zero_of_inv_Tseq hT_lim (2 * |τ| * ‖ψ‖))
      rw [Real.norm_eq_abs, coe_smulBoundedContinuous]
      exact abs_parabolicFolnerAverage_sl2Geodesic_sub_le μ₀ hS₀ (hT_pos k)
        ψ.continuous.measurable (fun y ↦ by simpa [Real.norm_eq_abs] using ψ.norm_coe_le_norm y) τ
    exact sub_eq_zero.mp (tendsto_nhds_unique ((hlim ψ_τ).sub (hlim ψ)) hdiff)
  have hhor (r : ℝ) : Measure.map (fun y ↦ sl2UpperHorocycle r • y) ν = ν := by
    refine map_smul_eq_self_of_forall_integral fun ψ ↦ ?_
    let ψ_r := smulBoundedContinuous (sl2UpperHorocycle r) ψ
    have hdiff : Tendsto (fun k ↦ parabolicFolnerAverage μ₀ S₀ (Tseq k) ψ_r -
        parabolicFolnerAverage μ₀ S₀ (Tseq k) ψ) atTop (𝓝 0) := by
      refine squeeze_zero_norm (fun k ↦ ?_)
        (tendsto_sub_zero_of_inv_Tseq hT_lim (|r| * ‖ψ‖ / (2 * S₀)))
      have hb := abs_parabolicFolnerAverage_sl2UpperHorocycle_sub_le μ₀ hS₀ (hT_pos k)
        ψ.continuous.measurable (fun y ↦ by simpa [Real.norm_eq_abs] using ψ.norm_coe_le_norm y) r
      rwa [Real.norm_eq_abs, coe_smulBoundedContinuous, div_div]
    exact sub_eq_zero.mp (tendsto_nhds_unique ((hlim ψ_r).sub (hlim ψ)) hdiff)
  have hm (g : SL(2, ℝ)) : Measurable (fun y : Y ↦ g • y) :=
    (continuous_const.smul continuous_id).measurable
  let S : Subgroup SL(2, ℝ) :=
    { carrier := {g : SL(2, ℝ) | Measure.map (fun y ↦ g • y) ν = ν}
      one_mem' := by simp [one_smul]
      mul_mem' {a b} ha hb := by
        have hcomp : (fun y : Y ↦ (a * b) • y) = (fun y : Y ↦ a • y) ∘ (fun y : Y ↦ b • y) := by
          ext y; exact mul_smul a b y
        rw [Set.mem_ofPred_eq, hcomp, ← Measure.map_map (hm a) (hm b), hb, ha]
      inv_mem' {a} ha := by
        rw [Set.mem_ofPred_eq] at ha ⊢
        calc
          Measure.map (fun y ↦ a⁻¹ • y) ν
            = Measure.map (fun y ↦ a⁻¹ • y) (Measure.map (fun y ↦ a • y) ν) := by rw [ha]
          _ = Measure.map ((fun y ↦ a⁻¹ • y) ∘ (fun y ↦ a • y)) ν :=
              Measure.map_map (hm a⁻¹) (hm a)
          _ = ν := by simp [Function.comp_def, inv_smul_smul] }
  have hle : upperParabolicSubgroup ≤ S := by
    rw [← closure_range_sl2Geodesic_union_upperHorocycle, Subgroup.closure_le]
    rintro g (⟨τ, rfl⟩ | ⟨r, rfl⟩)
    exacts [hgeo τ, hhor r]
  exact fun p hp ↦ hle hp

/-- Polish-space specialization of weak-$*$ parabolic Følner limit $P$-invariance. -/
theorem map_smul_eq_self_of_tendsto_parabolicFolnerAverage_polish [PolishSpace Y]
    {μ₀ : Measure Y} [IsProbabilityMeasure μ₀] {S₀ : ℝ} (hS₀ : 0 < S₀)
    {Tseq : ℕ → ℝ} (hT_pos : ∀ k, 0 < Tseq k) (hT_lim : Tendsto Tseq atTop atTop)
    {ν : Measure Y} [IsFiniteMeasure ν]
    (hlim : ∀ ψ : Y →ᵇ ℝ, Tendsto (fun k ↦ parabolicFolnerAverage μ₀ S₀ (Tseq k) ψ)
      atTop (𝓝 (∫ y, ψ y ∂ν))) :
    ∀ p ∈ upperParabolicSubgroup, Measure.map (fun y ↦ p • y) ν = ν :=
  map_smul_eq_self_of_tendsto_parabolicFolnerAverage hS₀ hT_pos hT_lim hlim

/-- Second-countable locally compact Hausdorff specialization of weak-$*$ parabolic Følner limit
$P$-invariance. -/
theorem map_smul_eq_self_of_tendsto_parabolicFolnerAverage_locallyCompact
    [SecondCountableTopology Y] [LocallyCompactSpace Y] [T2Space Y]
    {μ₀ : Measure Y} [IsProbabilityMeasure μ₀] {S₀ : ℝ} (hS₀ : 0 < S₀)
    {Tseq : ℕ → ℝ} (hT_pos : ∀ k, 0 < Tseq k) (hT_lim : Tendsto Tseq atTop atTop)
    {ν : Measure Y} [IsFiniteMeasure ν]
    (hlim : ∀ ψ : Y →ᵇ ℝ, Tendsto (fun k ↦ parabolicFolnerAverage μ₀ S₀ (Tseq k) ψ)
      atTop (𝓝 (∫ y, ψ y ∂ν))) :
    ∀ p ∈ upperParabolicSubgroup, Measure.map (fun y ↦ p • y) ν = ν :=
  map_smul_eq_self_of_tendsto_parabolicFolnerAverage hS₀ hT_pos hT_lim hlim

end WeakStarInvariance

/-! ### 5. Non-vacuity and separation witnesses -/

/-- `upperParabolicSubgroup` is nontrivial, witnessed by `sl2UpperHorocycle 1` and `1`. -/
instance instNontrivialUpperParabolicSubgroup : Nontrivial upperParabolicSubgroup :=
  ⟨⟨⟨sl2UpperHorocycle 1, sl2UpperHorocycle_mem_upperParabolicSubgroup 1⟩, 1, fun h ↦ by
    have h01 := congrArg (fun M : upperParabolicSubgroup ↦ M.val 0 1) h; norm_num at h01⟩⟩

/-- Positive and negative membership witnesses for `upperParabolicSubgroup` in nontrivial
`SL(2, ℝ)`: `sl2UpperHorocycle 1 ∈ P` whereas `-1 ∉ P`. -/
theorem exists_mem_and_notMem_upperParabolicSubgroup :
    (∃ p : SL(2, ℝ), p ≠ 1 ∧ p ∈ upperParabolicSubgroup) ∧
      ∃ q : SL(2, ℝ), q ∉ upperParabolicSubgroup := by
  refine ⟨⟨sl2UpperHorocycle 1, fun h ↦ ?_, sl2UpperHorocycle_mem_upperParabolicSubgroup 1⟩,
    ⟨-1, fun h ↦ ?_⟩⟩
  · have h01 := congrArg (fun M ↦ M 0 1) h; norm_num at h01
  · rw [mem_upperParabolicSubgroup_iff] at h
    have hneg : ((-1 : SL(2, ℝ)).val 0 0 : ℝ) = -1 := by simp
    linarith [h.2]

/-- Active `[Nontrivial]` planar witness on `Fin 2 → ℝ`: the Dirac mass at `0` is a weak-$*$ limit
of `parabolicOrbitAverage` satisfying `P`-invariance and `ν.support ⊆ closure (orbit P 0)`, whereas
the Dirac mass at `(0, 1)` on `Fin 2 → ℝ` fails `P`-invariance under `sl2UpperHorocycle 1`. -/
theorem exists_nontrivial_parabolicOrbitAverage_limit_and_noninvariant :
    (∃ ν : Measure (Fin 2 → ℝ), IsProbabilityMeasure ν ∧
      (∀ ψ : (Fin 2 → ℝ) →ᵇ ℝ,
        Tendsto (fun k : ℕ ↦ parabolicOrbitAverage (0 : Fin 2 → ℝ) 1 ((k : ℝ) + 1) ψ)
          atTop (𝓝 (∫ y, ψ y ∂ν))) ∧
      (∀ p ∈ upperParabolicSubgroup, Measure.map (fun y : Fin 2 → ℝ ↦ p • y) ν = ν) ∧
      ν.support ⊆ closure (MulAction.orbit upperParabolicSubgroup (0 : Fin 2 → ℝ))) ∧
    ∃ μ : Measure (Fin 2 → ℝ), IsProbabilityMeasure μ ∧
      ∃ p ∈ upperParabolicSubgroup, Measure.map (fun y : Fin 2 → ℝ ↦ p • y) μ ≠ μ := by
  have hsmul_zero (g : SL(2, ℝ)) : g • (0 : Fin 2 → ℝ) = 0 := by ext i; simp
  have hlim : ∀ ψ : (Fin 2 → ℝ) →ᵇ ℝ,
      Tendsto (fun k : ℕ ↦ parabolicOrbitAverage (0 : Fin 2 → ℝ) 1 ((k : ℝ) + 1) ψ)
        atTop (𝓝 (∫ y, ψ y ∂Measure.dirac (0 : Fin 2 → ℝ))) := fun ψ ↦ by
    have hval (k : ℕ) : parabolicOrbitAverage (0 : Fin 2 → ℝ) 1 ((k : ℝ) + 1) ψ = ψ 0 := by
      have hk : ((k : ℝ) + 1) ≠ 0 := by positivity
      have hconst := parabolicFolnerAverage_const (Measure.dirac (0 : Fin 2 → ℝ))
        one_ne_zero hk (ψ 0)
      rw [parabolicOrbitAverage_eq]; simp only [hsmul_zero]
      rw [parabolicFolnerAverage_def] at hconst; simp_rw [integral_dirac] at hconst
      exact hconst
    simp_rw [hval, integral_dirac]; exact tendsto_const_nhds
  have hT_pos (k : ℕ) : 0 < (k : ℝ) + 1 := by positivity
  have hT_lim : Tendsto (fun k : ℕ ↦ (k : ℝ) + 1) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  refine ⟨⟨Measure.dirac 0, inferInstance, hlim,
    map_smul_eq_self_of_tendsto_parabolicFolnerAverage zero_lt_one hT_pos hT_lim hlim,
    support_subset_closure_orbit_of_tendsto_parabolicOrbitAverage hlim⟩, ?_⟩
  let e₁ : Fin 2 → ℝ := fun i ↦ if i = 1 then 1 else 0
  refine ⟨Measure.dirac e₁, inferInstance, sl2UpperHorocycle 1,
    sl2UpperHorocycle_mem_upperParabolicSubgroup 1, fun heq ↦ ?_⟩
  have hm : Measurable (fun y : Fin 2 → ℝ ↦ sl2UpperHorocycle 1 • y) :=
    (continuous_const.smul continuous_id).measurable
  have hpt : sl2UpperHorocycle 1 • e₁ ≠ e₁ := fun h0 ↦ by
    have h00 := congrFun h0 0
    simp [e₁, Matrix.SpecialLinearGroup.smul_def, Matrix.mulVec, dotProduct] at h00
  have hmeas := congrArg (fun ν : Measure (Fin 2 → ℝ) ↦ ν {e₁}) heq
  rw [Measure.map_apply hm (measurableSet_singleton e₁)] at hmeas
  have hpre : (fun y : Fin 2 → ℝ ↦ sl2UpperHorocycle 1 • y) ⁻¹' {e₁} ⊆
      ({e₁} : Set (Fin 2 → ℝ))ᶜ := fun y hy heq_y ↦ by
    rw [Set.mem_singleton_iff] at heq_y
    rw [Set.mem_preimage, Set.mem_singleton_iff, heq_y] at hy; exact hpt hy
  have hlhs : Measure.dirac e₁ ((fun y : Fin 2 → ℝ ↦ sl2UpperHorocycle 1 • y) ⁻¹' {e₁}) = 0 :=
    measure_mono_null hpre (by simp [Measure.dirac_apply' _ (measurableSet_singleton e₁).compl])
  have hrhs : Measure.dirac e₁ ({e₁} : Set (Fin 2 → ℝ)) = 1 := by
    simp [Measure.dirac_apply' _ (measurableSet_singleton e₁)]
  rw [hlhs, hrhs] at hmeas; exact zero_ne_one hmeas

end Dynamics
