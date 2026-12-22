module

public import PaperLib.Analysis.StokesOseenExterior.EuclideanMultiplier

import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# $d$-Dimensional Box Fundamental Theorem of Calculus

This module establishes the forward-order binary partial derivative calculus and the
$d$-dimensional fundamental theorem of calculus on axis-aligned closed boxes
$[a, b] \subseteq U \subseteq \mathbb{R}^d$:

1. `indMultiIndex`: binary indicator multi-index $\mathbf{1}_S \in \{0, 1\}^d$ for
   $S \subseteq \mathrm{Fin}\, d$.
2. `multiIndexPartialDerivEuc_indMultiIndex_insert`: inserting a new maximal coordinate
   $j > \max S$ places `partialDerivEuc j` on the outside of `multiIndexPartialDerivEuc`,
   avoiding mixed-partial commutativity.
3. `contDiffOn_multiIndexPartialDerivEuc_indMultiIndex`: if $\varphi$ is $C^d$ on an open set $U$,
   then $\partial^{\mathbf{1}_S} \varphi$ is $C^{d - |S|}$ on $U$.
4. `complex_box_ftc`: every complex $C^d$ function $m$ on an open set $U \supseteq [a, b]$ admits
   the integral representation over the unit cube $[0, 1]^d$
   $$m(\xi) = \int_{[0, 1]^d} \sum_{S \subseteq \mathrm{Fin}\, d}
     \Bigl(\prod_{i \in S} \mathbf{1}_{\{a_i + (b_i - a_i) u_i < \xi_i\}}\Bigr)
     \Bigl(\prod_{i \in S} (b_i - a_i)\Bigr)
     \partial^{\mathbf{1}_S} m\bigl(\mathrm{cornerPt}(a, b, S, u)\bigr)\, du.$$
-/

public section

noncomputable section

namespace TauCeti.PDE

open Filter MeasureTheory Set
open scoped ContDiff

/-! ### Binary Indicator Multi-Indices and Forward-Order Partial Derivatives -/

section BinaryMultiIndex

/-- Binary indicator multi-index $\mathbf{1}_S \in \{0, 1\}^d$ associated with a subset
$S \subseteq \mathrm{Fin}\, d$. -/
def indMultiIndex {d : ℕ} (S : Finset (Fin d)) : Fin d → ℕ :=
  fun i ↦ if i ∈ S then 1 else 0

@[simp]
lemma indMultiIndex_apply {d : ℕ} (S : Finset (Fin d)) (i : Fin d) :
    indMultiIndex S i = if i ∈ S then 1 else 0 := by
  simp [indMultiIndex]

@[simp]
lemma indMultiIndex_empty (d : ℕ) : indMultiIndex (∅ : Finset (Fin d)) = 0 := by
  ext i
  simp [indMultiIndex]

theorem isBinaryMultiIndex_indMultiIndex {d : ℕ} (S : Finset (Fin d)) :
    IsBinaryMultiIndex (indMultiIndex S) := by
  rw [isBinaryMultiIndex_iff]
  intro j
  by_cases hj : j ∈ S <;> simp [indMultiIndex, hj]

private lemma foldl_partialDerivEuc_eq_self_of_zero {d : ℕ} {α : Fin d → ℕ} :
    ∀ (l : List (Fin d)) (φ : EuclideanSpace ℝ (Fin d) → ℝ), (∀ i ∈ l, α i = 0) →
      l.foldl (fun h i ↦ (partialDerivEuc i)^[α i] h) φ = φ
  | [], _, _ => rfl
  | j :: tl, φ, h0 => by
      rw [List.foldl_cons, h0 j List.mem_cons_self, Function.iterate_zero_apply]
      exact foldl_partialDerivEuc_eq_self_of_zero tl φ fun i hi ↦ h0 i (List.mem_cons_of_mem j hi)

private lemma foldl_partialDerivEuc_indMultiIndex_insert {d : ℕ} (j : Fin d)
    (S : Finset (Fin d)) (hSj : ∀ i ∈ S, i < j) :
    ∀ (l : List (Fin d)) (φ : EuclideanSpace ℝ (Fin d) → ℝ),
      l.Pairwise (· < ·) → j ∈ l →
      l.foldl (fun h i ↦ (partialDerivEuc i)^[indMultiIndex (insert j S) i] h) φ =
        partialDerivEuc j
          (l.foldl (fun h i ↦ (partialDerivEuc i)^[indMultiIndex S i] h) φ)
  | [], _, _, hj => absurd hj List.not_mem_nil
  | a :: tl, φ, hpw, hj => by
      rw [List.pairwise_cons] at hpw
      rw [List.foldl_cons, List.foldl_cons]
      rcases List.mem_cons.1 hj with rfl | htl
      · have hjS : j ∉ S := fun h ↦ lt_irrefl j (hSj j h)
        have h1 : indMultiIndex (insert j S) j = 1 := by simp [indMultiIndex]
        have h0 : indMultiIndex S j = 0 := by simp [indMultiIndex, hjS]
        rw [h1, h0, Function.iterate_one, Function.iterate_zero_apply]
        have htl_ins : ∀ b ∈ tl, indMultiIndex (insert j S) b = 0 := fun b hb ↦ by
          have hjb : j < b := hpw.1 b hb
          have hb_ne : b ≠ j := hjb.ne'
          have hbS : b ∉ S := fun h ↦ not_lt_of_gt hjb (hSj b h)
          simp [indMultiIndex, hb_ne, hbS]
        have htl_S : ∀ b ∈ tl, indMultiIndex S b = 0 := fun b hb ↦ by
          have hjb : j < b := hpw.1 b hb
          have hbS : b ∉ S := fun h ↦ not_lt_of_gt hjb (hSj b h)
          simp [indMultiIndex, hbS]
        rw [foldl_partialDerivEuc_eq_self_of_zero tl _ htl_ins,
          foldl_partialDerivEuc_eq_self_of_zero tl _ htl_S]
      · have haj : a < j := hpw.1 j htl
        have ha_ne : a ≠ j := haj.ne
        have heq : indMultiIndex (insert j S) a = indMultiIndex S a := by
          simp [indMultiIndex, ha_ne]
        rw [heq]
        exact foldl_partialDerivEuc_indMultiIndex_insert j S hSj tl _ hpw.2 htl

private lemma pairwise_lt_finRange (d : ℕ) : (List.finRange d).Pairwise (· < ·) := by
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij
  simpa [Fin.lt_def] using hij

/-- Inserting a new maximal coordinate $j > \max S$ places $\partial_j$ on the outside of
`multiIndexPartialDerivEuc`. -/
theorem multiIndexPartialDerivEuc_indMultiIndex_insert {d : ℕ} (j : Fin d)
    (S : Finset (Fin d)) (hSj : ∀ i ∈ S, i < j) (φ : EuclideanSpace ℝ (Fin d) → ℝ) :
    multiIndexPartialDerivEuc (indMultiIndex (insert j S)) φ =
      partialDerivEuc j (multiIndexPartialDerivEuc (indMultiIndex S) φ) := by
  rw [multiIndexPartialDerivEuc_def, multiIndexPartialDerivEuc_def]
  exact foldl_partialDerivEuc_indMultiIndex_insert j S hSj (List.finRange d) φ
    (pairwise_lt_finRange d) (List.mem_finRange j)

/-- A $C^d$ function on an open set $U \subseteq \mathbb{R}^d$ has binary mixed partial derivative
$\partial^{\mathbf{1}_S} \varphi$ of class $C^{d - |S|}$ on $U$. -/
theorem contDiffOn_multiIndexPartialDerivEuc_indMultiIndex {d : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : ContDiffOn ℝ (d : ℕ) φ U)
    (S : Finset (Fin d)) :
    ContDiffOn ℝ ((d - S.card : ℕ) : ℕ∞ω)
      (multiIndexPartialDerivEuc (indMultiIndex S) φ) U := by
  induction hcard : S.card generalizing S with
  | zero =>
    have hS : S = ∅ := Finset.card_eq_zero.1 hcard
    subst hS
    simpa [indMultiIndex_empty] using hφ
  | succ m ih =>
    have hne : S.Nonempty := Finset.card_pos.1 (by omega)
    let j : Fin d := S.max' hne
    let S' : Finset (Fin d) := S.erase j
    have hjS : j ∈ S := Finset.max'_mem S hne
    have hSj : ∀ i ∈ S', i < j := fun i hi ↦
      lt_of_le_of_ne (Finset.le_max' S i (Finset.mem_of_mem_erase hi)) (Finset.ne_of_mem_erase hi)
    have hins : insert j S' = S := Finset.insert_erase hjS
    have hcard' : S'.card = m := by
      have h := Finset.card_erase_of_mem hjS
      dsimp only [S']
      omega
    have hSle : S.card ≤ d := (Finset.card_le_univ S).trans_eq (Fintype.card_fin d)
    have hih : ContDiffOn ℝ ((d - m : ℕ) : ℕ∞ω)
        (multiIndexPartialDerivEuc (indMultiIndex S') φ) U := ih S' hcard'
    have hle : (((d - (m + 1) : ℕ) : ℕ∞ω) + 1) ≤ ((d - m : ℕ) : ℕ∞ω) := by
      exact_mod_cast (show (d - (m + 1)) + 1 ≤ d - m by omega)
    rw [← hins, multiIndexPartialDerivEuc_indMultiIndex_insert j S' hSj]
    have hfd := hih.fderiv_of_isOpen hU hle
    exact (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j 1)).contDiff.comp_contDiffOn hfd

end BinaryMultiIndex

/-! ### Unit Cube, Closed Boxes, and $d$-Dimensional Box FTC -/

section BoxFTC

/-- The $d$-dimensional unit cube $[0, 1]^d \subseteq \mathbb{R}^d$. -/
def unitCube (d : ℕ) : Set (Fin d → ℝ) :=
  Set.univ.pi fun _ : Fin d ↦ Set.Icc (0 : ℝ) 1

@[simp]
lemma mem_unitCube {d : ℕ} {u : Fin d → ℝ} :
    u ∈ unitCube d ↔ ∀ i : Fin d, 0 ≤ u i ∧ u i ≤ 1 := by
  simp [unitCube, Pi.le_def, forall_and]

lemma measurableSet_unitCube (d : ℕ) : MeasurableSet (unitCube d) :=
  MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc

lemma isCompact_unitCube (d : ℕ) : IsCompact (unitCube d) :=
  isCompact_univ_pi fun _ ↦ isCompact_Icc

lemma volume_unitCube (d : ℕ) : (volume : Measure (Fin d → ℝ)) (unitCube d) = 1 := by
  rw [unitCube, volume_pi_pi]
  simp [Real.volume_Icc]

lemma volume_real_unitCube (d : ℕ) : (volume : Measure (Fin d → ℝ)).real (unitCube d) = 1 := by
  rw [measureReal_def, volume_unitCube, ENNReal.toReal_one]

private lemma setIntegral_unitCube_piFinSuccAbove {n : ℕ} (j : Fin (n + 1))
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : (Fin (n + 1) → ℝ) → E} (hF : IntegrableOn F (unitCube (n + 1)) volume) :
    ∫ u in unitCube (n + 1), F u ∂volume =
      ∫ v in unitCube n, ∫ t in Set.Icc (0 : ℝ) 1, F (Fin.insertNth j t v) ∂volume ∂volume := by
  let e : (Fin (n + 1) → ℝ) ≃ᵐ ℝ × (Fin n → ℝ) :=
    MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) j
  have hmp : MeasurePreserving e.symm (volume.prod volume) volume :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) j).symm
  have hpre : e.symm ⁻¹' unitCube (n + 1) = Set.Icc (0 : ℝ) 1 ×ˢ unitCube n := by
    ext ⟨t, v⟩
    simp only [Set.mem_preimage, mem_unitCube, Set.mem_prod, Set.mem_Icc]
    have hsym : e.symm (t, v) = Fin.insertNth j t v := rfl
    rw [hsym, Fin.forall_iff_succAbove j]
    simp
  have hmp_res : MeasurePreserving e.symm
      ((volume.restrict (Set.Icc (0 : ℝ) 1)).prod (volume.restrict (unitCube n)))
      (volume.restrict (unitCube (n + 1))) := by
    rw [Measure.prod_restrict, ← hpre]
    exact hmp.restrict_preimage_emb e.symm.measurableEmbedding (unitCube (n + 1))
  have hF_prod : Integrable (fun p : ℝ × (Fin n → ℝ) ↦ F (e.symm p))
      ((volume.restrict (Set.Icc (0 : ℝ) 1)).prod (volume.restrict (unitCube n))) :=
    hmp_res.integrable_comp_of_integrable hF
  rw [← hmp_res.integral_comp' F, integral_prod_symm _ hF_prod]
  rfl

/-- Closed axis-aligned box $\prod_{i=0}^{d-1} [a_i, b_i] \subseteq \mathbb{R}^d$. -/
def closedBox {d : ℕ} (a b : Fin d → ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {ξ | ∀ i : Fin d, ξ i ∈ Set.Icc (a i) (b i)}

@[simp]
lemma mem_closedBox {d : ℕ} {a b : Fin d → ℝ} {ξ : EuclideanSpace ℝ (Fin d)} :
    ξ ∈ closedBox a b ↔ ∀ i : Fin d, a i ≤ ξ i ∧ ξ i ≤ b i := by
  simp [closedBox, Set.mem_Icc]

/-- Intermediate evaluation point used in the coordinate-by-coordinate box FTC induction. -/
private def boxPt {d : ℕ} (a b : Fin d → ℝ) (k : ℕ) (ξ : EuclideanSpace ℝ (Fin d))
    (S : Finset (Fin d)) (u : Fin d → ℝ) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i ↦
    if i.val < k then (if i ∈ S then a i + (b i - a i) * u i else a i) else ξ i

/-- Corner/interpolated point on the closed box $[a, b]$ corresponding to
$S \subseteq \mathrm{Fin}\, d$ and $u \in [0, 1]^d$. -/
def cornerPt {d : ℕ} (a b : Fin d → ℝ) (S : Finset (Fin d)) (u : Fin d → ℝ) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i ↦ if i ∈ S then a i + (b i - a i) * u i else a i

@[simp]
lemma cornerPt_apply {d : ℕ} (a b : Fin d → ℝ) (S : Finset (Fin d)) (u : Fin d → ℝ) (i : Fin d) :
    cornerPt a b S u i = if i ∈ S then a i + (b i - a i) * u i else a i := by
  simp [cornerPt]

private lemma boxPt_mem_closedBox {d : ℕ} {a b : Fin d → ℝ} (hab : ∀ i, a i ≤ b i) (k : ℕ)
    {ξ : EuclideanSpace ℝ (Fin d)} (hξ : ξ ∈ closedBox a b) (S : Finset (Fin d))
    {u : Fin d → ℝ} (hu : u ∈ unitCube d) :
    boxPt a b k ξ S u ∈ closedBox a b := by
  rw [mem_closedBox] at hξ ⊢
  intro i
  simp only [boxPt, WithLp.ofLp_toLp]
  split_ifs with h1 h2
  · obtain ⟨hu0, hu1⟩ := mem_unitCube.1 hu i
    have hba : 0 ≤ b i - a i := sub_nonneg.2 (hab i)
    exact ⟨by nlinarith, by nlinarith⟩
  · exact ⟨le_rfl, hab i⟩
  · exact hξ i

lemma cornerPt_mem_closedBox {d : ℕ} {a b : Fin d → ℝ} (hab : ∀ i, a i ≤ b i)
    (S : Finset (Fin d)) {u : Fin d → ℝ} (hu : u ∈ unitCube d) :
    cornerPt a b S u ∈ closedBox a b := by
  rw [mem_closedBox]
  intro i
  simp only [cornerPt_apply]
  split_ifs
  · obtain ⟨hu0, hu1⟩ := mem_unitCube.1 hu i
    have hba : 0 ≤ b i - a i := sub_nonneg.2 (hab i)
    exact ⟨by nlinarith, by nlinarith⟩
  · exact ⟨le_rfl, hab i⟩

private lemma continuous_boxPt {d : ℕ} (a b : Fin d → ℝ) (k : ℕ)
    (ξ : EuclideanSpace ℝ (Fin d)) (S : Finset (Fin d)) :
    Continuous (boxPt a b k ξ S) := by
  refine (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).comp (continuous_pi fun i ↦ ?_)
  split_ifs
  · exact continuous_const.add (continuous_const.mul (continuous_apply i))
  · exact continuous_const
  · exact continuous_const

lemma continuous_cornerPt {d : ℕ} (a b : Fin d → ℝ) (S : Finset (Fin d)) :
    Continuous (cornerPt a b S) := by
  refine (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).comp (continuous_pi fun i ↦ ?_)
  split_ifs
  · exact continuous_const.add (continuous_const.mul (continuous_apply i))
  · exact continuous_const

private lemma integrableOn_boxTerm {d : ℕ} (a b : Fin d → ℝ) (ξ : EuclideanSpace ℝ (Fin d))
    (S : Finset (Fin d)) {ψ : (Fin d → ℝ) → ℝ} (hψ : ContinuousOn ψ (unitCube d)) :
    IntegrableOn (fun u : Fin d → ℝ ↦
      (∏ i ∈ S, if a i + (b i - a i) * u i < ξ i then (1 : ℝ) else 0) *
        (∏ i ∈ S, (b i - a i)) * ψ u) (unitCube d) volume := by
  obtain ⟨M, hM⟩ := (isCompact_unitCube d).exists_bound_of_continuousOn hψ
  have hmeas_ind : Measurable (fun u : Fin d → ℝ ↦
      ∏ i ∈ S, if a i + (b i - a i) * u i < ξ i then (1 : ℝ) else 0) :=
    Finset.measurable_prod S fun i _ ↦ Measurable.ite
      (measurableSet_lt (measurable_const.add (measurable_const.mul (measurable_pi_apply i)))
        measurable_const) measurable_const measurable_const
  have hconst_int : IntegrableOn (fun _ : Fin d → ℝ ↦ |∏ i ∈ S, (b i - a i)| * max M 0)
      (unitCube d) volume :=
    integrableOn_const (by rw [volume_unitCube]; exact ENNReal.one_ne_top)
  refine hconst_int.mono' ((hmeas_ind.aestronglyMeasurable.mul aestronglyMeasurable_const).mul
    (hψ.aestronglyMeasurable (measurableSet_unitCube d))) ?_
  filter_upwards [ae_restrict_mem (measurableSet_unitCube d)] with u hu
  have hind_le : ‖∏ i ∈ S, if a i + (b i - a i) * u i < ξ i then (1 : ℝ) else 0‖ ≤ 1 := by
    rw [norm_prod]
    refine Finset.prod_le_one₀ (fun i _ ↦ norm_nonneg _) fun i _ ↦ ?_
    split_ifs <;> simp
  calc ‖(∏ i ∈ S, if a i + (b i - a i) * u i < ξ i then (1 : ℝ) else 0) *
        (∏ i ∈ S, (b i - a i)) * ψ u‖
      = ‖∏ i ∈ S, if a i + (b i - a i) * u i < ξ i then (1 : ℝ) else 0‖ *
          |∏ i ∈ S, (b i - a i)| * ‖ψ u‖ := by
        rw [norm_mul, norm_mul, show ‖∏ i ∈ S, (b i - a i)‖ = |∏ i ∈ S, (b i - a i)| from
          Real.norm_eq_abs _]
    _ ≤ 1 * |∏ i ∈ S, (b i - a i)| * max M 0 := by
        gcongr
        exact (hM u hu).trans (le_max_left M 0)
    _ = |∏ i ∈ S, (b i - a i)| * max M 0 := by rw [one_mul]

private lemma real_eq_integral_Icc_unit_of_hasDerivAt {a b x : ℝ} {g g' : ℝ → ℝ}
    (hab : a < b) (hx : x ∈ Set.Icc a b)
    (hderiv : ∀ t ∈ Set.Icc a b, HasDerivAt g (g' t) t)
    (hcont : ContinuousOn g' (Set.Icc a b)) :
    g x = ∫ u in Set.Icc (0 : ℝ) 1,
      (g a + (if a + (b - a) * u < x then (1 : ℝ) else 0) * ((b - a) * g' (a + (b - a) * u)))
        ∂volume := by
  have hba : 0 < b - a := sub_pos.2 hab
  let F : ℝ → ℝ := fun u ↦ (b - a) * g' (a + (b - a) * u)
  let θ : ℝ := (x - a) / (b - a)
  have hθ0 : 0 ≤ θ := div_nonneg (sub_nonneg.2 hx.1) hba.le
  have hθ1 : θ ≤ 1 := (div_le_one hba).2 (sub_le_sub_right hx.2 a)
  have hF_cont : ContinuousOn F (Set.Icc (0 : ℝ) 1) := by
    refine continuousOn_const.mul (hcont.comp
      (continuousOn_const.add (continuousOn_const.mul continuousOn_id)) fun u hu ↦ ?_)
    exact ⟨by nlinarith [hu.1, hu.2], by nlinarith [hu.1, hu.2]⟩
  have hF_int : IntegrableOn F (Set.Icc (0 : ℝ) 1) volume :=
    hF_cont.integrableOn_Icc
  have hind_eq : ∀ u : ℝ,
      (if a + (b - a) * u < x then (1 : ℝ) else 0) * F u = (Set.Iio θ).indicator F u := fun u ↦ by
    have hiff : a + (b - a) * u < x ↔ u < θ := by
      rw [lt_div_iff₀' hba]
      constructor <;> intro h <;> linarith
    by_cases h : u < θ
    · simp [h, hiff.2 h]
    · simp [h, mt hiff.1 h]
  have hint1 : IntegrableOn (fun _ : ℝ ↦ g a) (Set.Icc (0 : ℝ) 1) volume :=
    integrableOn_const (by simp [Real.volume_Icc])
  have hint2 : IntegrableOn
      (fun u : ℝ ↦ (if a + (b - a) * u < x then (1 : ℝ) else 0) * F u)
      (Set.Icc (0 : ℝ) 1) volume := by
    simp_rw [hind_eq]
    exact hF_int.indicator measurableSet_Iio
  rw [integral_add hint1 hint2, setIntegral_const, Real.volume_real_Icc_of_le zero_le_one,
    sub_zero, one_smul]
  simp_rw [hind_eq]
  rw [setIntegral_indicator measurableSet_Iio]
  have hinter : Set.Icc (0 : ℝ) 1 ∩ Set.Iio θ = Set.Ico (0 : ℝ) θ := by
    ext u
    simp only [Set.mem_inter_iff, Set.mem_Icc, Set.mem_Iio, Set.mem_Ico]
    constructor
    · rintro ⟨⟨h1, _⟩, h2⟩; exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨⟨h1, h2.le.trans hθ1⟩, h2⟩
  rw [hinter, integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le hθ0]
  have hcomp_deriv : ∀ u ∈ Set.uIcc (0 : ℝ) θ,
      HasDerivAt (fun s : ℝ ↦ g (a + (b - a) * s)) (F u) u := fun u hu ↦ by
    rw [Set.uIcc_of_le hθ0] at hu
    have hmem : a + (b - a) * u ∈ Set.Icc a b :=
      ⟨by nlinarith [hu.1, hu.2], by nlinarith [hu.1, hu.2, hθ1]⟩
    have hlin : HasDerivAt (fun s : ℝ ↦ a + (b - a) * s) (b - a) u := by
      simpa using ((hasDerivAt_id u).const_mul (b - a)).const_add a
    have h := (hderiv _ hmem).comp u hlin
    rw [show F u = g' (a + (b - a) * u) * (b - a) by dsimp [F]; ring]
    exact h
  have hF_ii : IntervalIntegrable F volume 0 θ :=
    (hF_cont.mono (Set.Icc_subset_Icc_right hθ1)).intervalIntegrable_of_Icc hθ0
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hcomp_deriv hF_ii]
  have hθ_val : a + (b - a) * θ = x := by
    dsimp [θ]
    field_simp [hba.ne']
    ring
  simp [hθ_val]

private lemma hasDerivAt_update_coord {d : ℕ} {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U)
    {ψ : EuclideanSpace ℝ (Fin d) → ℝ} (hψ : ContDiffOn ℝ (1 : ℕ) ψ U)
    (x : EuclideanSpace ℝ (Fin d)) (j : Fin d) {t : ℝ}
    (ht : WithLp.toLp 2 (Function.update x.ofLp j t) ∈ U) :
    HasDerivAt (fun s : ℝ ↦ ψ (WithLp.toLp 2 (Function.update x.ofLp j s)))
      (partialDerivEuc j ψ (WithLp.toLp 2 (Function.update x.ofLp j t))) t := by
  have hupd : ∀ s : ℝ, WithLp.toLp 2 (Function.update x.ofLp j s) =
      x + (s - x j) • EuclideanSpace.single j (1 : ℝ) := fun s ↦ by
    ext i
    by_cases hi : i = j
    · subst hi; simp
    · simp [hi]
  have hdiff : DifferentiableAt ℝ ψ (WithLp.toLp 2 (Function.update x.ofLp j t)) :=
    (hψ.differentiableOn (by norm_num) _ ht).differentiableAt (hU.mem_nhds ht)
  have hline : HasDerivAt (fun s : ℝ ↦ x + (s - x j) • EuclideanSpace.single j (1 : ℝ))
      (EuclideanSpace.single j (1 : ℝ)) t := by
    simpa using (((hasDerivAt_id t).sub_const (x j)).smul_const
      (EuclideanSpace.single j (1 : ℝ))).const_add x
  have hcomp := hdiff.hasFDerivAt.comp_hasDerivAt t (by simpa only [← hupd] using hline)
  simpa only [Function.comp_def, hupd, partialDerivEuc_apply] using hcomp

private def prefixFinset (d k : ℕ) : Finset (Fin d) :=
  Finset.univ.filter fun i : Fin d ↦ i.val < k

private lemma real_box_ftc_prefix {d : ℕ} {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U)
    {a b : Fin d → ℝ} (hab : ∀ i, a i < b i) (hbox : closedBox a b ⊆ U)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : ContDiffOn ℝ (d : ℕ) φ U)
    {ξ : EuclideanSpace ℝ (Fin d)} (hξ : ξ ∈ closedBox a b) :
    ∀ k : ℕ, k ≤ d →
      φ ξ = ∫ u in unitCube d,
        ∑ S ∈ (prefixFinset d k).powerset,
          (∏ i ∈ S, if a i + (b i - a i) * u i < ξ i then (1 : ℝ) else 0) *
          (∏ i ∈ S, (b i - a i)) *
          multiIndexPartialDerivEuc (indMultiIndex S) φ (boxPt a b k ξ S u) ∂volume := by
  intro k hk
  induction k with
  | zero =>
    have hp0 : prefixFinset d 0 = ∅ := by
      ext i
      simp [prefixFinset]
    have hpt0 : ∀ u, boxPt a b 0 ξ ∅ u = ξ := fun u ↦ by
      ext i
      simp [boxPt]
    simp only [hp0, Finset.powerset_empty, Finset.sum_singleton, Finset.prod_empty, one_mul,
      indMultiIndex_empty, multiIndexPartialDerivEuc_zero, hpt0]
    rw [setIntegral_const, volume_real_unitCube, one_smul]
  | succ k ih =>
    cases d with
    | zero => omega
    | succ n =>
      have hk' : k ≤ n + 1 := Nat.le_of_succ_le hk
      let j : Fin (n + 1) := ⟨k, hk⟩
      have hterm_int : ∀ (m : ℕ) (S : Finset (Fin (n + 1))),
          IntegrableOn (fun u : Fin (n + 1) → ℝ ↦
            (∏ i ∈ S, if a i + (b i - a i) * u i < ξ i then (1 : ℝ) else 0) *
            (∏ i ∈ S, (b i - a i)) *
            multiIndexPartialDerivEuc (indMultiIndex S) φ (boxPt a b m ξ S u))
            (unitCube (n + 1)) volume := fun m S ↦ by
        refine integrableOn_boxTerm a b ξ S ?_
        exact ((contDiffOn_multiIndexPartialDerivEuc_indMultiIndex hU hφ S).continuousOn).comp
          (continuous_boxPt a b m ξ S).continuousOn fun u hu ↦
            hbox (boxPt_mem_closedBox (fun i ↦ (hab i).le) m hξ S hu)
      have hstep : ∀ S ∈ (prefixFinset (n + 1) k).powerset,
          ∫ u in unitCube (n + 1),
            (∏ i ∈ S, if a i + (b i - a i) * u i < ξ i then (1 : ℝ) else 0) *
            (∏ i ∈ S, (b i - a i)) *
            multiIndexPartialDerivEuc (indMultiIndex S) φ (boxPt a b k ξ S u) ∂volume =
          (∫ u in unitCube (n + 1),
            (∏ i ∈ S, if a i + (b i - a i) * u i < ξ i then (1 : ℝ) else 0) *
            (∏ i ∈ S, (b i - a i)) *
            multiIndexPartialDerivEuc (indMultiIndex S) φ (boxPt a b (k + 1) ξ S u) ∂volume) +
          (∫ u in unitCube (n + 1),
            (∏ i ∈ insert j S, if a i + (b i - a i) * u i < ξ i then (1 : ℝ) else 0) *
            (∏ i ∈ insert j S, (b i - a i)) *
            multiIndexPartialDerivEuc (indMultiIndex (insert j S)) φ
              (boxPt a b (k + 1) ξ (insert j S) u) ∂volume) := fun S hS ↦ by
        have hSsub : ∀ i ∈ S, i.val < k := fun i hi ↦
          (Finset.mem_filter.1 (Finset.mem_powerset.1 hS hi)).2
        have hSj : ∀ i ∈ S, i < j := fun i hi ↦ hSsub i hi
        have hjS : j ∉ S := fun h ↦ lt_irrefl k (hSsub j h)
        have hScard : S.card ≤ k := by
          calc S.card ≤ (prefixFinset (n + 1) k).card :=
                Finset.card_le_card (Finset.mem_powerset.1 hS)
            _ ≤ k := by
                have hbij : (prefixFinset (n + 1) k).card ≤ (Finset.range k).card := by
                  refine Finset.card_le_card_of_injOn Fin.val (fun i hi ↦ ?_) (fun _ _ _ _ h ↦
                    Fin.ext h)
                  exact Finset.mem_range.2 (Finset.mem_filter.1 hi).2
                simpa using hbij
        have hψ_cd : ContDiffOn ℝ (1 : ℕ)
            (multiIndexPartialDerivEuc (indMultiIndex S) φ) U :=
          (contDiffOn_multiIndexPartialDerivEuc_indMultiIndex hU hφ S).of_le
            (by exact_mod_cast (show 1 ≤ (n + 1) - S.card by omega))
        have hdψ_cont : ContinuousOn
            (multiIndexPartialDerivEuc (indMultiIndex (insert j S)) φ) U :=
          (contDiffOn_multiIndexPartialDerivEuc_indMultiIndex hU hφ (insert j S)).continuousOn
        have hadd_int : IntegrableOn (fun u : Fin (n + 1) → ℝ ↦
            (∏ i ∈ S, if a i + (b i - a i) * u i < ξ i then (1 : ℝ) else 0) *
              (∏ i ∈ S, (b i - a i)) *
              multiIndexPartialDerivEuc (indMultiIndex S) φ (boxPt a b (k + 1) ξ S u) +
            (∏ i ∈ insert j S, if a i + (b i - a i) * u i < ξ i then (1 : ℝ) else 0) *
              (∏ i ∈ insert j S, (b i - a i)) *
              multiIndexPartialDerivEuc (indMultiIndex (insert j S)) φ
                (boxPt a b (k + 1) ξ (insert j S) u)) (unitCube (n + 1)) volume :=
          (hterm_int (k + 1) S).add (hterm_int (k + 1) (insert j S))
        rw [← integral_add (hterm_int (k + 1) S) (hterm_int (k + 1) (insert j S)),
          setIntegral_unitCube_piFinSuccAbove j (hterm_int k S),
          setIntegral_unitCube_piFinSuccAbove j hadd_int]
        refine setIntegral_congr_fun (measurableSet_unitCube n) fun v hv ↦ ?_
        let u0 : Fin (n + 1) → ℝ := Fin.insertNth j 0 v
        have hu0 : u0 ∈ unitCube (n + 1) := by
          rw [mem_unitCube, Fin.forall_iff_succAbove j]
          exact ⟨by simp [u0], fun r ↦ by simpa [u0] using mem_unitCube.1 hv r⟩
        have hprod_indep : ∀ t : ℝ,
            (∏ i ∈ S, if a i + (b i - a i) *
                (Fin.insertNth j t v : Fin (n + 1) → ℝ) i < ξ i then (1 : ℝ) else 0) =
            (∏ i ∈ S, if a i + (b i - a i) * u0 i < ξ i then (1 : ℝ) else 0) := fun t ↦ by
          refine Finset.prod_congr rfl fun i hi ↦ ?_
          have hne : i ≠ j := (hSj i hi).ne
          obtain ⟨r, rfl⟩ := Fin.exists_succAbove_eq hne
          simp [u0]
        have hbox_indep : ∀ t : ℝ,
            boxPt a b k ξ S (Fin.insertNth j t v) = boxPt a b k ξ S u0 := fun t ↦ by
          ext i
          simp only [boxPt, WithLp.ofLp_toLp]
          split_ifs with h1 h2
          · have hne : i ≠ j := Fin.ne_of_lt h1
            obtain ⟨r, rfl⟩ := Fin.exists_succAbove_eq hne
            simp [u0]
          · rfl
          · rfl
        have hLHS_const : ∫ t in Set.Icc (0 : ℝ) 1,
            (∏ i ∈ S, if a i + (b i - a i) *
              (Fin.insertNth j t v : Fin (n + 1) → ℝ) i < ξ i then (1 : ℝ) else 0) *
            (∏ i ∈ S, (b i - a i)) *
            multiIndexPartialDerivEuc (indMultiIndex S) φ
              (boxPt a b k ξ S (Fin.insertNth j t v)) ∂volume =
            (∏ i ∈ S, if a i + (b i - a i) * u0 i < ξ i then (1 : ℝ) else 0) *
            (∏ i ∈ S, (b i - a i)) *
            multiIndexPartialDerivEuc (indMultiIndex S) φ (boxPt a b k ξ S u0) := by
          simp_rw [hprod_indep, hbox_indep]
          rw [setIntegral_const, Real.volume_real_Icc_of_le zero_le_one, sub_zero, one_smul]
        rw [hLHS_const]
        let x0 : EuclideanSpace ℝ (Fin (n + 1)) := boxPt a b k ξ S u0
        have hx0_upd : ∀ s : ℝ, s ∈ Set.Icc (a j) (b j) →
            WithLp.toLp 2 (Function.update x0.ofLp j s) ∈ U := fun s hs ↦ by
          refine hbox ?_
          rw [mem_closedBox]
          intro i
          by_cases hij : i = j
          · subst hij; simpa using hs
          · have hx0_mem := mem_closedBox.1 (boxPt_mem_closedBox (fun r ↦ (hab r).le) k hξ S hu0) i
            simpa [hij] using hx0_mem
        have hupd_self : WithLp.toLp 2 (Function.update x0.ofLp j (ξ j)) = x0 := by
          ext i
          by_cases hij : i = j
          · subst hij; simp [x0, boxPt, j]
          · simp [hij]
        have hupd_lo : ∀ t : ℝ,
            WithLp.toLp 2 (Function.update x0.ofLp j (a j)) =
              boxPt a b (k + 1) ξ S (Fin.insertNth j t v) := fun t ↦ by
          ext i
          by_cases hij : i = j
          · subst hij; simp [boxPt, j, hjS]
          · simp only [WithLp.ofLp_toLp, Function.update_of_ne hij, x0, boxPt]
            have hiff : i.val < k ↔ i.val < k + 1 := by
              have : i.val ≠ k := fun h ↦ hij (Fin.ext h)
              omega
            by_cases hlt : i.val < k
            · obtain ⟨r, rfl⟩ := Fin.exists_succAbove_eq hij
              simp [hlt, hiff.1 hlt, u0]
            · simp [hlt, mt hiff.2 hlt]
        have hupd_hi : ∀ t : ℝ,
            WithLp.toLp 2 (Function.update x0.ofLp j (a j + (b j - a j) * t)) =
              boxPt a b (k + 1) ξ (insert j S) (Fin.insertNth j t v) := fun t ↦ by
          ext i
          by_cases hij : i = j
          · subst hij; simp [boxPt, j]
          · simp only [WithLp.ofLp_toLp, Function.update_of_ne hij, x0, boxPt,
              Finset.mem_insert, hij, false_or]
            have hiff : i.val < k ↔ i.val < k + 1 := by
              have : i.val ≠ k := fun h ↦ hij (Fin.ext h)
              omega
            by_cases hlt : i.val < k
            · obtain ⟨r, rfl⟩ := Fin.exists_succAbove_eq hij
              simp [hlt, hiff.1 hlt, u0]
            · simp [hlt, mt hiff.2 hlt]
        have h1d := real_eq_integral_Icc_unit_of_hasDerivAt (hab j) (mem_closedBox.1 hξ j)
          (g := fun s : ℝ ↦ multiIndexPartialDerivEuc (indMultiIndex S) φ
            (WithLp.toLp 2 (Function.update x0.ofLp j s)))
          (g' := fun s : ℝ ↦ multiIndexPartialDerivEuc (indMultiIndex (insert j S)) φ
            (WithLp.toLp 2 (Function.update x0.ofLp j s)))
          (fun s hs ↦ by
            rw [multiIndexPartialDerivEuc_indMultiIndex_insert j S hSj]
            exact hasDerivAt_update_coord hU hψ_cd x0 j (hx0_upd s hs))
          (by
            refine hdψ_cont.comp ?_ hx0_upd
            refine ((PiLp.continuous_toLp 2 (fun _ : Fin (n + 1) ↦ ℝ)).comp
              (continuous_pi fun i ↦ ?_)).continuousOn
            by_cases hij : i = j
            · subst hij; simp only [Function.update_self]; exact continuous_id
            · simpa [hij] using continuous_const)
        rw [hupd_self] at h1d
        rw [h1d, ← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Icc fun t _ ↦ ?_
        rw [hupd_lo t, hupd_hi t, Finset.prod_insert hjS, Finset.prod_insert hjS,
          Fin.insertNth_apply_same, hprod_indep t]
        ring
      have hpref_succ : prefixFinset (n + 1) (k + 1) = insert j (prefixFinset (n + 1) k) := by
        ext i
        simp only [prefixFinset, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff, j]
        omega
      have hj_not_pref : j ∉ prefixFinset (n + 1) k := by
        simp [prefixFinset, j]
      rw [ih hk', integral_finsetSum _ fun S _ ↦ hterm_int k S]
      rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib,
        ← integral_finsetSum _ fun S _ ↦ hterm_int (k + 1) S,
        ← integral_finsetSum _ fun S _ ↦ hterm_int (k + 1) (insert j S),
        ← integral_add (integrable_finsetSum _ fun S _ ↦ hterm_int (k + 1) S)
          (integrable_finsetSum _ fun S _ ↦ hterm_int (k + 1) (insert j S))]
      refine setIntegral_congr_fun (measurableSet_unitCube (n + 1)) fun u _ ↦ ?_
      rw [hpref_succ, Finset.powerset_insert, Finset.sum_union]
      · congr 1
        rw [Finset.sum_image]
        intro S₁ hS₁ S₂ hS₂ heq
        have hj1 : j ∉ S₁ := fun h ↦ hj_not_pref (Finset.mem_powerset.1 hS₁ h)
        have hj2 : j ∉ S₂ := fun h ↦ hj_not_pref (Finset.mem_powerset.1 hS₂ h)
        have := congrArg (fun T ↦ T.erase j) heq
        simpa [Finset.erase_insert hj1, Finset.erase_insert hj2] using this
      · rw [Finset.disjoint_left]
        intro T hT1 hT2
        obtain ⟨S, _, rfl⟩ := Finset.mem_image.1 hT2
        exact hj_not_pref (Finset.mem_powerset.1 hT1 (Finset.mem_insert_self j S))

/-- $d$-dimensional fundamental theorem of calculus on a closed box $[a, b] \subseteq U$ for any
complex $C^d$ function $m : \mathbb{R}^d \to \mathbb{C}$. -/
theorem complex_box_ftc {d : ℕ} {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U)
    {a b : Fin d → ℝ} (hab : ∀ i, a i < b i) (hbox : closedBox a b ⊆ U)
    {m : EuclideanSpace ℝ (Fin d) → ℂ} (hm : ContDiffOn ℝ (d : ℕ) m U)
    {ξ : EuclideanSpace ℝ (Fin d)} (hξ : ξ ∈ closedBox a b) :
    m ξ = ∫ u in unitCube d,
      ∑ S : Finset (Fin d),
        (∏ i ∈ S, if a i + (b i - a i) * u i < ξ i then (1 : ℂ) else 0) *
        (∏ i ∈ S, ((b i - a i : ℝ) : ℂ)) *
        complexMultiIndexPartialDeriv (indMultiIndex S) m (cornerPt a b S u) ∂volume := by
  have hre_cd : ContDiffOn ℝ (d : ℕ) (fun y ↦ (m y).re) U :=
    Complex.reCLM.contDiff.comp_contDiffOn hm
  have him_cd : ContDiffOn ℝ (d : ℕ) (fun y ↦ (m y).im) U :=
    Complex.imCLM.contDiff.comp_contDiffOn hm
  have hpref_d : prefixFinset d d = Finset.univ := by
    ext i
    simp [prefixFinset]
  have hbox_d : ∀ S u, boxPt a b d ξ S u = cornerPt a b S u := fun S u ↦ by
    ext i
    simp [boxPt, cornerPt]
  have hre := real_box_ftc_prefix hU hab hbox hre_cd hξ d le_rfl
  have him := real_box_ftc_prefix hU hab hbox him_cd hξ d le_rfl
  simp only [hpref_d, Finset.powerset_univ, hbox_d] at hre him
  have hint_c : ∀ f : EuclideanSpace ℝ (Fin d) → ℝ, ContDiffOn ℝ (d : ℕ) f U →
      IntegrableOn (fun u : Fin d → ℝ ↦
        ∑ S : Finset (Fin d),
          (∏ i ∈ S, if a i + (b i - a i) * u i < ξ i then (1 : ℝ) else 0) *
          (∏ i ∈ S, (b i - a i)) *
          multiIndexPartialDerivEuc (indMultiIndex S) f (cornerPt a b S u))
        (unitCube d) volume := fun f hf ↦ by
    refine integrable_finsetSum _ fun S _ ↦ integrableOn_boxTerm a b ξ S ?_
    exact ((contDiffOn_multiIndexPartialDerivEuc_indMultiIndex hU hf S).continuousOn).comp
      (continuous_cornerPt a b S).continuousOn fun u hu ↦
        hbox (cornerPt_mem_closedBox (fun i ↦ (hab i).le) S hu)
  have hcast_re : ((∫ u in unitCube d,
      ∑ S : Finset (Fin d),
        (∏ i ∈ S, if a i + (b i - a i) * u i < ξ i then (1 : ℝ) else 0) *
        (∏ i ∈ S, (b i - a i)) *
        multiIndexPartialDerivEuc (indMultiIndex S) (fun y ↦ (m y).re) (cornerPt a b S u) ∂volume :
      ℝ) : ℂ) =
      ∫ u in unitCube d, ((∑ S : Finset (Fin d),
        (∏ i ∈ S, if a i + (b i - a i) * u i < ξ i then (1 : ℝ) else 0) *
        (∏ i ∈ S, (b i - a i)) *
        multiIndexPartialDerivEuc (indMultiIndex S) (fun y ↦ (m y).re) (cornerPt a b S u) : ℝ) :
        ℂ) ∂volume := by
    simpa only [Complex.ofRealCLM_apply] using
      (Complex.ofRealCLM.integral_comp_comm (hint_c _ hre_cd)).symm
  have hcast_im : ((∫ u in unitCube d,
      ∑ S : Finset (Fin d),
        (∏ i ∈ S, if a i + (b i - a i) * u i < ξ i then (1 : ℝ) else 0) *
        (∏ i ∈ S, (b i - a i)) *
        multiIndexPartialDerivEuc (indMultiIndex S) (fun y ↦ (m y).im) (cornerPt a b S u) ∂volume :
      ℝ) : ℂ) =
      ∫ u in unitCube d, ((∑ S : Finset (Fin d),
        (∏ i ∈ S, if a i + (b i - a i) * u i < ξ i then (1 : ℝ) else 0) *
        (∏ i ∈ S, (b i - a i)) *
        multiIndexPartialDerivEuc (indMultiIndex S) (fun y ↦ (m y).im) (cornerPt a b S u) : ℝ) :
        ℂ) ∂volume := by
    simpa only [Complex.ofRealCLM_apply] using
      (Complex.ofRealCLM.integral_comp_comm (hint_c _ him_cd)).symm
  have hint_re_c : IntegrableOn (fun u : Fin d → ℝ ↦ ((∑ S : Finset (Fin d),
      (∏ i ∈ S, if a i + (b i - a i) * u i < ξ i then (1 : ℝ) else 0) *
      (∏ i ∈ S, (b i - a i)) *
      multiIndexPartialDerivEuc (indMultiIndex S) (fun y ↦ (m y).re) (cornerPt a b S u) : ℝ) : ℂ))
      (unitCube d) volume :=
    Complex.ofRealCLM.integrable_comp (hint_c _ hre_cd)
  have hint_im_c : IntegrableOn (fun u : Fin d → ℝ ↦ Complex.I * ((∑ S : Finset (Fin d),
      (∏ i ∈ S, if a i + (b i - a i) * u i < ξ i then (1 : ℝ) else 0) *
      (∏ i ∈ S, (b i - a i)) *
      multiIndexPartialDerivEuc (indMultiIndex S) (fun y ↦ (m y).im) (cornerPt a b S u) : ℝ) : ℂ))
      (unitCube d) volume :=
    (Complex.ofRealCLM.integrable_comp (hint_c _ him_cd)).const_mul Complex.I
  calc m ξ = ((m ξ).re : ℂ) + Complex.I * ((m ξ).im : ℂ) := by
        simpa [mul_comm] using (Complex.re_add_im (m ξ)).symm
    _ = (∫ u in unitCube d, ((∑ S : Finset (Fin d),
          (∏ i ∈ S, if a i + (b i - a i) * u i < ξ i then (1 : ℝ) else 0) *
          (∏ i ∈ S, (b i - a i)) *
          multiIndexPartialDerivEuc (indMultiIndex S) (fun y ↦ (m y).re)
            (cornerPt a b S u) : ℝ) : ℂ) ∂volume) +
        ∫ u in unitCube d, Complex.I * ((∑ S : Finset (Fin d),
          (∏ i ∈ S, if a i + (b i - a i) * u i < ξ i then (1 : ℝ) else 0) *
          (∏ i ∈ S, (b i - a i)) *
          multiIndexPartialDerivEuc (indMultiIndex S) (fun y ↦ (m y).im)
            (cornerPt a b S u) : ℝ) : ℂ) ∂volume := by
        rw [hre, him, hcast_re, hcast_im, integral_const_mul]
    _ = ∫ u in unitCube d,
          ∑ S : Finset (Fin d),
            (∏ i ∈ S, if a i + (b i - a i) * u i < ξ i then (1 : ℂ) else 0) *
            (∏ i ∈ S, ((b i - a i : ℝ) : ℂ)) *
            complexMultiIndexPartialDeriv (indMultiIndex S) m (cornerPt a b S u) ∂volume := by
        rw [← integral_add hint_re_c hint_im_c]
        refine setIntegral_congr_fun (measurableSet_unitCube d) fun u _ ↦ ?_
        rw [Complex.ofReal_sum, Complex.ofReal_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun S _ ↦ ?_
        simp only [Complex.ofReal_mul, Complex.ofReal_prod, apply_ite Complex.ofReal,
          Complex.ofReal_one, Complex.ofReal_zero, complexMultiIndexPartialDeriv_def]
        ring

end BoxFTC

end TauCeti.PDE
