module

public import PaperLib.GroupTheory.Growth.Basic
public import PaperLib.GroupTheory.AsymptoticRigidity.LowerCentralRank
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import PaperLib.GroupTheory.Growth.TwoStepModel
import PaperLib.GroupTheory.Growth.TwoStepBall
import PaperLib.GroupTheory.QuotientGroup.Saturation
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Group.LIntegral
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Sharp $O(n^{d - 1})$ Spherical-Growth Upper Bound for Step-$\le 2$ Nilpotent Groups

This module proves the sharp Stoll / Breuillard–Le Donne spherical-growth upper bound
$\sigma_S(n) \le C_2 n^{d - 1}$ for every finitely generated torsion-free nilpotent group of step
at most $2$ (`PaperLib.GroupTheory.Growth.sphericalGrowth_twoStep_upper`), directly under standard
Lean axioms.

Using the discrete 2-step Lie embedding (`TwoStepModel`) and the continuous ball and constant-width
discrete-continuous sandwich (`TwoStepBall`), we establish central commutator realization, box
containment, the dilation inclusion
$\delta_{(R-C)/R}(B_R^{\mathrm{cont}}) \subseteq B_{R - C + A\sqrt{C}}^{\mathrm{cont}}$,
measure-preserving left translation and dilation Jacobian formulas, and the resulting Lebesgue
volume shell bound for $|S_S(n)|$.

## Main declarations

* `PaperLib.GroupTheory.Growth.sphericalGrowth_twoStep_upper`: for a finitely generated
  torsion-free group $G = \langle S \rangle$ with $\gamma_3(G) = 1$ and Bass–Guivarc'h degree
  $d = D_{\mathrm{BG}}(G, 2) \ge 1$, there exists $C_2 > 0$ such that
  $\sigma_S(n) \le C_2 n^{d - 1}$ for all $n \ge 1$.

## References

- M. Stoll, *On the asymptotics of the growth of 2-step nilpotent groups*,
  J. London Math. Soc. (2) 58(1) (1998), 38–48.
- E. Breuillard and E. Le Donne, *On the rate of convergence to the asymptotic cone for nilpotent
  groups and subFinsler geometry*, Proc. Natl. Acad. Sci. USA 110(48) (2013), 19220–19226.
-/

public section

open scoped BigOperators Pointwise commutatorElement

namespace PaperLib.GroupTheory.Growth

section DilationAndVolume

/-! ### Commutator Realization, Dilation Inclusion, and Volume Comparison -/

private def dilation {a b : ℕ} (t : ℝ) :
    ((Fin a → ℝ) × (Fin b → ℝ)) →ₗ[ℝ] ((Fin a → ℝ) × (Fin b → ℝ)) :=
  LinearMap.prodMap (t • LinearMap.id) ((t ^ 2) • LinearMap.id)

private lemma contBall_mul {a b k : ℕ} {L : TwoStepLaw a b}
    {e : Fin k → (Fin a → ℝ)} {z : Fin k → (Fin b → ℝ)} {R₁ R₂ : ℝ} {x₁ x₂}
    (h₁ : x₁ ∈ contBall L e z R₁) (h₂ : x₂ ∈ contBall L e z R₂) :
    L.mul x₁ x₂ ∈ contBall L e z (R₁ + R₂) := by
  obtain ⟨l₁, h1nn, h1c, rfl⟩ := h₁
  obtain ⟨l₂, h2nn, h2c, rfl⟩ := h₂
  refine ⟨l₁ ++ l₂, fun p hp ↦ (List.mem_append.mp hp).elim (h1nn p) (h2nn p), ?_,
    evalCont_append L e z l₁ l₂⟩
  rw [contCost_append]; linarith

private lemma contBall_mono {a b k : ℕ} {L : TwoStepLaw a b}
    {e : Fin k → (Fin a → ℝ)} {z : Fin k → (Fin b → ℝ)} {R₁ R₂ : ℝ} (hR : R₁ ≤ R₂) :
    contBall L e z R₁ ⊆ contBall L e z R₂ := by
  rintro x ⟨l, hnn, hc, rfl⟩; exact ⟨l, hnn, hc.trans hR, rfl⟩

private lemma exists_comm_contBall {G : Type*} [Group G] [DecidableEq G]
    (E : TwoStepEmbedding G) {S : Finset G} (hS : Subgroup.closure (S : Set G) = ⊤)
    {k : ℕ} (τ : Fin k ≃ Group.symmUnitFinset S) :
    ∃ A_z : ℝ, 0 ≤ A_z ∧ ∀ (B : ℝ), 0 ≤ B → ∀ v : Fin E.b → ℝ, (∀ β, |v β| ≤ B) →
      ((0 : Fin E.a → ℝ), v) ∈
        contBall E.law (fun i ↦ (E.Φ (τ i).val).1) (fun i ↦ (E.Φ (τ i).val).2)
            (A_z * Real.sqrt B) := by
  let e : Fin k → (Fin E.a → ℝ) := fun i ↦ (E.Φ (τ i).val).1
  let z : Fin k → (Fin E.b → ℝ) := fun i ↦ (E.Φ (τ i).val).2
  have hinv_idx : ∀ i : Fin k, ∃ i' : Fin k, e i' = -e i ∧ z i' = -z i := fun i ↦ by
    have hmem : (τ i).val⁻¹ ∈ Group.symmUnitFinset S := by
      have hi := Group.mem_symmUnitFinset_iff.mp (τ i).property
      rw [Group.mem_symmUnitFinset_iff]
      rcases hi with h | h | h
      · exact Or.inr (Or.inl (by simpa using h))
      · exact Or.inl h
      · exact Or.inr (Or.inr (by simp [h]))
    refine ⟨τ.symm ⟨(τ i).val⁻¹, hmem⟩, ?_, ?_⟩ <;>
      simp [e, z, E.map_inv, TwoStepLaw.inv_def]
  choose invIdx hinv_e hinv_z using hinv_idx
  let φ : (Fin k × Fin k → ℝ) →ₗ[ℝ] (Fin E.b → ℝ) :=
    { toFun := fun c ↦ ∑ p : Fin k × Fin k, c p • E.law.ω (e p.1) (e p.2)
      map_add' := fun c₁ c₂ ↦ by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun r c ↦ by simp [Finset.smul_sum, smul_smul] }
  have hφ_surj : Function.Surjective φ := by
    rw [← LinearMap.range_eq_top, eq_top_iff, ← E.span_comm S hS, Submodule.span_le]
    rintro _ ⟨⟨⟨s₁, hs₁⟩, ⟨s₂, hs₂⟩⟩, rfl⟩
    let i₁ : Fin k := τ.symm ⟨s₁, Group.mem_symmUnitFinset_iff.mpr (Or.inl hs₁)⟩
    let i₂ : Fin k := τ.symm ⟨s₂, Group.mem_symmUnitFinset_iff.mpr (Or.inl hs₂)⟩
    refine ⟨Pi.single (i₁, i₂) (1 : ℝ), ?_⟩
    simp [φ, e, i₁, i₂]
  obtain ⟨ψ, hψ⟩ :=
    LinearMap.exists_rightInverse_of_surjective φ (LinearMap.range_eq_top.mpr hφ_surj)
  let M_ψ : ℝ := ∑ p : Fin k × Fin k, ∑ β : Fin E.b, |ψ (Pi.single β 1) p|
  have hMψ_nn : 0 ≤ M_ψ :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hψ_bd : ∀ (B : ℝ), 0 ≤ B → ∀ (v : Fin E.b → ℝ), (∀ β, |v β| ≤ B) →
      ∀ p, |ψ v p| ≤ M_ψ * B := by
    intro B hB v hv p
    have hv_eq : v = ∑ β : Fin E.b, v β • Pi.single β (1 : ℝ) := by
      ext β'; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hv_eq, map_sum]
    simp only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ β : Fin E.b, |v β * ψ (Pi.single β 1) p|
        ≤ ∑ β : Fin E.b, B * |ψ (Pi.single β 1) p| := Finset.sum_le_sum fun β _ ↦ by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hv β) (abs_nonneg _)
      _ = (∑ β : Fin E.b, |ψ (Pi.single β 1) p|) * B := by rw [← Finset.mul_sum, mul_comm]
      _ ≤ M_ψ * B := mul_le_mul_of_nonneg_right
          (Finset.single_le_sum (f := fun q ↦ ∑ β : Fin E.b, |ψ (Pi.single β 1) q|)
            (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ p)) hB
  have hsingle_comm : ∀ (i j : Fin k) (c : ℝ),
      ((0 : Fin E.a → ℝ), c • E.law.ω (e i) (e j)) ∈
        contBall E.law e z (4 * Real.sqrt |c|) := by
    intro i j c
    set s : ℝ := Real.sqrt |c|
    have hs_nn : 0 ≤ s := Real.sqrt_nonneg _
    have hs_sq : s * s = |c| := Real.mul_self_sqrt (abs_nonneg c)
    have h4 (a' b' : Fin k) :
        evalCont E.law e z [(a', s), (b', s), (invIdx a', s), (invIdx b', s)] =
          (0, (s * s) • E.law.ω (e a') (e b')) := by
      simp only [evalCont_cons, evalCont_nil, E.law.mul_zero, hinv_e, hinv_z, smul_neg]
      have hL := E.law.comm_eq (s • e a', s • z a') (s • e b', s • z b')
      simp only [TwoStepLaw.inv_def] at hL
      rw [← E.law.mul_assoc, ← E.law.mul_assoc, hL]
      simp [map_smul, smul_smul]
    by_cases hc : 0 ≤ c
    · refine ⟨[(i, s), (j, s), (invIdx i, s), (invIdx j, s)], ?_, ?_, ?_⟩
      · intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl <;> exact hs_nn
      · simp only [contCost_def, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; linarith
      · rw [h4 i j, hs_sq, abs_of_nonneg hc]
    · refine ⟨[(j, s), (i, s), (invIdx j, s), (invIdx i, s)], ?_, ?_, ?_⟩
      · intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl <;> exact hs_nn
      · simp only [contCost_def, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; linarith
      · rw [h4 j i, hs_sq, abs_of_neg (not_le.mp hc), E.law.skew_symm (e j) (e i),
          smul_neg, neg_smul]
  refine ⟨4 * (k * k : ℝ) * Real.sqrt M_ψ, by positivity, fun B hB v hv ↦ ?_⟩
  have hsum_mem : ∀ (F : Finset (Fin k × Fin k)),
      ((0 : Fin E.a → ℝ), ∑ p ∈ F, ψ v p • E.law.ω (e p.1) (e p.2)) ∈
        contBall E.law e z (∑ p ∈ F, 4 * Real.sqrt |ψ v p|) := by
    intro F
    classical
    induction F using Finset.induction with
    | empty =>
      exact ⟨[], by simp, by simp [contCost_def], by simp [evalCont_nil]⟩
    | @insert p s hp ih =>
      rw [Finset.sum_insert hp, Finset.sum_insert hp]
      have hmul := contBall_mul (hsingle_comm p.1 p.2 (ψ v p)) ih
      simpa [E.law.central_mul] using hmul
  have hv_eq : v = ∑ p : Fin k × Fin k, ψ v p • E.law.ω (e p.1) (e p.2) := by
    have := LinearMap.congr_fun hψ v
    simpa [φ] using this.symm
  rw [hv_eq]
  refine contBall_mono ?_ (hsum_mem Finset.univ)
  calc ∑ p : Fin k × Fin k, 4 * Real.sqrt |ψ v p|
      ≤ ∑ _ : Fin k × Fin k, 4 * Real.sqrt (M_ψ * B) :=
        Finset.sum_le_sum fun p _ ↦ mul_le_mul_of_nonneg_left
          (Real.sqrt_le_sqrt (hψ_bd B hB v hv p)) (by positivity)
    _ = (k * k : ℝ) * (4 * Real.sqrt (M_ψ * B)) := by simp [mul_assoc]
    _ = 4 * (k * k : ℝ) * Real.sqrt M_ψ * Real.sqrt B := by
        rw [Real.sqrt_mul hMψ_nn B]; ring

private lemma exists_box_subset_contBall {G : Type*} [Group G] [DecidableEq G]
    (E : TwoStepEmbedding G) {S : Finset G} (hS : Subgroup.closure (S : Set G) = ⊤)
    {k : ℕ} (τ : Fin k ≃ Group.symmUnitFinset S) (ε δ : ℝ) (hε : 0 ≤ ε) (hδ : 0 ≤ δ) :
    ∃ K_U : ℝ, 0 ≤ K_U ∧ ∀ p : (Fin E.a → ℝ) × (Fin E.b → ℝ),
      (∀ α, |p.1 α| ≤ ε) → (∀ β, |p.2 β| ≤ δ) →
      p ∈ contBall E.law (fun i ↦ (E.Φ (τ i).val).1) (fun i ↦ (E.Φ (τ i).val).2) K_U := by
  let e : Fin k → (Fin E.a → ℝ) := fun i ↦ (E.Φ (τ i).val).1
  let z : Fin k → (Fin E.b → ℝ) := fun i ↦ (E.Φ (τ i).val).2
  have hinv_idx : ∀ i : Fin k, ∃ i' : Fin k, e i' = -e i ∧ z i' = -z i := fun i ↦ by
    have hmem : (τ i).val⁻¹ ∈ Group.symmUnitFinset S := by
      have hi := Group.mem_symmUnitFinset_iff.mp (τ i).property
      rw [Group.mem_symmUnitFinset_iff]
      rcases hi with h | h | h
      · exact Or.inr (Or.inl (by simpa using h))
      · exact Or.inl h
      · exact Or.inr (Or.inr (by simp [h]))
    refine ⟨τ.symm ⟨(τ i).val⁻¹, hmem⟩, ?_, ?_⟩ <;> simp [e, z, E.map_inv, TwoStepLaw.inv_def]
  choose invIdx hinv_e hinv_z using hinv_idx
  let φ₁ : (Fin k → ℝ) →ₗ[ℝ] (Fin E.a → ℝ) :=
    { toFun := fun c ↦ ∑ i : Fin k, c i • e i
      map_add' := fun c₁ c₂ ↦ by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun r c ↦ by simp [Finset.smul_sum, smul_smul] }
  have hφ₁_surj : Function.Surjective φ₁ := by
    rw [← LinearMap.range_eq_top, eq_top_iff, ← E.span_x S hS, Submodule.span_le]
    rintro _ ⟨⟨s, hs⟩, rfl⟩
    let i : Fin k := τ.symm ⟨s, Group.mem_symmUnitFinset_iff.mpr (Or.inl hs)⟩
    refine ⟨Pi.single i (1 : ℝ), ?_⟩; simp [φ₁, e, i]
  obtain ⟨ψ₁, hψ₁⟩ :=
    LinearMap.exists_rightInverse_of_surjective φ₁ (LinearMap.range_eq_top.mpr hφ₁_surj)
  let M_ψ₁ : ℝ := ∑ i : Fin k, ∑ α : Fin E.a, |ψ₁ (Pi.single α 1) i|
  let M_z : ℝ := ∑ i : Fin k, ∑ β : Fin E.b, |z i β|
  let M_ω : ℝ := ∑ i : Fin k, ∑ j : Fin k, ∑ β : Fin E.b, |E.law.ω (e i) (e j) β|
  obtain ⟨A_z, hAz_nn, hAz⟩ := exists_comm_contBall E hS τ
  let K_x : ℝ := (k : ℝ) * (M_ψ₁ * ε)
  let B_z : ℝ := δ + K_x * M_z + (1 / 2 : ℝ) * K_x ^ 2 * M_ω
  have hKx_nn : 0 ≤ K_x := by
    have : 0 ≤ M_ψ₁ := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    positivity
  have hBz_nn : 0 ≤ B_z := by
    have h1 : 0 ≤ M_z := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    have h2 : 0 ≤ M_ω := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
      Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    positivity
  refine ⟨K_x + A_z * Real.sqrt B_z, by positivity, fun p hp1 hp2 ↦ ?_⟩
  let l_x : List (Fin k × ℝ) := (List.finRange k).map fun i ↦
    if 0 ≤ ψ₁ p.1 i then (i, ψ₁ p.1 i) else (invIdx i, -ψ₁ p.1 i)
  have hlx_nn : ∀ q ∈ l_x, 0 ≤ q.2 := by
    intro q hq; obtain ⟨i, _, rfl⟩ := List.mem_map.mp hq
    split_ifs with h <;> linarith
  have hψ₁_bd : ∀ i, |ψ₁ p.1 i| ≤ M_ψ₁ * ε := fun i ↦ by
    have hx_eq : p.1 = ∑ α : Fin E.a, p.1 α • Pi.single α (1 : ℝ) := by
      ext α'; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hx_eq, map_sum]
    simp only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ α : Fin E.a, |p.1 α * ψ₁ (Pi.single α 1) i|
        ≤ ∑ α : Fin E.a, ε * |ψ₁ (Pi.single α 1) i| := Finset.sum_le_sum fun α _ ↦ by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hp1 α) (abs_nonneg _)
      _ = (∑ α : Fin E.a, |ψ₁ (Pi.single α 1) i|) * ε := by rw [← Finset.mul_sum, mul_comm]
      _ ≤ M_ψ₁ * ε := mul_le_mul_of_nonneg_right
          (Finset.single_le_sum (f := fun i' ↦ ∑ α : Fin E.a, |ψ₁ (Pi.single α 1) i'|)
            (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i)) hε
  have hlx_cost : contCost l_x ≤ K_x := by
    rw [contCost_eq_sum]
    have hlen : l_x.length = k := by simp [l_x]
    have hsum := Fintype.sum_equiv (finCongr hlen) (fun q ↦ (l_x.get q).2)
      (fun i ↦ |ψ₁ p.1 i|) fun q ↦ by
        simp only [l_x, List.get_eq_getElem, List.getElem_map, List.getElem_finRange,
          finCongr_apply, Fin.cast_mk]
        split_ifs with h
        · exact (abs_of_nonneg h).symm
        · exact (abs_of_neg (not_le.mp h)).symm
    rw [hsum]
    calc ∑ i : Fin k, |ψ₁ p.1 i|
        ≤ ∑ _ : Fin k, M_ψ₁ * ε := Finset.sum_le_sum fun i _ ↦ hψ₁_bd i
      _ = K_x := by simp [K_x]
  set q := evalCont E.law e z l_x
  have hq1 : q.1 = p.1 := by
    rw [evalCont_fst]
    have hlen : l_x.length = k := by simp [l_x]
    have hsum := Fintype.sum_equiv (finCongr hlen)
      (fun r ↦ (l_x.get r).2 • e (l_x.get r).1) (fun i ↦ ψ₁ p.1 i • e i) fun r ↦ by
        simp only [l_x, List.get_eq_getElem, List.getElem_map, List.getElem_finRange,
          finCongr_apply, Fin.cast_mk]
        split_ifs with h
        · rfl
        · rw [hinv_e, smul_neg, neg_smul, neg_neg]; rfl
    rw [hsum]
    have := LinearMap.congr_fun hψ₁ p.1
    simpa [φ₁] using this
  have hq2_bd : ∀ β, |q.2 β| ≤ K_x * M_z + (1 / 2 : ℝ) * K_x ^ 2 * M_ω := fun β ↦ by
    rw [evalCont_snd]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply,
      apply_ite (fun f : Fin E.b → ℝ ↦ f β), Pi.zero_apply]
    have hMz_le : ∀ i, |z i β| ≤ M_z := fun i ↦
      (Finset.single_le_sum (f := fun β' ↦ |z i β'|) (fun _ _ ↦ abs_nonneg _)
        (Finset.mem_univ β)).trans
        (Finset.single_le_sum (f := fun i' ↦ ∑ β' : Fin E.b, |z i' β'|)
          (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i))
    have hMω_le : ∀ i j, |E.law.ω (e i) (e j) β| ≤ M_ω := fun i j ↦
      (Finset.single_le_sum (f := fun β' ↦ |E.law.ω (e i) (e j) β'|) (fun _ _ ↦ abs_nonneg _)
        (Finset.mem_univ β)).trans <|
        (Finset.single_le_sum (f := fun j' ↦ ∑ β' : Fin E.b, |E.law.ω (e i) (e j') β'|)
          (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ j)).trans
          (Finset.single_le_sum
            (f := fun i' ↦ ∑ j' : Fin k, ∑ β' : Fin E.b, |E.law.ω (e i') (e j') β'|)
            (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
            (Finset.mem_univ i))
    have ht_nn : ∀ r : Fin l_x.length, 0 ≤ (l_x.get r).2 := fun r ↦ hlx_nn _ (List.get_mem _ r)
    have ht_sum : ∑ r : Fin l_x.length, (l_x.get r).2 ≤ K_x := by
      rw [← contCost_eq_sum]; exact hlx_cost
    have h1 : |∑ r : Fin l_x.length, (l_x.get r).2 * z (l_x.get r).1 β| ≤ K_x * M_z := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ r : Fin l_x.length, |(l_x.get r).2 * z (l_x.get r).1 β|
          ≤ ∑ r : Fin l_x.length, (l_x.get r).2 * M_z := Finset.sum_le_sum fun r _ ↦ by
            rw [abs_mul, abs_of_nonneg (ht_nn r)]
            exact mul_le_mul_of_nonneg_left (hMz_le _) (ht_nn r)
        _ = (∑ r : Fin l_x.length, (l_x.get r).2) * M_z := (Finset.sum_mul _ _ _).symm
        _ ≤ K_x * M_z := mul_le_mul_of_nonneg_right ht_sum
            (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
    have h2 : |1 / 2 * ∑ r : Fin l_x.length, ∑ s : Fin l_x.length,
          if r < s then
            (l_x.get r).2 * (l_x.get s).2 * E.law.ω (e (l_x.get r).1) (e (l_x.get s).1) β
          else 0| ≤
        (1 / 2 : ℝ) * K_x ^ 2 * M_ω := by
      rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2), mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine (Finset.sum_le_sum fun r _ ↦ Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hMω_nn : 0 ≤ M_ω := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
        Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
      calc ∑ r : Fin l_x.length, ∑ s : Fin l_x.length,
              |if r < s then
                (l_x.get r).2 * (l_x.get s).2 * E.law.ω (e (l_x.get r).1) (e (l_x.get s).1) β
               else 0|
          ≤ ∑ r : Fin l_x.length, ∑ s : Fin l_x.length,
              (l_x.get r).2 * (l_x.get s).2 * M_ω := Finset.sum_le_sum fun r _ ↦
            Finset.sum_le_sum fun s _ ↦ by
              split_ifs
              · rw [abs_mul, abs_mul, abs_of_nonneg (ht_nn r), abs_of_nonneg (ht_nn s)]
                exact mul_le_mul_of_nonneg_left (hMω_le _ _) (mul_nonneg (ht_nn r) (ht_nn s))
              · rw [abs_zero]
                exact mul_nonneg (mul_nonneg (ht_nn r) (ht_nn s)) hMω_nn
        _ = (∑ r : Fin l_x.length, (l_x.get r).2) *
              (∑ s : Fin l_x.length, (l_x.get s).2) * M_ω := by
            have hfac : ∀ r : Fin l_x.length,
                ∑ s : Fin l_x.length, (l_x.get r).2 * (l_x.get s).2 * M_ω =
                  (l_x.get r).2 * (∑ s : Fin l_x.length, (l_x.get s).2) * M_ω := fun r ↦ by
              rw [← Finset.sum_mul, ← Finset.mul_sum]
            simp_rw [hfac, ← Finset.sum_mul]
        _ ≤ K_x ^ 2 * M_ω := by
            rw [sq]
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul ht_sum ht_sum (Finset.sum_nonneg fun r _ ↦ ht_nn r) hKx_nn) hMω_nn
    exact (abs_add_le _ _).trans (add_le_add h1 h2)
  have hdiff_mem : ((0 : Fin E.a → ℝ), p.2 - q.2) ∈ contBall E.law e z (A_z * Real.sqrt B_z) := by
    refine hAz B_z hBz_nn (p.2 - q.2) fun β ↦ ?_
    have htri : |(p.2 - q.2) β| ≤ |p.2 β| + |q.2 β| := abs_sub _ _
    have := hp2 β; have := hq2_bd β
    dsimp only [B_z]; linarith
  have hp_eq : p = E.law.mul q (0, p.2 - q.2) := by
    rw [E.law.mul_central]; ext <;> simp [hq1]
  rw [hp_eq]
  exact contBall_mul ⟨l_x, hlx_nn, hlx_cost, rfl⟩ hdiff_mem

private lemma dilation_image_contBall_subset {G : Type*} [Group G] [DecidableEq G]
    (E : TwoStepEmbedding G) {S : Finset G} (hS : Subgroup.closure (S : Set G) = ⊤)
    {k : ℕ} (τ : Fin k ≃ Group.symmUnitFinset S) :
    ∃ A₀ : ℝ, 0 ≤ A₀ ∧ ∀ (C R : ℝ), 0 ≤ C → C ≤ R → 0 < R →
      dilation ((R - C) / R) ''
        contBall E.law (fun i ↦ (E.Φ (τ i).val).1) (fun i ↦ (E.Φ (τ i).val).2) R ⊆
      contBall E.law (fun i ↦ (E.Φ (τ i).val).1) (fun i ↦ (E.Φ (τ i).val).2)
        (R - C + A₀ * Real.sqrt C) := by
  let e : Fin k → (Fin E.a → ℝ) := fun i ↦ (E.Φ (τ i).val).1
  let z : Fin k → (Fin E.b → ℝ) := fun i ↦ (E.Φ (τ i).val).2
  let M_z : ℝ := ∑ i : Fin k, ∑ β : Fin E.b, |z i β|
  have hMz_nn : 0 ≤ M_z := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  obtain ⟨A_z, hAz_nn, hAz⟩ := exists_comm_contBall E hS τ
  refine ⟨A_z * Real.sqrt M_z, by positivity, fun C R hC hCR hR ↦ ?_⟩
  rintro _ ⟨x, ⟨l, hl_nn, hl_cost, rfl⟩, rfl⟩
  set t : ℝ := (R - C) / R
  have ht_nn : 0 ≤ t := div_nonneg (sub_nonneg.mpr hCR) hR.le
  have ht_le : t ≤ 1 := (div_le_one hR).mpr (by linarith)
  let l' : List (Fin k × ℝ) := l.map fun p ↦ (p.1, t * p.2)
  have hl'_nn : ∀ p ∈ l', 0 ≤ p.2 := fun p hp ↦ by
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    exact mul_nonneg ht_nn (hl_nn q hq)
  have hl'_cost : contCost l' ≤ R - C := by
    rw [contCost_eq_sum]
    have hlen : l'.length = l.length := List.length_map _
    have hsum := Fintype.sum_equiv (finCongr hlen) (fun p ↦ (l'.get p).2)
      (fun p ↦ t * (l.get p).2) fun p ↦ by simp [l']
    rw [hsum, ← Finset.mul_sum, ← contCost_eq_sum]
    calc t * contCost l ≤ t * R := mul_le_mul_of_nonneg_left hl_cost ht_nn
      _ = R - C := div_mul_cancel₀ (R - C) hR.ne'
  set y := evalCont E.law e z l'
  have hy1 : y.1 = (dilation t (evalCont E.law e z l)).1 := by
    simp only [y, dilation, LinearMap.prodMap_apply, LinearMap.smul_apply, LinearMap.id_apply]
    rw [evalCont_fst, evalCont_fst, Finset.smul_sum]
    have hlen : l'.length = l.length := List.length_map _
    refine Fintype.sum_equiv (finCongr hlen) _ _ fun p ↦ by simp [l', smul_smul]
  let Δ : Fin E.b → ℝ := (t ^ 2 - t) • ∑ p : Fin l.length, (l.get p).2 • z (l.get p).1
  have hdil_eq : dilation t (evalCont E.law e z l) = E.law.mul y (0, Δ) := by
    rw [E.law.mul_central]
    refine Prod.ext hy1.symm ?_
    simp only [y, dilation, LinearMap.prodMap_apply, LinearMap.smul_apply, LinearMap.id_apply, Δ]
    rw [evalCont_snd, evalCont_snd]
    have hlen : l'.length = l.length := List.length_map _
    have h1 : (∑ p : Fin l'.length, (l'.get p).2 • z (l'.get p).1) =
        t • ∑ p : Fin l.length, (l.get p).2 • z (l.get p).1 := by
      rw [Finset.smul_sum]
      refine Fintype.sum_equiv (finCongr hlen) _ _ fun p ↦ by simp [l', smul_smul]
    have h2 : (∑ p : Fin l'.length, ∑ q : Fin l'.length,
          if p < q then
            ((l'.get p).2 * (l'.get q).2) • E.law.ω (e (l'.get p).1) (e (l'.get q).1)
          else 0) =
        (t ^ 2) • ∑ p : Fin l.length, ∑ q : Fin l.length,
          if p < q then
            ((l.get p).2 * (l.get q).2) • E.law.ω (e (l.get p).1) (e (l.get q).1)
          else 0 := by
      rw [Finset.smul_sum]
      refine Fintype.sum_equiv (finCongr hlen) _ _ fun p ↦ ?_
      rw [Finset.smul_sum]
      refine Fintype.sum_equiv (finCongr hlen) _ _ fun q ↦ ?_
      by_cases hlt : p < q
      · have hlt' : finCongr hlen p < finCongr hlen q := hlt
        simp only [hlt, hlt', ↓reduceIte]
        simp only [l', List.get_eq_getElem, List.getElem_map, finCongr_apply, Fin.val_cast,
          smul_smul]
        rw [show t * (l[p.val]).2 * (t * (l[q.val]).2) =
          t ^ 2 * ((l[p.val]).2 * (l[q.val]).2) by ring]
      · have hlt' : ¬ finCongr hlen p < finCongr hlen q := hlt
        simp only [hlt, hlt', ↓reduceIte, smul_zero]
    rw [h1, h2, smul_add, smul_comm (t ^ 2) (1 / 2 : ℝ)]
    ext β; simp [Pi.add_apply, Pi.smul_apply]; ring
  have hΔ_bd : ∀ β, |Δ β| ≤ C * M_z := fun β ↦ by
    simp only [Δ, Pi.smul_apply, smul_eq_mul, Finset.sum_apply, abs_mul]
    have ht_fac : |t ^ 2 - t| ≤ C / R := by
      have hneg : t ^ 2 - t ≤ 0 := by nlinarith
      rw [abs_of_nonpos hneg]
      have h1m : 1 - t = C / R := by dsimp only [t]; field_simp [hR.ne']; ring
      nlinarith
    have hsum_bd : |∑ p : Fin l.length, (l.get p).2 * z (l.get p).1 β| ≤ R * M_z := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ p : Fin l.length, |(l.get p).2 * z (l.get p).1 β|
          ≤ ∑ p : Fin l.length, (l.get p).2 * M_z := Finset.sum_le_sum fun p _ ↦ by
            have hnn := hl_nn _ (List.get_mem _ p)
            rw [abs_mul, abs_of_nonneg hnn]
            have hMz_le : |z (l.get p).1 β| ≤ M_z :=
              (Finset.single_le_sum (f := fun β' ↦ |z (l.get p).1 β'|) (fun _ _ ↦ abs_nonneg _)
                (Finset.mem_univ β)).trans
                (Finset.single_le_sum (f := fun i' ↦ ∑ β' : Fin E.b, |z i' β'|)
                  (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ _))
            exact mul_le_mul_of_nonneg_left hMz_le hnn
        _ = contCost l * M_z := by rw [← Finset.sum_mul, ← contCost_eq_sum]
        _ ≤ R * M_z := mul_le_mul_of_nonneg_right hl_cost hMz_nn
    calc |t ^ 2 - t| * |∑ p : Fin l.length, (l.get p).2 * z (l.get p).1 β|
        ≤ (C / R) * (R * M_z) := mul_le_mul ht_fac hsum_bd (abs_nonneg _) (div_nonneg hC hR.le)
      _ = C * M_z := by field_simp [hR.ne']
  have hΔ_mem := hAz (C * M_z) (mul_nonneg hC hMz_nn) Δ hΔ_bd
  rw [hdil_eq]
  refine contBall_mono ?_ (contBall_mul ⟨l', hl'_nn, hl'_cost, rfl⟩ hΔ_mem)
  rw [Real.sqrt_mul hC M_z]; ring_nf; exact le_rfl

private lemma volume_leftMul_image {a b : ℕ} (L : TwoStepLaw a b)
    (h : (Fin a → ℝ) × (Fin b → ℝ)) {s : Set ((Fin a → ℝ) × (Fin b → ℝ))} (hs : MeasurableSet s) :
    MeasureTheory.volume (L.mul h '' s) = MeasureTheory.volume s := by
  have himg : L.mul h '' s = L.mul (L.inv h) ⁻¹' s := by
    ext p
    refine ⟨?_, fun hp ↦ ⟨L.mul (L.inv h) p, hp, by rw [← L.mul_assoc, L.mul_inv, L.zero_mul]⟩⟩
    rintro ⟨q, hq, rfl⟩
    simpa [← L.mul_assoc, L.inv_mul, L.zero_mul] using hq
  rw [himg]
  have hcont : Continuous (L.mul (L.inv h)) := by
    refine Continuous.prodMk (continuous_const.add continuous_fst) ?_
    have hω_cont : Continuous (fun x : Fin a → ℝ ↦ L.ω (L.inv h).1 x) :=
      (L.ω (L.inv h).1).continuous_of_finiteDimensional
    have hsm : Continuous (fun x : (Fin a → ℝ) × (Fin b → ℝ) ↦
        (1 / 2 : ℝ) • L.ω (L.inv h).1 x.1) :=
      (hω_cont.comp continuous_fst).const_smul (1 / 2 : ℝ)
    exact (continuous_const.add continuous_snd).add hsm
  rw [MeasureTheory.Measure.volume_eq_prod,
    MeasureTheory.Measure.prod_apply (hcont.measurable hs), MeasureTheory.Measure.prod_apply hs]
  have hslice (x : Fin a → ℝ) :
      MeasureTheory.volume (Prod.mk x ⁻¹' (L.mul (L.inv h) ⁻¹' s)) =
        MeasureTheory.volume (Prod.mk ((L.inv h).1 + x) ⁻¹' s) := by
    have hpre : Prod.mk x ⁻¹' (L.mul (L.inv h) ⁻¹' s) =
        (fun z ↦ ((L.inv h).2 + (1 / 2 : ℝ) • L.ω (L.inv h).1 x) + z) ⁻¹'
          (Prod.mk ((L.inv h).1 + x) ⁻¹' s) := by
      ext z; simp only [Set.mem_preimage, TwoStepLaw.mul_def]; abel_nf
    rw [hpre, MeasureTheory.measure_preimage_add]
  simp_rw [hslice]
  exact MeasureTheory.lintegral_add_left_eq_self (fun x ↦ MeasureTheory.volume (Prod.mk x ⁻¹' s)) _

private lemma volume_smul_image_fin {m : ℕ} {c : ℝ} (hc : 0 < c) (s : Set (Fin m → ℝ)) :
    MeasureTheory.volume ((fun x : Fin m → ℝ ↦ c • x) '' s) =
      ENNReal.ofReal (c ^ m) * MeasureTheory.volume s := by
  have h := MeasureTheory.Measure.addHaar_image_linearMap
    (μ := (MeasureTheory.volume : MeasureTheory.Measure (Fin m → ℝ)))
    (c • (LinearMap.id : (Fin m → ℝ) →ₗ[ℝ] (Fin m → ℝ))) s
  rw [LinearMap.det_smul, LinearMap.det_id, mul_one, Module.finrank_fin_fun,
    abs_of_pos (pow_pos hc m)] at h
  exact h

private lemma volume_dilation_image {a b : ℕ} {t : ℝ} (ht : 0 < t)
    {s : Set ((Fin a → ℝ) × (Fin b → ℝ))} (hs : MeasurableSet s) :
    MeasureTheory.volume (dilation t '' s) =
      ENNReal.ofReal (t ^ (a + 2 * b)) * MeasureTheory.volume s := by
  have himg : dilation t '' s = dilation t⁻¹ ⁻¹' s := by
    ext p
    constructor
    · rintro ⟨q, hq, rfl⟩
      have hinv : dilation t⁻¹ (dilation t q) = q := by
        apply Prod.ext
        · ext i
          simp only [dilation]
          exact inv_mul_cancel_left₀ ht.ne' (q.1 i)
        · ext i
          simp only [dilation, inv_pow]
          exact inv_mul_cancel_left₀ (pow_pos ht 2).ne' (q.2 i)
      simpa [Set.mem_preimage, hinv] using hq
    · intro hp
      refine ⟨dilation t⁻¹ p, hp, ?_⟩
      apply Prod.ext
      · ext i
        simp only [dilation]
        exact mul_inv_cancel_left₀ ht.ne' (p.1 i)
      · ext i
        simp only [dilation, inv_pow]
        exact mul_inv_cancel_left₀ (pow_pos ht 2).ne' (p.2 i)
  rw [himg]
  have hcont : Continuous (dilation (a := a) (b := b) t⁻¹) :=
    (dilation t⁻¹).continuous_of_finiteDimensional
  rw [MeasureTheory.Measure.volume_eq_prod,
    MeasureTheory.Measure.prod_apply (hcont.measurable hs), MeasureTheory.Measure.prod_apply hs]
  have hslice (x : Fin a → ℝ) :
      MeasureTheory.volume (Prod.mk x ⁻¹' (dilation t⁻¹ ⁻¹' s)) =
        ENNReal.ofReal (t ^ (2 * b)) * MeasureTheory.volume (Prod.mk (t⁻¹ • x) ⁻¹' s) := by
    have hpre : Prod.mk x ⁻¹' (dilation t⁻¹ ⁻¹' s) =
        (fun z : Fin b → ℝ ↦ (t ^ 2) • z) '' (Prod.mk (t⁻¹ • x) ⁻¹' s) := by
      ext z
      constructor
      · intro hz
        refine ⟨(t ^ 2)⁻¹ • z, ?_, by simp [smul_smul, mul_inv_cancel₀ (pow_pos ht 2).ne']⟩
        simpa [Set.mem_preimage, dilation, inv_pow] using hz
      · rintro ⟨w, hw, rfl⟩
        have h1 : (t ^ 2)⁻¹ • (t ^ 2) • w = w := by
          rw [smul_smul, inv_mul_cancel₀ (pow_pos ht 2).ne', one_smul]
        change (t⁻¹ • x, (t⁻¹) ^ 2 • (t ^ 2) • w) ∈ s
        rw [inv_pow, h1]
        exact hw
    rw [hpre, volume_smul_image_fin (pow_pos ht 2), ← pow_mul]
  simp_rw [hslice]
  have hmeas_smul : Measurable (fun x : Fin a → ℝ ↦ t⁻¹ • x) :=
    (continuous_id.const_smul t⁻¹).measurable
  have hmeas_sec : Measurable (fun x : Fin a → ℝ ↦ MeasureTheory.volume (Prod.mk x ⁻¹' s)) :=
    measurable_measure_prodMk_left hs
  have hmeas_comp :
      Measurable (fun x : Fin a → ℝ ↦ MeasureTheory.volume (Prod.mk (t⁻¹ • x) ⁻¹' s)) :=
    hmeas_sec.comp hmeas_smul
  rw [MeasureTheory.lintegral_const_mul _ hmeas_comp]
  have hmap : MeasureTheory.Measure.map (fun x : Fin a → ℝ ↦ t⁻¹ • x)
      (MeasureTheory.volume : MeasureTheory.Measure (Fin a → ℝ)) =
      ENNReal.ofReal (t ^ a) • (MeasureTheory.volume : MeasureTheory.Measure (Fin a → ℝ)) := by
    ext A hA
    rw [MeasureTheory.Measure.map_apply hmeas_smul hA,
      FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    have hpre : (fun x : Fin a → ℝ ↦ t⁻¹ • x) ⁻¹' A = (fun x : Fin a → ℝ ↦ t • x) '' A := by
      ext x
      constructor
      · intro hx; exact ⟨t⁻¹ • x, hx, by simp [smul_smul, mul_inv_cancel₀ ht.ne']⟩
      · rintro ⟨y, hy, rfl⟩; simpa [Set.mem_preimage, smul_smul, inv_mul_cancel₀ ht.ne'] using hy
    rw [hpre, volume_smul_image_fin ht]
  have hlint : ∫⁻ x : Fin a → ℝ,
        MeasureTheory.volume (Prod.mk (t⁻¹ • x) ⁻¹' s) ∂MeasureTheory.volume =
      ENNReal.ofReal (t ^ a) *
        ∫⁻ x : Fin a → ℝ, MeasureTheory.volume (Prod.mk x ⁻¹' s) ∂MeasureTheory.volume := by
    have h1 := MeasureTheory.lintegral_map
      (μ := (MeasureTheory.volume : MeasureTheory.Measure (Fin a → ℝ)))
      hmeas_sec hmeas_smul
    rw [hmap, MeasureTheory.lintegral_smul_measure, smul_eq_mul] at h1
    exact h1.symm
  rw [hlint, ← mul_assoc, ← ENNReal.ofReal_mul (pow_nonneg ht.le _), mul_comm (t ^ (2 * b)),
    ← pow_add]

private lemma volume_contBall_le {a b k : ℕ} (L : TwoStepLaw a b)
    (e : Fin k → (Fin a → ℝ)) (z : Fin k → (Fin b → ℝ)) :
    ∃ V₀ : ℝ, 0 ≤ V₀ ∧ ∀ R : ℝ, 1 ≤ R →
      MeasureTheory.volume (contBall L e z R) ≤ ENNReal.ofReal (V₀ * R ^ (a + 2 * b)) := by
  let M_e : ℝ := (∑ i : Fin k, ∑ α : Fin a, |e i α|) + 1
  let M_z : ℝ := ∑ i : Fin k, ∑ β : Fin b, |z i β|
  let M_ω : ℝ := ∑ i : Fin k, ∑ j : Fin k, ∑ β : Fin b, |L.ω (e i) (e j) β|
  let M₂ : ℝ := M_z + M_ω + 1
  have hMe_pos : 0 < M_e := by
    have : 0 ≤ ∑ i : Fin k, ∑ α : Fin a, |e i α| :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    linarith
  have hM2_pos : 0 < M₂ := by
    have h1 : 0 ≤ M_z := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    have h2 : 0 ≤ M_ω := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
      Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    linarith
  refine ⟨(2 * M_e) ^ a * (2 * M₂) ^ b, by positivity, fun R hR ↦ ?_⟩
  let box₁ : Set (Fin a → ℝ) := Set.Icc (fun _ ↦ -(M_e * R)) (fun _ ↦ M_e * R)
  let box₂ : Set (Fin b → ℝ) := Set.Icc (fun _ ↦ -(M₂ * R ^ 2)) (fun _ ↦ M₂ * R ^ 2)
  have hsub : contBall L e z R ⊆ box₁ ×ˢ box₂ := by
    rintro _ ⟨l, hl_nn, hl_cost, rfl⟩
    have ht_nn : ∀ p : Fin l.length, 0 ≤ (l.get p).2 := fun p ↦ hl_nn _ (List.get_mem _ p)
    have ht_sum : ∑ p : Fin l.length, (l.get p).2 ≤ R := by rw [← contCost_eq_sum]; exact hl_cost
    have habs1 (α : Fin a) : |(evalCont L e z l).1 α| ≤ M_e * R := by
      rw [evalCont_fst, Finset.sum_apply]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ p : Fin l.length, |((l.get p).2 • e (l.get p).1) α|
          ≤ ∑ p : Fin l.length, (l.get p).2 * M_e := Finset.sum_le_sum fun p _ ↦ by
            rw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg (ht_nn p)]
            have hle : |e (l.get p).1 α| ≤ M_e := by
              have h0 := (Finset.single_le_sum (f := fun α' ↦ |e (l.get p).1 α'|)
                (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ α)).trans
                (Finset.single_le_sum (f := fun i' ↦ ∑ α' : Fin a, |e i' α'|)
                  (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ _))
              dsimp only [M_e]; linarith
            exact mul_le_mul_of_nonneg_left hle (ht_nn p)
        _ = (∑ p : Fin l.length, (l.get p).2) * M_e := (Finset.sum_mul _ _ _).symm
        _ ≤ R * M_e := mul_le_mul_of_nonneg_right ht_sum hMe_pos.le
        _ = M_e * R := mul_comm _ _
    have habs2 (β : Fin b) : |(evalCont L e z l).2 β| ≤ M₂ * R ^ 2 := by
      rw [evalCont_snd]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply,
        apply_ite (fun f : Fin b → ℝ ↦ f β), Pi.zero_apply]
      have h1 : |∑ p : Fin l.length, (l.get p).2 * z (l.get p).1 β| ≤ M_z * R := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        calc ∑ p : Fin l.length, |(l.get p).2 * z (l.get p).1 β|
            ≤ ∑ p : Fin l.length, (l.get p).2 * M_z := Finset.sum_le_sum fun p _ ↦ by
              rw [abs_mul, abs_of_nonneg (ht_nn p)]
              have hle : |z (l.get p).1 β| ≤ M_z :=
                (Finset.single_le_sum (f := fun β' ↦ |z (l.get p).1 β'|)
                  (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ β)).trans
                  (Finset.single_le_sum (f := fun i' ↦ ∑ β' : Fin b, |z i' β'|)
                    (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ _))
              exact mul_le_mul_of_nonneg_left hle (ht_nn p)
          _ = (∑ p : Fin l.length, (l.get p).2) * M_z := (Finset.sum_mul _ _ _).symm
          _ ≤ R * M_z := mul_le_mul_of_nonneg_right ht_sum
              (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
          _ = M_z * R := mul_comm _ _
      have h2 : |1 / 2 * ∑ p : Fin l.length, ∑ q : Fin l.length,
            if p < q then
              (l.get p).2 * (l.get q).2 * L.ω (e (l.get p).1) (e (l.get q).1) β
            else 0| ≤
          M_ω * R ^ 2 := by
        have hMω_nn : 0 ≤ M_ω := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
          Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
        rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2)]
        have hinner : |∑ p : Fin l.length, ∑ q : Fin l.length,
              if p < q then
                (l.get p).2 * (l.get q).2 * L.ω (e (l.get p).1) (e (l.get q).1) β
              else 0| ≤
            R ^ 2 * M_ω := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
          refine (Finset.sum_le_sum fun p _ ↦ Finset.abs_sum_le_sum_abs _ _).trans ?_
          calc ∑ p : Fin l.length, ∑ q : Fin l.length,
                  |if p < q then
                    (l.get p).2 * (l.get q).2 * L.ω (e (l.get p).1) (e (l.get q).1) β
                   else 0|
              ≤ ∑ p : Fin l.length, ∑ q : Fin l.length,
                  (l.get p).2 * (l.get q).2 * M_ω := Finset.sum_le_sum fun p _ ↦
                Finset.sum_le_sum fun q _ ↦ by
                  split_ifs
                  · rw [abs_mul, abs_mul, abs_of_nonneg (ht_nn p), abs_of_nonneg (ht_nn q)]
                    have hle : |L.ω (e (l.get p).1) (e (l.get q).1) β| ≤ M_ω :=
                      (Finset.single_le_sum (f := fun β' ↦ |L.ω (e (l.get p).1) (e (l.get q).1) β'|)
                        (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ β)).trans <|
                        (Finset.single_le_sum
                          (f := fun j' ↦ ∑ β' : Fin b, |L.ω (e (l.get p).1) (e j') β'|)
                          (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
                          (Finset.mem_univ _)).trans
                          (Finset.single_le_sum
                            (f := fun i' ↦ ∑ j' : Fin k, ∑ β' : Fin b, |L.ω (e i') (e j') β'|)
                            (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
                              Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ _))
                    exact mul_le_mul_of_nonneg_left hle (mul_nonneg (ht_nn p) (ht_nn q))
                  · rw [abs_zero]
                    exact mul_nonneg (mul_nonneg (ht_nn p) (ht_nn q)) hMω_nn
            _ = (∑ p : Fin l.length, (l.get p).2) * (∑ q : Fin l.length, (l.get q).2) * M_ω := by
                have hfac : ∀ p : Fin l.length,
                    ∑ q : Fin l.length, (l.get p).2 * (l.get q).2 * M_ω =
                      (l.get p).2 * (∑ q : Fin l.length, (l.get q).2) * M_ω := fun p ↦ by
                  rw [← Finset.sum_mul, ← Finset.mul_sum]
                simp_rw [hfac, ← Finset.sum_mul]
            _ ≤ R ^ 2 * M_ω := by
                rw [sq]
                exact mul_le_mul_of_nonneg_right
                  (mul_le_mul ht_sum ht_sum (Finset.sum_nonneg fun p _ ↦ ht_nn p) (by linarith))
                  hMω_nn
        have : (0 : ℝ) ≤ R ^ 2 * M_ω := by positivity
        nlinarith
      have hMz_nn : 0 ≤ M_z := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
      have hR_le : R ≤ R ^ 2 := by nlinarith
      have := abs_add_le (∑ p : Fin l.length, (l.get p).2 * z (l.get p).1 β)
        (1 / 2 * ∑ p : Fin l.length, ∑ q : Fin l.length,
          if p < q then
            (l.get p).2 * (l.get q).2 * L.ω (e (l.get p).1) (e (l.get q).1) β
          else 0)
      dsimp only [M₂]; nlinarith
    exact ⟨⟨fun α ↦ (abs_le.mp (habs1 α)).1, fun α ↦ (abs_le.mp (habs1 α)).2⟩,
      ⟨fun β ↦ (abs_le.mp (habs2 β)).1, fun β ↦ (abs_le.mp (habs2 β)).2⟩⟩
  refine (MeasureTheory.measure_mono hsub).trans ?_
  rw [MeasureTheory.Measure.volume_eq_prod, MeasureTheory.Measure.prod_prod,
    Real.volume_Icc_pi, Real.volume_Icc_pi]
  simp only [sub_neg_eq_add, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_pow (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 : (M_e * R + M_e * R) ^ a * (M₂ * R ^ 2 + M₂ * R ^ 2) ^ b =
      (2 * M_e) ^ a * (2 * M₂) ^ b * R ^ (a + 2 * b) := by
    rw [show M_e * R + M_e * R = (2 * M_e) * R by ring,
      show M₂ * R ^ 2 + M₂ * R ^ 2 = (2 * M₂) * R ^ 2 by ring,
      mul_pow, mul_pow (2 * M₂), ← pow_mul, pow_add]
    ring
  exact h1.le

/-- **Sharp spherical-growth upper bound for finitely generated torsion-free step-$\le 2$ nilpotent
groups** (Stoll 1998; Breuillard–Le Donne 2013): if $G = \langle S \rangle$ is torsion-free with
$\gamma_3(G) = 1$ and Bass–Guivarc'h degree $d = D_{\mathrm{BG}}(G, 2) \ge 1$, then there exists
$C_2 > 0$ such that $\sigma_S(n) \le C_2 n^{d - 1}$ for all $n \ge 1$. -/
theorem sphericalGrowth_twoStep_upper {G : Type*} [Group G]
    {S : Finset G} (hS : Subgroup.closure (S : Set G) = ⊤)
    (h2 : (⊤ : Subgroup G).lowerCentralSeries 2 = ⊥)
    (htf : ∀ g : G, ∀ n : ℕ, 0 < n → g ^ n = 1 → g = 1)
    {d : ℕ} (hd : 1 ≤ d) (hd_eq : d = Group.bassGuivarchStepSum G 2) :
    ∃ C₂ : ℝ, 0 < C₂ ∧ ∀ n : ℕ, 1 ≤ n →
      (Group.sphericalGrowth S n : ℝ) ≤ C₂ * (n : ℝ) ^ ((d : ℝ) - 1) := by
  classical
  have hfg : Group.FG G := Group.fg_iff'.mpr ⟨S.card, S, rfl, hS⟩
  have htf' : IsMulTorsionFree G :=
    Group.isMulTorsionFree_iff_pow_eq_one.mpr fun n hn g hg ↦ htf g n hn hg
  obtain ⟨E⟩ := @exists_twoStepEmbedding G _ hfg htf' h2
  have hab_d : E.a + 2 * E.b = d := E.deg_eq.trans hd_eq.symm
  let k : ℕ := (Group.symmUnitFinset S).card
  let τ : Fin k ≃ Group.symmUnitFinset S :=
    (Fintype.equivFinOfCardEq (Fintype.card_coe (Group.symmUnitFinset S))).symm
  let e : Fin k → (Fin E.a → ℝ) := fun i ↦ (E.Φ (τ i).val).1
  let z : Fin k → (Fin E.b → ℝ) := fun i ↦ (E.Φ (τ i).val).2
  have hk_pos : 0 < k := Finset.card_pos.mpr ⟨1, Group.one_mem_symmUnitFinset S⟩
  -- Disjoint open box `U₀ = (-ε, ε)^a × (-δ, δ)^b`.
  let M_ωB : ℝ := ∑ i : Fin E.a, ∑ j : Fin E.a, ∑ β : Fin E.b,
    |E.law.ω (Pi.single i 1) (Pi.single j 1) β|
  have hMωB_nn : 0 ≤ M_ωB := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  let δ : ℝ := 1 / 8
  let ε : ℝ := min (1 / 4) (1 / (4 * (M_ωB + 1)))
  have hδ_pos : 0 < δ := by positivity
  have hε_pos : 0 < ε := lt_min (by positivity) (by positivity)
  let U₀ : Set ((Fin E.a → ℝ) × (Fin E.b → ℝ)) :=
    (Set.univ.pi fun _ : Fin E.a ↦ Set.Ioo (-ε) ε) ×ˢ
      (Set.univ.pi fun _ : Fin E.b ↦ Set.Ioo (-δ) δ)
  have hU₀_open : IsOpen U₀ :=
    (isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioo).prod
      (isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioo)
  have hU₀_vol : MeasureTheory.volume U₀ = ENNReal.ofReal ((2 * ε) ^ E.a * (2 * δ) ^ E.b) := by
    rw [MeasureTheory.Measure.volume_eq_prod, MeasureTheory.Measure.prod_prod,
      Real.volume_pi_Ioo, Real.volume_pi_Ioo]
    simp only [sub_neg_eq_add, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      show ε + ε = 2 * ε by ring, show δ + δ = 2 * δ by ring]
    rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_pow (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
  have hvol_pos : 0 < (2 * ε) ^ E.a * (2 * δ) ^ E.b := by positivity
  have hU₀_disj : Set.PairwiseDisjoint (Set.univ : Set G) fun g ↦ E.law.mul (E.Φ g) '' U₀ := by
    intro g₁ _ g₂ _ hne
    rw [Function.onFun, Set.disjoint_left]
    rintro _ ⟨u₁, hu₁, rfl⟩ ⟨u₂, hu₂, hEq⟩
    have hdiff : E.Φ (g₂⁻¹ * g₁) = E.law.mul u₂ (E.law.inv u₁) := by
      rw [E.map_mul, E.map_inv]
      have h1 := congrArg (E.law.mul (E.law.inv (E.Φ g₂))) hEq.symm
      rw [← E.law.mul_assoc, ← E.law.mul_assoc, E.law.inv_mul, E.law.zero_mul] at h1
      have h2 := congrArg (fun p ↦ E.law.mul p (E.law.inv u₁)) h1
      simpa [E.law.mul_assoc, E.law.mul_inv, E.law.mul_zero] using h2
    have hu1x : ∀ α, |u₁.1 α| < ε := fun α ↦ abs_lt.mpr (hu₁.1 α trivial)
    have hu2x : ∀ α, |u₂.1 α| < ε := fun α ↦ abs_lt.mpr (hu₂.1 α trivial)
    have hu1z : ∀ β, |u₁.2 β| < δ := fun β ↦ abs_lt.mpr (hu₁.2 β trivial)
    have hu2z : ∀ β, |u₂.2 β| < δ := fun β ↦ abs_lt.mpr (hu₂.2 β trivial)
    have hx_lt : ∀ α, |(E.Φ (g₂⁻¹ * g₁)).1 α| < 1 / 2 := fun α ↦ by
      rw [hdiff, TwoStepLaw.inv_def, TwoStepLaw.mul_def]
      simp only [Pi.add_apply, Pi.neg_apply]
      have h1 := abs_add_le (u₂.1 α) (-u₁.1 α)
      rw [abs_neg] at h1
      have hε1 : ε ≤ 1 / 4 := min_le_left _ _
      have := hu1x α; have := hu2x α; linarith
    have hz_lt : ∀ β, |(E.Φ (g₂⁻¹ * g₁)).2 β| < 1 / 2 := fun β ↦ by
      rw [hdiff, TwoStepLaw.inv_def, TwoStepLaw.mul_def]
      simp only [map_neg, smul_neg, Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
      have hω_bd : |E.law.ω u₂.1 u₁.1 β| ≤ ε ^ 2 * M_ωB := by
        have hdecomp (x : Fin E.a → ℝ) : x = ∑ i : Fin E.a, x i • Pi.single i (1 : ℝ) := by
          ext i'; simp [Finset.sum_apply, Pi.single_apply]
        have hval : E.law.ω u₂.1 u₁.1 β =
            ∑ i : Fin E.a, ∑ j : Fin E.a,
              u₂.1 i * u₁.1 j * E.law.ω (Pi.single i 1) (Pi.single j 1) β := by
          conv_lhs => rw [hdecomp u₂.1, hdecomp u₁.1]
          rw [map_sum E.law.ω, LinearMap.sum_apply, Finset.sum_apply]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [map_smul, LinearMap.smul_apply, map_sum, Finset.smul_sum, Finset.sum_apply]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [map_smul, smul_smul, Pi.smul_apply, smul_eq_mul]
        rw [hval]
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        refine (Finset.sum_le_sum fun i _ ↦ Finset.abs_sum_le_sum_abs _ _).trans ?_
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun j _ ↦ ?_
        rw [abs_mul, abs_mul]
        have hij : |u₂.1 i| * |u₁.1 j| ≤ ε ^ 2 := by
          rw [sq]; exact mul_le_mul (hu2x i).le (hu1x j).le (abs_nonneg _) hε_pos.le
        have hsing : |E.law.ω (Pi.single i 1) (Pi.single j 1) β| ≤
            ∑ β' : Fin E.b, |E.law.ω (Pi.single i 1) (Pi.single j 1) β'| :=
          Finset.single_le_sum (f := fun β' ↦ |E.law.ω (Pi.single i 1) (Pi.single j 1) β'|)
            (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ β)
        exact mul_le_mul hij hsing (abs_nonneg _) (sq_nonneg ε)
      have hε2 : ε ≤ 1 / (4 * (M_ωB + 1)) := min_le_right _ _
      have hε1 : ε ≤ 1 / 4 := min_le_left _ _
      have hεM : ε ^ 2 * M_ωB ≤ 1 / 4 := by
        have h1 : ε * (M_ωB + 1) ≤ 1 / 4 := by
          have hpos : (0 : ℝ) < 4 * (M_ωB + 1) := by positivity
          have := (le_div_iff₀ hpos).mp hε2
          linarith
        nlinarith
      have habs_tot : |u₂.2 β + -u₁.2 β + -(1 / 2 * E.law.ω u₂.1 u₁.1 β)| ≤
          |u₂.2 β| + |-u₁.2 β| + |-(1 / 2 * E.law.ω u₂.1 u₁.1 β)| :=
        (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      rw [abs_neg, abs_neg, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2)] at habs_tot
      have := hu1z β; have := hu2z β; dsimp only [δ] at *; linarith
    exact hne (inv_mul_eq_one.mp (E.discrete hx_lt hz_lt)).symm
  -- Assemble the sandwich, box containment, dilation inclusion, and volume upper bound.
  obtain ⟨C_sand, hC_sand⟩ := exists_wordBall_of_contBall h2 E hS τ
  obtain ⟨K_U, hKU_nn, hKU⟩ := exists_box_subset_contBall E hS τ ε δ hε_pos.le hδ_pos.le
  obtain ⟨A₀, hA₀_nn, hA₀⟩ := dilation_image_contBall_subset E hS τ
  obtain ⟨V₀, hV₀_nn, hV₀⟩ := volume_contBall_le E.law e z
  let C₀ : ℝ := (C_sand : ℝ) + 2 * K_U + 1
  let u : ℝ := A₀ + C₀ + 1
  let C_dil : ℝ := u ^ 2
  have hC₀_pos : 0 < C₀ := by positivity
  have hu_ge1 : 1 ≤ u := by dsimp only [u]; linarith
  have hCdil_pos : 0 < C_dil := by positivity
  have hgap : C_dil - A₀ * Real.sqrt C_dil ≥ C₀ := by
    have hsq : Real.sqrt C_dil = u := Real.sqrt_sq (by linarith)
    rw [hsq]; dsimp only [C_dil, u]; nlinarith
  let N₀ : ℕ := max (C_sand + ⌈K_U⌉₊ + 2) (⌈C_dil⌉₊ + 1)
  let V_U : ℝ := (2 * ε) ^ E.a * (2 * δ) ^ E.b
  let C_big : ℝ := (d : ℝ) * C_dil * V₀ * (1 + K_U) ^ (d - 1) / V_U + 1
  let C_small : ℝ := (Group.wordGrowth S N₀ : ℝ) + 1
  refine ⟨max C_big C_small, lt_of_lt_of_le (by positivity : (0 : ℝ) < C_small) (le_max_right _ _),
    fun n hn ↦ ?_⟩
  by_cases hbig : N₀ ≤ n
  · -- Large `n`: disjoint union of translates inside `contBall R \ contBall (R - C₀)`.
    set R : ℝ := (n : ℝ) + K_U
    have hR_ge1 : 1 ≤ R := by
      have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    have hCdil_lt_R : C_dil < R := by
      have h1 : ⌈C_dil⌉₊ + 1 ≤ n := (le_max_right _ _).trans hbig
      have h2 : C_dil ≤ (⌈C_dil⌉₊ : ℝ) := Nat.le_ceil C_dil
      have h3 : (⌈C_dil⌉₊ : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast h1
      linarith
    have hCdil_le_R : C_dil ≤ R := hCdil_lt_R.le
    have hR_pos : 0 < R := by linarith
    have hball_R_meas : MeasurableSet (contBall E.law e z R) :=
      (isCompact_contBall hk_pos E.law e z R).isClosed.measurableSet
    have hball_R_fin : MeasureTheory.volume (contBall E.law e z R) ≠ ⊤ :=
      ((hV₀ R hR_ge1).trans_lt ENNReal.ofReal_lt_top).ne
    let S_n : Finset G := Group.wordBall S n \ Group.wordBall S (n - 1)
    have hcard_Sn : S_n.card = Group.sphericalGrowth S n := by
      have hsub : Group.wordBall S (n - 1) ⊆ Group.wordBall S n :=
        Group.wordBall_mono (Nat.sub_le n 1)
      have hsucc : Group.sphericalGrowth S n =
          Group.wordGrowth S n - Group.wordGrowth S (n - 1) := by
        simpa [Nat.sub_add_cancel hn] using Group.sphericalGrowth_succ_eq_sub S (n - 1)
      rw [hsucc, ← Group.card_wordBall, ← Group.card_wordBall, Finset.card_sdiff,
        Finset.inter_eq_left.mpr hsub]
    have hsub_shell : ⋃ g ∈ (S_n : Set G), E.law.mul (E.Φ g) '' U₀ ⊆
        contBall E.law e z R \ contBall E.law e z (R - C₀) := by
      rintro _ ⟨_, ⟨g, rfl⟩, _, ⟨hg, rfl⟩, u₀, hu₀, rfl⟩
      rw [Finset.mem_coe, Finset.mem_sdiff] at hg
      have hu₀_mem : u₀ ∈ contBall E.law e z K_U :=
        hKU u₀ (fun α ↦ (abs_lt.mpr (hu₀.1 α trivial)).le)
          (fun β ↦ (abs_lt.mpr (hu₀.2 β trivial)).le)
      refine ⟨contBall_mul (mem_contBall_of_mem_wordBall E τ hg.1) hu₀_mem, fun hmem ↦ ?_⟩
      have hu₀_inv_mem : E.law.inv u₀ ∈ contBall E.law e z K_U :=
        hKU (E.law.inv u₀)
          (fun α ↦ by
            simp only [TwoStepLaw.inv_def, Pi.neg_apply, abs_neg]
            exact (abs_lt.mpr (hu₀.1 α trivial)).le)
          (fun β ↦ by
            simp only [TwoStepLaw.inv_def, Pi.neg_apply, abs_neg]
            exact (abs_lt.mpr (hu₀.2 β trivial)).le)
      have hg_cont : E.Φ g ∈ contBall E.law e z (R - C₀ + K_U) := by
        have := contBall_mul hmem hu₀_inv_mem
        simpa [E.law.mul_assoc, E.law.mul_inv, E.law.mul_zero] using this
      have hn_ge : C_sand + 1 ≤ n := by
        have : C_sand + ⌈K_U⌉₊ + 2 ≤ n := (le_max_left _ _).trans hbig
        omega
      have hRC_eq : R - C₀ + K_U = ((n - 1 - C_sand : ℕ) : ℝ) := by
        have hcast : ((n - 1 - C_sand : ℕ) : ℝ) = (n : ℝ) - 1 - (C_sand : ℝ) := by
          rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
        rw [hcast]; dsimp only [R, C₀]; ring
      rw [hRC_eq] at hg_cont
      have hg_in := hC_sand (n - 1 - C_sand) g hg_cont
      rw [Nat.sub_add_cancel (by omega)] at hg_in
      exact hg.2 hg_in
    have hvol_lhs : ENNReal.ofReal ((Group.sphericalGrowth S n : ℝ) * V_U) ≤
        MeasureTheory.volume (contBall E.law e z R \ contBall E.law e z (R - C₀)) := by
      have hmeas_tr : ∀ g : G, MeasurableSet (E.law.mul (E.Φ g) '' U₀) := fun g ↦ by
        have himg : E.law.mul (E.Φ g) '' U₀ = E.law.mul (E.law.inv (E.Φ g)) ⁻¹' U₀ := by
          ext p
          refine ⟨?_, fun hp ↦ ⟨E.law.mul (E.law.inv (E.Φ g)) p, hp,
            by rw [← E.law.mul_assoc, E.law.mul_inv, E.law.zero_mul]⟩⟩
          rintro ⟨q, hq, rfl⟩
          simpa [← E.law.mul_assoc, E.law.inv_mul, E.law.zero_mul] using hq
        rw [himg]
        have hcont : Continuous (E.law.mul (E.law.inv (E.Φ g))) := by
          refine Continuous.prodMk (continuous_const.add continuous_fst) ?_
          have hω_c : Continuous (fun x : Fin E.a → ℝ ↦ E.law.ω (E.law.inv (E.Φ g)).1 x) :=
            (E.law.ω (E.law.inv (E.Φ g)).1).continuous_of_finiteDimensional
          have hsm : Continuous (fun x : (Fin E.a → ℝ) × (Fin E.b → ℝ) ↦
              (1 / 2 : ℝ) • E.law.ω (E.law.inv (E.Φ g)).1 x.1) :=
            (hω_c.comp continuous_fst).const_smul (1 / 2 : ℝ)
          exact (continuous_const.add continuous_snd).add hsm
        exact hcont.measurable hU₀_open.measurableSet
      have hbi : MeasureTheory.volume (⋃ g ∈ (S_n : Set G), E.law.mul (E.Φ g) '' U₀) =
          ∑ g ∈ S_n, MeasureTheory.volume (E.law.mul (E.Φ g) '' U₀) :=
        MeasureTheory.measure_biUnion_finset (μ := MeasureTheory.volume)
          (hU₀_disj.subset (Set.subset_univ (S_n : Set G))) (fun g _ ↦ hmeas_tr g)
      calc ENNReal.ofReal ((Group.sphericalGrowth S n : ℝ) * V_U)
          = (S_n.card : ENNReal) * ENNReal.ofReal V_U := by
            rw [← hcard_Sn, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
        _ = ∑ g ∈ S_n, MeasureTheory.volume (E.law.mul (E.Φ g) '' U₀) := by
            simp_rw [volume_leftMul_image E.law _ hU₀_open.measurableSet, hU₀_vol,
              Finset.sum_const, nsmul_eq_mul]
            rfl
        _ = MeasureTheory.volume (⋃ g ∈ (S_n : Set G), E.law.mul (E.Φ g) '' U₀) := hbi.symm
        _ ≤ MeasureTheory.volume (contBall E.law e z R \ contBall E.law e z (R - C₀)) :=
            MeasureTheory.measure_mono hsub_shell
    -- Upper bound the shell volume using the dilation inclusion.
    set lam : ℝ := (R - C_dil) / R
    have hlam_pos : 0 < lam := div_pos (sub_pos.mpr hCdil_lt_R) hR_pos
    have hlam_nn : 0 ≤ lam := hlam_pos.le
    have hdil_sub : dilation lam '' contBall E.law e z R ⊆ contBall E.law e z (R - C₀) :=
      (hA₀ C_dil R hCdil_pos.le hCdil_le_R hR_pos).trans (contBall_mono (by linarith))
    have hdil_sub_R : dilation lam '' contBall E.law e z R ⊆ contBall E.law e z R :=
      hdil_sub.trans (contBall_mono (by linarith))
    have hdil_meas : MeasurableSet (dilation lam '' contBall E.law e z R) :=
      ((isCompact_contBall hk_pos E.law e z R).image
        (dilation lam).continuous_of_finiteDimensional).isClosed.measurableSet
    have hshell_le : MeasureTheory.volume (contBall E.law e z R \ contBall E.law e z (R - C₀)) ≤
        ENNReal.ofReal ((1 - lam ^ d) * (V₀ * R ^ d)) := by
      have h1 : contBall E.law e z R \ contBall E.law e z (R - C₀) ⊆
          contBall E.law e z R \ (dilation lam '' contBall E.law e z R) :=
        Set.sdiff_subset_sdiff_right hdil_sub
      refine (MeasureTheory.measure_mono h1).trans ?_
      rw [MeasureTheory.measure_sdiff hdil_sub_R hdil_meas.nullMeasurableSet
        ((MeasureTheory.measure_mono hdil_sub_R).trans_lt hball_R_fin.lt_top).ne,
        volume_dilation_image hlam_pos hball_R_meas, hab_d]
      have hlamd_le : lam ^ d ≤ 1 := pow_le_one₀ hlam_nn ((div_le_one hR_pos).mpr (by linarith))
      have hB_le : MeasureTheory.volume (contBall E.law e z R) ≤ ENNReal.ofReal (V₀ * R ^ d) := by
        rw [← hab_d]; exact hV₀ R hR_ge1
      have hsub_eq : MeasureTheory.volume (contBall E.law e z R) -
            ENNReal.ofReal (lam ^ d) * MeasureTheory.volume (contBall E.law e z R) =
          ENNReal.ofReal (1 - lam ^ d) * MeasureTheory.volume (contBall E.law e z R) := by
        rw [ENNReal.ofReal_sub _ (pow_nonneg hlam_nn _), ENNReal.ofReal_one,
          ENNReal.sub_mul (fun _ _ ↦ hball_R_fin), one_mul]
      rw [hsub_eq, ENNReal.ofReal_mul (sub_nonneg.mpr hlamd_le)]
      gcongr
    have hreal_ineq : (Group.sphericalGrowth S n : ℝ) * V_U ≤ (1 - lam ^ d) * (V₀ * R ^ d) := by
      have hle := hvol_lhs.trans hshell_le
      exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg
        (sub_nonneg.mpr (pow_le_one₀ hlam_nn ((div_le_one hR_pos).mpr (by linarith))))
        (mul_nonneg hV₀_nn (pow_nonneg hR_pos.le _)))).mp hle
    -- Bernoulli's inequality: `1 - (1 - C_dil / R)^d ≤ d * C_dil / R`.
    have hbern : 1 - lam ^ d ≤ (d : ℝ) * C_dil / R := by
      have hlam_eq : lam = 1 + -(C_dil / R) := by dsimp only [lam]; field_simp [hR_pos.ne']; ring
      have hge : -(2 : ℝ) ≤ -(C_dil / R) := by
        have : C_dil / R ≤ 1 := (div_le_one hR_pos).mpr hCdil_le_R
        linarith
      have hb := one_add_mul_le_pow hge d
      rw [← hlam_eq] at hb
      linarith [show (d : ℝ) * -(C_dil / R) = -((d : ℝ) * C_dil / R) by ring]
    have hR_le : R ≤ (1 + K_U) * (n : ℝ) := by
      have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      dsimp only [R]; nlinarith
    have hrpow_eq : (n : ℝ) ^ ((d : ℝ) - 1) = (n : ℝ) ^ (d - 1) := by
      rw [show (d : ℝ) - 1 = ((d - 1 : ℕ) : ℝ) by rw [Nat.cast_sub hd, Nat.cast_one],
        Real.rpow_natCast]
    rw [hrpow_eq]
    have hstep1 : (1 - lam ^ d) * (V₀ * R ^ d) ≤ (d : ℝ) * C_dil * V₀ * R ^ (d - 1) := by
      have hRd : R ^ d = R * R ^ (d - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel hd, pow_succ']
      calc (1 - lam ^ d) * (V₀ * R ^ d)
          ≤ ((d : ℝ) * C_dil / R) * (V₀ * (R * R ^ (d - 1))) := by
            rw [← hRd]
            exact mul_le_mul_of_nonneg_right hbern (mul_nonneg hV₀_nn (pow_nonneg hR_pos.le _))
        _ = (d : ℝ) * C_dil * V₀ * R ^ (d - 1) := by field_simp [hR_pos.ne']
    have hstep2 : (d : ℝ) * C_dil * V₀ * R ^ (d - 1) ≤
        (d : ℝ) * C_dil * V₀ * (1 + K_U) ^ (d - 1) * (n : ℝ) ^ (d - 1) := by
      have hpow : R ^ (d - 1) ≤ (1 + K_U) ^ (d - 1) * (n : ℝ) ^ (d - 1) := by
        rw [← mul_pow]; exact pow_le_pow_left₀ hR_pos.le hR_le (d - 1)
      have hfac : 0 ≤ (d : ℝ) * C_dil * V₀ := by positivity
      calc (d : ℝ) * C_dil * V₀ * R ^ (d - 1)
          ≤ (d : ℝ) * C_dil * V₀ * ((1 + K_U) ^ (d - 1) * (n : ℝ) ^ (d - 1)) :=
            mul_le_mul_of_nonneg_left hpow hfac
        _ = (d : ℝ) * C_dil * V₀ * (1 + K_U) ^ (d - 1) * (n : ℝ) ^ (d - 1) := by ring
    have hdiv : (Group.sphericalGrowth S n : ℝ) ≤
        ((d : ℝ) * C_dil * V₀ * (1 + K_U) ^ (d - 1) / V_U) * (n : ℝ) ^ (d - 1) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hvol_pos]
      exact hreal_ineq.trans (hstep1.trans hstep2)
    have hCbig : (d : ℝ) * C_dil * V₀ * (1 + K_U) ^ (d - 1) / V_U ≤ max C_big C_small :=
      (by dsimp only [C_big]; linarith : _ ≤ C_big).trans (le_max_left _ _)
    exact hdiv.trans (mul_le_mul_of_nonneg_right hCbig (pow_nonneg (Nat.cast_nonneg n) _))
  · -- Small `n < N₀`: crude bound by `wordGrowth S N₀`.
    have hlt : n ≤ N₀ := le_of_not_ge hbig
    have h1 : Group.sphericalGrowth S n ≤ Group.wordGrowth S N₀ :=
      (Group.sphericalGrowth_le_wordGrowth S n).trans (Group.monotone_wordGrowth S hlt)
    have hpow_ge1 : (1 : ℝ) ≤ (n : ℝ) ^ ((d : ℝ) - 1) := by
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have hd1 : (0 : ℝ) ≤ (d : ℝ) - 1 := by
        have : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
        linarith
      exact Real.one_le_rpow hn1 hd1
    have h1r : (Group.sphericalGrowth S n : ℝ) ≤ C_small := by
      have : (Group.sphericalGrowth S n : ℝ) ≤ (Group.wordGrowth S N₀ : ℝ) := by exact_mod_cast h1
      dsimp only [C_small]; linarith
    calc (Group.sphericalGrowth S n : ℝ)
        ≤ C_small * 1 := by linarith
      _ ≤ max C_big C_small * (n : ℝ) ^ ((d : ℝ) - 1) :=
          mul_le_mul (le_max_right _ _) hpow_ge1 zero_le_one
            (le_trans (by positivity : (0 : ℝ) ≤ C_small) (le_max_right _ _))

end DilationAndVolume

end PaperLib.GroupTheory.Growth
