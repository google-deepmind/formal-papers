module

public import PaperLib.Analysis.Approximation.ConvolutionalNetwork.Basic
public import PaperLib.Probability.EmpiricalProcess.PseudoDimension
public import PaperLib.Probability.EmpiricalProcess.Generalization

import PaperLib.Geometry.RealAlgebraic.SignPatterns
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Pointwise Separability and Pseudo-Dimension Bounds for Expansive Deep Convolutional Networks

Pointwise separability (`HasCountablePointwiseDense`) and the Bartlett--Harvey--Liaw--Mehrabian
pseudo-dimension upper bound `Pdim(ℋ_{L, s}) ≤ 40 * L * n_{L, s} * log d_{L, s}` for
depth-`L` expansive deep convolutional neural networks (`ConvolutionalNetwork.EDCNN`) on
`EuclideanSpace ℝ (Fin d)` via inductive cell partitioning and Warren's polynomial sign-pattern
theorem.

## Main declarations

* `ConvolutionalNetwork.EDCNN.hasCountablePointwiseDense_hypothesisSpace`:
  pointwise separability of `hypothesisSpace d L s` for all `d, L, s : ℕ`.
* `ConvolutionalNetwork.EDCNN.hasPseudoDimLe_hypothesisSpace`:
  `HasPseudoDimLe (hypothesisSpace d L s)` bound
  `⌊40 * L * freeParamCount L s d * log (neuronCount L s d)⌋₊` for `1 ≤ d` and `1 ≤ L`.
* `ConvolutionalNetwork.EDCNN.pseudoDim_hypothesisSpace_le`:
  `pseudoDim (hypothesisSpace d L s)` bound
  `⌊40 * L * freeParamCount L s d * log (neuronCount L s d)⌋₊` for `1 ≤ d` and `1 ≤ L`.
* Non-vacuity and sharpness witnesses:
  `ConvolutionalNetwork.EDCNN.witness_pseudoDim_upper_fin2`,
  `ConvolutionalNetwork.EDCNN.witness_pseudoShatters_fin2`,
  `ConvolutionalNetwork.EDCNN.witness_not_hasPseudoDimLe_depth_zero`.

## References

* Shao-Bo Lin, Kaidong Wang, Yao Wang, Ding-Xuan Zhou, *Universal Consistency of Deep
  Convolutional Neural Networks*, arXiv:2106.12498 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace ConvolutionalNetwork.EDCNN

/-! ### 1. Pointwise Separability -/

section PointwiseSeparability

/-- The `EDCNN` hypothesis space `hypothesisSpace d L s` admits a countable pointwise-dense
subclass on `EuclideanSpace ℝ (Fin d)` for all `d, L, s : ℕ`. -/
theorem hasCountablePointwiseDense_hypothesisSpace (d L s : ℕ) :
    ProbabilityTheory.HasCountablePointwiseDense (hypothesisSpace d L s) := by
  let Φ : (Fin (freeParamCount L s d) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ :=
    fun v x ↦ eval ((flattenEquiv d L s).symm v) x
  have hcont : ∀ x : EuclideanSpace ℝ (Fin d), Continuous (fun v ↦ Φ v x) := fun x ↦
    (continuous_eval_uncurry d L s).comp (continuous_id.prodMk continuous_const)
  have himg : Φ '' (Set.univ : Set (Fin (freeParamCount L s d) → ℝ)) = hypothesisSpace d L s := by
    rw [hypothesisSpace_def, Set.image_univ]
    ext f
    simp only [Set.mem_range, Φ]
    refine ⟨fun ⟨v, hv⟩ ↦ ⟨(flattenEquiv d L s).symm v, hv⟩, fun ⟨θ, hθ⟩ ↦ ?_⟩
    refine ⟨flattenEquiv d L s θ, ?_⟩
    rw [Equiv.symm_apply_apply]
    exact hθ
  rw [← himg]
  exact ProbabilityTheory.hasCountablePointwiseDense_image_of_continuous Set.univ Φ hcont

end PointwiseSeparability

/-! ### 2. Warren Sign-Pattern Perturbation and Inductive Cell Partition -/

section PseudoDimensionBound

noncomputable section

private lemma card_boolSignImage_le_warren {n m deg : ℕ} (hdeg_pos : 1 ≤ deg) (hn : 1 ≤ n)
    (hnm : n ≤ m) (P : Fin m → MvPolynomial (Fin n) ℝ) (hdeg : ∀ i, (P i).totalDegree ≤ deg)
    (T : Finset (Fin n → ℝ)) :
    ((T.image fun θ i ↦ decide (0 < MvPolynomial.eval θ (P i))).card : ℝ) ≤
      (Real.exp 1 * (deg : ℝ) ^ 2 * (m : ℝ) / (n : ℝ)) ^ n := by
  classical
  let posVals : Finset ℝ :=
    ((T ×ˢ (Finset.univ : Finset (Fin m))).image fun p ↦ MvPolynomial.eval p.1 (P p.2)).filter
      (0 < ·)
  let δ : ℝ := if h : posVals.Nonempty then posVals.min' h / 2 else 1
  have hδ_lt : ∀ θ ∈ T, ∀ i : Fin m, 0 < MvPolynomial.eval θ (P i) →
      δ < MvPolynomial.eval θ (P i) := by
    intro θ hθ i hpos
    have hmem : MvPolynomial.eval θ (P i) ∈ posVals :=
      Finset.mem_filter.mpr
        ⟨Finset.mem_image.mpr ⟨(θ, i), Finset.mem_product.mpr ⟨hθ, Finset.mem_univ i⟩, rfl⟩,
         hpos⟩
    have hne : posVals.Nonempty := ⟨_, hmem⟩
    have hmin_le : posVals.min' hne ≤ MvPolynomial.eval θ (P i) :=
      Finset.min'_le posVals _ hmem
    have hmin_pos : 0 < posVals.min' hne :=
      (Finset.mem_filter.mp (Finset.min'_mem posVals hne)).2
    simp only [δ, hne, ↓reduceDIte]
    linarith
  have hδ_pos : 0 < δ := by
    by_cases h : posVals.Nonempty
    · simp only [δ, h, ↓reduceDIte]
      have hmin_pos : 0 < posVals.min' h :=
        (Finset.mem_filter.mp (Finset.min'_mem posVals h)).2
      linarith
    · simp [δ, h]
  let Q : Fin m → MvPolynomial (Fin n) ℝ := fun i ↦ P i - MvPolynomial.C δ
  have hQ_deg : ∀ i, (Q i).totalDegree ≤ deg := fun i ↦
    (MvPolynomial.totalDegree_sub_C_le (P i) δ).trans (hdeg i)
  have hQ_nz : ∀ θ ∈ T, ∀ i : Fin m, MvPolynomial.eval θ (Q i) ≠ 0 := by
    intro θ hθ i
    simp only [Q, map_sub, MvPolynomial.eval_C]
    rcases lt_or_ge 0 (MvPolynomial.eval θ (P i)) with hpos | hle
    · exact ne_of_gt (sub_pos.mpr (hδ_lt θ hθ i hpos))
    · exact ne_of_lt (by linarith)
  have hQ_sign : ∀ θ ∈ T, ∀ i : Fin m,
      decide (0 < MvPolynomial.eval θ (Q i)) = decide (0 < MvPolynomial.eval θ (P i)) := by
    intro θ hθ i
    simp only [Q, map_sub, MvPolynomial.eval_C]
    rcases lt_or_ge 0 (MvPolynomial.eval θ (P i)) with hpos | hle
    · have h1 : 0 < MvPolynomial.eval θ (P i) - δ := sub_pos.mpr (hδ_lt θ hθ i hpos)
      simp [hpos, h1]
    · have h1 : ¬ (0 < MvPolynomial.eval θ (P i) - δ) := by linarith
      have h2 : ¬ (0 < MvPolynomial.eval θ (P i)) := not_lt.mpr hle
      simp [h1, h2]
  let img : Finset (Fin m → Bool) := T.image fun θ i ↦ decide (0 < MvPolynomial.eval θ (P i))
  have hsub : (img : Set (Fin m → Bool)) ⊆ PaperLib.MvPolynomial.strictBoolSignPatterns Q := by
    intro σ hσ
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hσ) with ⟨θ, hθ, rfl⟩
    refine (PaperLib.MvPolynomial.mem_strictBoolSignPatterns_iff Q _).mpr
      ⟨θ, hQ_nz θ hθ, funext fun i ↦ ?_⟩
    exact hQ_sign θ hθ i
  have hfin_sp : Finite (PaperLib.MvPolynomial.strictSignPatterns Q) :=
    (PaperLib.MvPolynomial.strictSignPatterns_finite Q).to_subtype
  have hfin_bool : Finite (PaperLib.MvPolynomial.strictBoolSignPatterns Q) :=
    Finite.of_equiv _ (PaperLib.MvPolynomial.strictSignPatternsEquivBool Q)
  let emb : img → PaperLib.MvPolynomial.strictBoolSignPatterns Q := fun σ ↦ ⟨σ.val, hsub σ.property⟩
  have hemb_inj : Function.Injective emb := fun a b hab ↦
    Subtype.ext (congrArg
      (Subtype.val : PaperLib.MvPolynomial.strictBoolSignPatterns Q → Fin m → Bool) hab)
  have hcard_le : img.card ≤ Nat.card (PaperLib.MvPolynomial.strictSignPatterns Q) := by
    have h1 := Nat.card_le_card_of_injective emb hemb_inj
    rw [PaperLib.MvPolynomial.natCard_strictBoolSignPatterns Q, Nat.card_eq_fintype_card,
      Fintype.card_coe] at h1
    exact h1
  exact (Nat.cast_le.mpr hcard_le).trans
    (PaperLib.MvPolynomial.card_strictSignPatterns_le_warren hdeg_pos hn hnm Q hQ_deg)

private def filterIdx {d L s : ℕ} (k : Fin L) (r : Fin (s + 1)) : Fin (freeParamCount L s d) :=
  ⟨(Fin.castAdd (∑ j ∈ Finset.range L, (d + (j + 1) * s))
      (Fin.castAdd (d + L * s) (finProdFinEquiv (r, k)))).val, by
    rw [freeParamCount_def]; exact Fin.isLt _⟩

private lemma eval_X_filterIdx {d L s : ℕ} (v : Fin (freeParamCount L s d) → ℝ)
    (k : Fin L) (r : Fin (s + 1)) :
    MvPolynomial.eval v (MvPolynomial.X (filterIdx k r)) =
      ((flattenEquiv d L s).symm v).filters k r := by
  rw [MvPolynomial.eval_X, flattenEquiv_symm_apply, unflatten_filters]
  exact congrArg v (Fin.ext rfl)

private def biasIdx {d L s : ℕ} (k : Fin L) (j : Fin (d + (k.val + 1) * s)) :
    Fin (freeParamCount L s d) :=
  ⟨(Fin.natAdd ((s + 1) * L + (d + L * s)) (biasFlatEquiv d L s ⟨k, j⟩)).val, by
    rw [freeParamCount_def]; exact Fin.isLt _⟩

private lemma eval_X_biasIdx {d L s : ℕ} (v : Fin (freeParamCount L s d) → ℝ)
    (k : Fin L) (j : Fin (d + (k.val + 1) * s)) :
    MvPolynomial.eval v (MvPolynomial.X (biasIdx k j)) =
      ((flattenEquiv d L s).symm v).biases k j := by
  rw [MvPolynomial.eval_X, flattenEquiv_symm_apply, unflatten_biases]
  exact congrArg v (Fin.ext rfl)

private def outIdx {d L s : ℕ} (j : Fin (d + L * s)) : Fin (freeParamCount L s d) :=
  ⟨(Fin.castAdd (∑ k ∈ Finset.range L, (d + (k + 1) * s))
      (Fin.natAdd ((s + 1) * L) j)).val, by
    rw [freeParamCount_def]; exact Fin.isLt _⟩

private lemma eval_X_outIdx {d L s : ℕ} (v : Fin (freeParamCount L s d) → ℝ)
    (j : Fin (d + L * s)) :
    MvPolynomial.eval v (MvPolynomial.X (outIdx j)) =
      ((flattenEquiv d L s).symm v).outWeights j := by
  rw [MvPolynomial.eval_X, flattenEquiv_symm_apply, unflatten_outWeights]
  exact congrArg v (Fin.ext rfl)

private lemma hiddenState_cast_eq {d L s : ℕ} (θ : Params d L s) (x : EuclideanSpace ℝ (Fin d))
    {a b : Fin (L + 1)} (hab : a = b) (j : Fin (d + a.val * s)) :
    hiddenState θ x a j = hiddenState θ x b (j.cast (by rw [hab])) := by subst hab; rfl

private lemma list_flatMap_length_le {α β : Type*} (l : List α) (f : α → List β)
    {B : ℝ} (hf : ∀ a ∈ l, ((f a).length : ℝ) ≤ B) :
    ((l.flatMap f).length : ℝ) ≤ (l.length : ℝ) * B := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.cast_add,
      Nat.cast_one]
    have ha := hf a List.mem_cons_self
    have hl := ih (fun x hx ↦ hf x (List.mem_cons_of_mem _ hx))
    linarith

private lemma finset_card_le_list_mul {α β : Type*}
    (l : List α) (g : α → Finset β) (S : Finset β)
    (hcov : ∀ b ∈ S, ∃ a ∈ l, b ∈ g a) {C : ℝ}
    (hbnd : ∀ a ∈ l, ((g a).card : ℝ) ≤ C) :
    (S.card : ℝ) ≤ (l.length : ℝ) * C := by
  classical
  induction l generalizing S with
  | nil =>
    have hS : S = ∅ := Finset.eq_empty_of_forall_notMem fun b hb ↦ by
      obtain ⟨a, ha, _⟩ := hcov b hb
      simp at ha
    simp [hS]
  | cons a l ih =>
    have hsub : S ⊆ g a ∪ (S \ g a) := fun b hb ↦ by
      by_cases hga : b ∈ g a
      · exact Finset.mem_union_left _ hga
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hb, hga⟩)
    have hcov' : ∀ b ∈ S \ g a, ∃ a' ∈ l, b ∈ g a' := fun b hb ↦ by
      obtain ⟨hbS, hba⟩ := Finset.mem_sdiff.mp hb
      obtain ⟨a', ha', hba'⟩ := hcov b hbS
      rcases List.mem_cons.mp ha' with rfl | ha'l
      · exact False.elim (hba hba')
      · exact ⟨a', ha'l, hba'⟩
    have ih' := ih (S \ g a) hcov' (fun x hx ↦ hbnd x (List.mem_cons_of_mem _ hx))
    have ha_bnd := hbnd a List.mem_cons_self
    have hcard : (S.card : ℝ) ≤ ((g a).card : ℝ) + ((S \ g a).card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
    linarith

private lemma one_le_freeParamCount {d L s : ℕ} (hd : 1 ≤ d) :
    1 ≤ freeParamCount L s d := by
  rw [freeParamCount_def]; omega

private lemma lt_neuronCount_add {d L s : ℕ} (hd : 1 ≤ d) :
    L + 2 ≤ neuronCount L s d := by
  rw [neuronCount_def]
  have hsum : L * d ≤ ∑ k ∈ Finset.range L, (d + (k + 1) * s) := by
    calc L * d = ∑ _k ∈ Finset.range L, d := by simp
      _ ≤ ∑ k ∈ Finset.range L, (d + (k + 1) * s) :=
        Finset.sum_le_sum fun _ _ ↦ Nat.le_add_right _ _
  have hLd : L ≤ L * d := Nat.le_mul_of_pos_right L hd
  omega

private lemma layer_width_le_neuronCount {d L s k : ℕ} (hk : k < L) :
    d + (k + 1) * s ≤ neuronCount L s d := by
  rw [neuronCount_def]
  have hmem : k ∈ Finset.range L := Finset.mem_range.mpr hk
  have hle : d + (k + 1) * s ≤ ∑ j ∈ Finset.range L, (d + (j + 1) * s) :=
    Finset.single_le_sum (f := fun j ↦ d + (j + 1) * s) (fun _ _ ↦ Nat.zero_le _) hmem
  omega

private lemma freeParamCount_le_three_mul_neuronCount {d L s : ℕ} (hd : 1 ≤ d) (hL : 1 ≤ L) :
    freeParamCount L s d ≤ 3 * neuronCount L s d := by
  rw [freeParamCount_def, neuronCount_def]
  have h1 : (s + 1) * L ≤ ∑ k ∈ Finset.range L, (d + (k + 1) * s) := by
    calc (s + 1) * L = L * (1 + s) := by ring
      _ = ∑ _k ∈ Finset.range L, (1 + s) := by simp
      _ ≤ ∑ k ∈ Finset.range L, (d + (k + 1) * s) := Finset.sum_le_sum fun k _ ↦ by
        have hk1 : s ≤ (k + 1) * s := Nat.le_mul_of_pos_left s (Nat.succ_pos k)
        omega
  have h2 : d + L * s ≤ ∑ k ∈ Finset.range L, (d + (k + 1) * s) := by
    have hmem : L - 1 ∈ Finset.range L := Finset.mem_range.mpr (by omega)
    have hle := Finset.single_le_sum (f := fun k ↦ d + (k + 1) * s)
      (fun _ _ ↦ Nat.zero_le _) hmem
    rwa [Nat.sub_add_cancel hL] at hle
  omega

private def preActPoly {d L s m k : ℕ} (hk : k < L)
    (H : Fin m → Fin (d + k * s) → MvPolynomial (Fin (freeParamCount L s d)) ℝ)
    (i : Fin m) (j : Fin (d + (k + 1) * s)) :
    MvPolynomial (Fin (freeParamCount L s d)) ℝ :=
  let kFin : Fin L := ⟨k, hk⟩
  (∑ ℓ : Fin (d + k * s),
    if h : ℓ.val ≤ j.val ∧ j.val - ℓ.val ≤ s then
      MvPolynomial.X (filterIdx kFin ⟨j.val - ℓ.val, Nat.lt_succ_of_le h.2⟩) * H i ℓ
    else 0) +
  MvPolynomial.X (biasIdx kFin j)

private lemma totalDegree_preActPoly_le {d L s m k : ℕ} (hk : k < L)
    {H : Fin m → Fin (d + k * s) → MvPolynomial (Fin (freeParamCount L s d)) ℝ}
    (hH_deg : ∀ i j, (H i j).totalDegree ≤ k) (i : Fin m) (j : Fin (d + (k + 1) * s)) :
    (preActPoly hk H i j).totalDegree ≤ k + 1 := by
  dsimp only [preActPoly]
  refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
  · refine MvPolynomial.totalDegree_finsetSum_le fun ℓ _ ↦ ?_
    split_ifs with h
    · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      have hx : (MvPolynomial.X (filterIdx (⟨k, hk⟩ : Fin L)
          ⟨j.val - ℓ.val, Nat.lt_succ_of_le h.2⟩) :
          MvPolynomial (Fin (freeParamCount L s d)) ℝ).totalDegree ≤ 1 :=
        (MvPolynomial.totalDegree_X _).le
      have hh := hH_deg i ℓ
      omega
    · simp
  · exact (MvPolynomial.totalDegree_X _).le.trans (by omega)

private lemma eval_preActPoly {d L s m k : ℕ} (hk : k < L)
    {H : Fin m → Fin (d + k * s) → MvPolynomial (Fin (freeParamCount L s d)) ℝ}
    {x : Fin m → EuclideanSpace ℝ (Fin d)}
    {v : Fin (freeParamCount L s d) → ℝ}
    (hH_eval : ∀ i ℓ, MvPolynomial.eval v (H i ℓ) =
      hiddenState ((flattenEquiv d L s).symm v) (x i) ⟨k, Nat.lt_succ_of_le hk.le⟩ ℓ)
    (i : Fin m) (j : Fin (d + (k + 1) * s)) :
    max 0 (MvPolynomial.eval v (preActPoly hk H i j)) =
      hiddenState ((flattenEquiv d L s).symm v) (x i) ⟨k + 1, Nat.succ_lt_succ hk⟩ j := by
  let kFin : Fin L := ⟨k, hk⟩
  have hsucc : (⟨k + 1, Nat.succ_lt_succ hk⟩ : Fin (L + 1)) = kFin.succ := Fin.ext rfl
  rw [hiddenState_cast_eq _ _ hsucc j, hiddenState_succ]
  dsimp only [preActPoly]
  rw [map_add, map_sum, eval_X_biasIdx]
  congr 1
  congr 1
  rw [expansiveConv_apply]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  have hcast_val :
      (j.cast (by rw [Fin.val_castSucc, Nat.succ_mul, Nat.add_assoc] :
        d + (kFin.castSucc.val + 1) * s = d + kFin.castSucc.val * s + s)).val = j.val := rfl
  simp only [Fin.val_cast]
  split_ifs with h
  · rw [map_mul, eval_X_filterIdx, hH_eval i ℓ]
    have hcs : kFin.castSucc = ⟨k, Nat.lt_succ_of_le hk.le⟩ := Fin.ext rfl
    rw [hiddenState_cast_eq _ _ hcs ℓ]
    rfl
  · simp

private def refineCell {d L s m k : ℕ} (hk : k < L)
    (cell : Finset (Fin (freeParamCount L s d) → ℝ) ×
      (Fin m → Fin (d + k * s) → MvPolynomial (Fin (freeParamCount L s d)) ℝ)) :
    List (Finset (Fin (freeParamCount L s d) → ℝ) ×
      (Fin m → Fin (d + (k + 1) * s) → MvPolynomial (Fin (freeParamCount L s d)) ℝ)) :=
  let T := cell.1
  let H := cell.2
  let M := m * (d + (k + 1) * s)
  let P_flat : Fin M → MvPolynomial (Fin (freeParamCount L s d)) ℝ := fun idx ↦
    let p := finProdFinEquiv.symm idx
    preActPoly hk H p.1 p.2
  let σ_of : (Fin (freeParamCount L s d) → ℝ) → (Fin M → Bool) := fun v idx ↦
    decide (0 < MvPolynomial.eval v (P_flat idx))
  (T.image σ_of).toList.map fun γ ↦
    (T.filter (fun v ↦ σ_of v = γ),
     fun i j ↦ if γ (finProdFinEquiv (i, j)) then preActPoly hk H i j else 0)

private lemma refineCell_length_le {d L s m k : ℕ} (hd : 1 ≤ d) (hk : k < L)
    (hm : freeParamCount L s d ≤ m)
    (cell : Finset (Fin (freeParamCount L s d) → ℝ) ×
      (Fin m → Fin (d + k * s) → MvPolynomial (Fin (freeParamCount L s d)) ℝ))
    (hH_deg : ∀ i j, (cell.2 i j).totalDegree ≤ k) :
    ((refineCell hk cell).length : ℝ) ≤
      (Real.exp 1 * (neuronCount L s d : ℝ) ^ 3 * (m : ℝ)) ^ (freeParamCount L s d) := by
  classical
  let T := cell.1
  let H := cell.2
  let M := m * (d + (k + 1) * s)
  let P_flat : Fin M → MvPolynomial (Fin (freeParamCount L s d)) ℝ := fun idx ↦
    let p := finProdFinEquiv.symm idx
    preActPoly hk H p.1 p.2
  have hn_pos : 1 ≤ freeParamCount L s d := one_le_freeParamCount hd
  have hM_le : freeParamCount L s d ≤ M :=
    hm.trans (Nat.le_mul_of_pos_right m (by omega))
  have hdeg_P : ∀ idx, (P_flat idx).totalDegree ≤ k + 1 := fun idx ↦
    totalDegree_preActPoly_le hk hH_deg _ _
  have hwarren := card_boolSignImage_le_warren (by omega : 1 ≤ k + 1) hn_pos hM_le P_flat hdeg_P T
  have hlen : (refineCell hk cell).length =
      (T.image fun v idx ↦ decide (0 < MvPolynomial.eval v (P_flat idx))).card := by
    simp only [refineCell, List.length_map, Finset.length_toList]
    rfl
  rw [hlen]
  refine hwarren.trans (pow_le_pow_left₀ (by positivity) ?_ _)
  have hkD : ((k + 1 : ℕ) : ℝ) ≤ (neuronCount L s d : ℝ) := by
    have h1 : L + 2 ≤ neuronCount L s d := lt_neuronCount_add hd
    exact Nat.cast_le.mpr (by omega)
  have hwD : ((d + (k + 1) * s : ℕ) : ℝ) ≤ (neuronCount L s d : ℝ) := by
    exact Nat.cast_le.mpr (layer_width_le_neuronCount hk)
  have hn_ge1 : (1 : ℝ) ≤ (freeParamCount L s d : ℝ) := by exact_mod_cast hn_pos
  have hM_cast : (M : ℝ) = (m : ℝ) * ((d + (k + 1) * s : ℕ) : ℝ) := by push_cast [M]; rfl
  rw [hM_cast]
  calc Real.exp 1 * ((k + 1 : ℕ) : ℝ) ^ 2 * ((m : ℝ) * ((d + (k + 1) * s : ℕ) : ℝ)) /
        (freeParamCount L s d : ℝ)
      ≤ Real.exp 1 * ((k + 1 : ℕ) : ℝ) ^ 2 * ((m : ℝ) * ((d + (k + 1) * s : ℕ) : ℝ)) :=
        div_le_self (by positivity) hn_ge1
    _ ≤ Real.exp 1 * (neuronCount L s d : ℝ) ^ 2 * ((m : ℝ) * (neuronCount L s d : ℝ)) := by
        gcongr
    _ = Real.exp 1 * (neuronCount L s d : ℝ) ^ 3 * (m : ℝ) := by ring

private lemma refineCell_cover {d L s m k : ℕ} (hk : k < L)
    (cell : Finset (Fin (freeParamCount L s d) → ℝ) ×
      (Fin m → Fin (d + k * s) → MvPolynomial (Fin (freeParamCount L s d)) ℝ))
    {v : Fin (freeParamCount L s d) → ℝ} (hv : v ∈ cell.1) :
    ∃ cell' ∈ refineCell hk cell, v ∈ cell'.1 := by
  classical
  dsimp only [refineCell]
  let P_flat : Fin (m * (d + (k + 1) * s)) → MvPolynomial (Fin (freeParamCount L s d)) ℝ :=
    fun idx ↦ let p := finProdFinEquiv.symm idx; preActPoly hk cell.2 p.1 p.2
  let σ_of : (Fin (freeParamCount L s d) → ℝ) → Fin (m * (d + (k + 1) * s)) → Bool :=
    fun w idx ↦ decide (0 < MvPolynomial.eval w (P_flat idx))
  refine ⟨_, List.mem_map.mpr ⟨σ_of v, Finset.mem_toList.mpr (Finset.mem_image_of_mem _ hv), rfl⟩,
    ?_⟩
  exact Finset.mem_filter.mpr ⟨hv, rfl⟩

private lemma refineCell_props {d L s m k : ℕ} (hk : k < L)
    {x : Fin m → EuclideanSpace ℝ (Fin d)}
    {cell : Finset (Fin (freeParamCount L s d) → ℝ) ×
      (Fin m → Fin (d + k * s) → MvPolynomial (Fin (freeParamCount L s d)) ℝ)}
    (hdeg : ∀ i j, (cell.2 i j).totalDegree ≤ k)
    (heval : ∀ v ∈ cell.1, ∀ i j, MvPolynomial.eval v (cell.2 i j) =
      hiddenState ((flattenEquiv d L s).symm v) (x i) ⟨k, Nat.lt_succ_of_le hk.le⟩ j)
    {cell' : Finset (Fin (freeParamCount L s d) → ℝ) ×
      (Fin m → Fin (d + (k + 1) * s) → MvPolynomial (Fin (freeParamCount L s d)) ℝ)}
    (hmem : cell' ∈ refineCell hk cell) :
    (∀ i j, (cell'.2 i j).totalDegree ≤ k + 1) ∧
    (∀ v ∈ cell'.1, ∀ i j, MvPolynomial.eval v (cell'.2 i j) =
      hiddenState ((flattenEquiv d L s).symm v) (x i) ⟨k + 1, Nat.succ_lt_succ hk⟩ j) := by
  classical
  dsimp only [refineCell] at hmem
  rcases List.mem_map.mp hmem with ⟨γ, _, rfl⟩
  refine ⟨fun i j ↦ ?_, fun v hv i j ↦ ?_⟩
  · dsimp only
    split_ifs
    · exact totalDegree_preActPoly_le hk hdeg i j
    · simp
  · have hv' := Finset.mem_filter.mp hv
    have hT : v ∈ cell.1 := hv'.1
    have hγ : γ (finProdFinEquiv (i, j)) =
        decide (0 < MvPolynomial.eval v (preActPoly hk cell.2 i j)) := by
      rw [← hv'.2]
      simp [finProdFinEquiv.symm_apply_apply]
    dsimp only
    rw [hγ, ← eval_preActPoly hk (heval v hT) i j]
    by_cases hpos : 0 < MvPolynomial.eval v (preActPoly hk cell.2 i j)
    · simp [hpos, max_eq_right hpos.le]
    · simp [hpos, max_eq_left (not_lt.mp hpos)]

private lemma partition_layers {d L s m : ℕ} (hd : 1 ≤ d)
    (hm : freeParamCount L s d ≤ m) (x : Fin m → EuclideanSpace ℝ (Fin d))
    (S : Finset (Fin (freeParamCount L s d) → ℝ)) :
    ∀ (k : ℕ) (hk : k ≤ L),
      ∃ parts : List (Finset (Fin (freeParamCount L s d) → ℝ) ×
          (Fin m → Fin (d + k * s) → MvPolynomial (Fin (freeParamCount L s d)) ℝ)),
        (parts.length : ℝ) ≤
          (Real.exp 1 * (neuronCount L s d : ℝ) ^ 3 * (m : ℝ)) ^ (k * freeParamCount L s d) ∧
        (∀ v ∈ S, ∃ p ∈ parts, v ∈ p.1) ∧
        (∀ p ∈ parts, ∀ i j, (p.2 i j).totalDegree ≤ k) ∧
        (∀ p ∈ parts, ∀ v ∈ p.1, ∀ i j, MvPolynomial.eval v (p.2 i j) =
          hiddenState ((flattenEquiv d L s).symm v) (x i) ⟨k, Nat.lt_succ_of_le hk⟩ j) := by
  intro k hk
  induction k with
  | zero =>
    let H0 : Fin m → Fin (d + 0 * s) → MvPolynomial (Fin (freeParamCount L s d)) ℝ :=
      fun i j ↦ MvPolynomial.C ((x i).ofLp (j.cast (by simp)))
    refine ⟨[(S, H0)], ?_, ?_, ?_, ?_⟩
    · simp
    · intro v hv; exact ⟨(S, H0), List.mem_cons_self, hv⟩
    · intro p hp i j
      rcases List.mem_singleton.mp hp with rfl
      simp [H0]
    · intro p hp v _ i j
      rcases List.mem_singleton.mp hp with rfl
      have h0 : (⟨0, Nat.lt_succ_of_le hk⟩ : Fin (L + 1)) = 0 := Fin.ext rfl
      rw [hiddenState_cast_eq _ _ h0 j, hiddenState_zero]
      simp [H0]
  | succ k ih =>
    have hk_le : k ≤ L := Nat.le_of_succ_le hk
    have hk_lt : k < L := hk
    obtain ⟨parts, hlen, hcov, hdeg, heval⟩ := ih hk_le
    refine ⟨parts.flatMap (refineCell hk_lt), ?_, ?_, ?_, ?_⟩
    · have hB : 0 ≤ (Real.exp 1 * (neuronCount L s d : ℝ) ^ 3 * (m : ℝ)) ^
          (freeParamCount L s d) := by positivity
      have hflat := list_flatMap_length_le parts (refineCell hk_lt) fun p hp ↦
        refineCell_length_le hd hk_lt hm p (hdeg p hp)
      have hmul := mul_le_mul_of_nonneg_right hlen hB
      refine hflat.trans (hmul.trans_eq ?_)
      rw [← pow_add, Nat.succ_mul]
    · intro v hv
      obtain ⟨p, hp, hvp⟩ := hcov v hv
      obtain ⟨q, hq, hvq⟩ := refineCell_cover hk_lt p hvp
      exact ⟨q, List.mem_flatMap.mpr ⟨p, hp, hq⟩, hvq⟩
    · intro q hq
      obtain ⟨p, hp, hqp⟩ := List.mem_flatMap.mp hq
      exact (refineCell_props hk_lt (hdeg p hp) (heval p hp) hqp).1
    · intro q hq v hv i j
      obtain ⟨p, hp, hqp⟩ := List.mem_flatMap.mp hq
      exact (refineCell_props hk_lt (hdeg p hp) (heval p hp) hqp).2 v hv i j

private lemma log_bound_contradiction {L n D m : ℕ} (hL : 1 ≤ L) (hn : 1 ≤ n) (hD : 3 ≤ D)
    (hm : 1 ≤ m) (hn_le : n ≤ 3 * D) (hL_lt : L < D)
    (hpow : (2 : ℝ) ^ m ≤ (Real.exp 1 * (D : ℝ) ^ 3 * (m : ℝ)) ^ (2 * L * n)) :
    (m : ℝ) ≤ 40 * (L : ℝ) * (n : ℝ) * Real.log (D : ℝ) := by
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (by omega : 0 < D)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hD_ge3 : (3 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
  have hlog := Real.log_le_log (by positivity) hpow
  rw [Real.log_pow, Real.log_pow,
    Real.log_mul (by positivity) hm_pos.ne',
    Real.log_mul (Real.exp_pos 1).ne' (by positivity),
    Real.log_exp, Real.log_pow] at hlog
  push_cast at hlog
  let K : ℝ := 2 * (L : ℝ) * (n : ℝ)
  have hK_pos : 0 < K := by positivity
  have hu_pos : 0 < (m : ℝ) / (4 * K) := by positivity
  have hlog_u := Real.log_le_sub_one_of_pos hu_pos
  have hm_eq : (m : ℝ) = (4 * K) * ((m : ℝ) / (4 * K)) := by field_simp
  have hlog_m : Real.log (m : ℝ) ≤ Real.log (4 * K) + (m : ℝ) / (4 * K) - 1 := by
    calc Real.log (m : ℝ)
        = Real.log ((4 * K) * ((m : ℝ) / (4 * K))) := by rw [← hm_eq]
      _ = Real.log (4 * K) + Real.log ((m : ℝ) / (4 * K)) :=
          Real.log_mul (by positivity) hu_pos.ne'
      _ ≤ Real.log (4 * K) + ((m : ℝ) / (4 * K) - 1) := by linarith
      _ = Real.log (4 * K) + (m : ℝ) / (4 * K) - 1 := by ring
  have hK_bound : K * (1 + 3 * Real.log (D : ℝ) + Real.log (m : ℝ)) ≤
      K * (3 * Real.log (D : ℝ) + Real.log (4 * K)) + (m : ℝ) / 4 := by
    have h1 : 1 + 3 * Real.log (D : ℝ) + Real.log (m : ℝ) ≤
        3 * Real.log (D : ℝ) + Real.log (4 * K) + (m : ℝ) / (4 * K) := by linarith
    have h2 := mul_le_mul_of_nonneg_left h1 hK_pos.le
    have h3 : K * ((m : ℝ) / (4 * K)) = (m : ℝ) / 4 := by field_simp [hK_pos.ne']
    linarith
  have h4K_le : 4 * K ≤ (D : ℝ) ^ 5 := by
    have hL_leD : (L : ℝ) ≤ (D : ℝ) := by exact_mod_cast hL_lt.le
    have hn_leD : (n : ℝ) ≤ 3 * (D : ℝ) := by exact_mod_cast hn_le
    have h4K_eq : 4 * K = 8 * (L : ℝ) * (n : ℝ) := by dsimp [K]; ring
    have h24 : 8 * (L : ℝ) * (n : ℝ) ≤ 24 * (D : ℝ) ^ 2 := by nlinarith
    have hD2 : (9 : ℝ) ≤ (D : ℝ) ^ 2 := by nlinarith
    have hD3 : (27 : ℝ) ≤ (D : ℝ) ^ 3 := by nlinarith
    have h27 : 24 * (D : ℝ) ^ 2 ≤ (D : ℝ) ^ 5 := by nlinarith
    linarith
  have hlog_4K : Real.log (4 * K) ≤ 5 * Real.log (D : ℝ) := by
    have h1 := Real.log_le_log (by positivity) h4K_le
    rw [Real.log_pow] at h1
    simpa using h1
  have hlog_D_nn : 0 ≤ Real.log (D : ℝ) := Real.log_nonneg (by linarith)
  have hstep : (m : ℝ) * Real.log 2 ≤ 16 * (L : ℝ) * (n : ℝ) * Real.log (D : ℝ) + (m : ℝ) / 4 := by
    have h1 : K * (3 * Real.log (D : ℝ) + Real.log (4 * K)) ≤ K * (8 * Real.log (D : ℝ)) :=
      mul_le_mul_of_nonneg_left (by linarith) hK_pos.le
    have h2 : K * (8 * Real.log (D : ℝ)) = 16 * (L : ℝ) * (n : ℝ) * Real.log (D : ℝ) := by
      dsimp [K]; ring
    linarith
  have hlog2_gt : (2 : ℝ) / 3 < Real.log 2 := by
    have hexp2 : Real.exp 1 ^ 2 < (2 : ℝ) ^ 3 := by
      nlinarith [Real.exp_pos 1, Real.exp_one_lt_d9]
    have h1 := Real.log_lt_log (by positivity) hexp2
    rw [Real.log_pow, Real.log_pow, Real.log_exp] at h1
    push_cast at h1
    linarith
  have hm_frac : (5 : ℝ) / 12 * (m : ℝ) ≤ 16 * (L : ℝ) * (n : ℝ) * Real.log (D : ℝ) := by
    nlinarith
  have h_prod_nn : 0 ≤ (L : ℝ) * (n : ℝ) * Real.log (D : ℝ) := by positivity
  nlinarith

/-- **Bartlett--Harvey--Liaw--Mehrabian (2019) Theorem 7 for `EDCNN`**: for `1 ≤ d` and
`1 ≤ L`, `hypothesisSpace d L s` has pseudo-dimension at most
`⌊40 * L * freeParamCount L s d * Real.log (neuronCount L s d)⌋₊`. -/
theorem hasPseudoDimLe_hypothesisSpace {d L s : ℕ} (hd : 1 ≤ d) (hL : 1 ≤ L) :
    ProbabilityTheory.HasPseudoDimLe (hypothesisSpace d L s)
      (Nat.floor (40 * (L : ℝ) * (freeParamCount L s d : ℝ) *
        Real.log (neuronCount L s d : ℝ))) := by
  classical
  rw [ProbabilityTheory.hasPseudoDimLe_iff]
  set n : ℕ := freeParamCount L s d
  set D : ℕ := neuronCount L s d
  set boundNat : ℕ :=
    Nat.floor (40 * (L : ℝ) * (n : ℝ) * Real.log (D : ℝ))
  set m : ℕ := boundNat + 1
  intro x y hshat
  have hn_pos : 1 ≤ n := one_le_freeParamCount hd
  have hD_add : L + 2 ≤ D := lt_neuronCount_add hd
  have hD_ge3 : 3 ≤ D := by omega
  have hL_lt : L < D := by omega
  have hn_le_3D : n ≤ 3 * D := freeParamCount_le_three_mul_neuronCount hd hL
  have hlogD_gt : 1 < Real.log (D : ℝ) := by
    have hexp_lt : Real.exp 1 < (D : ℝ) := by
      have hD3 : (3 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD_ge3
      linarith [Real.exp_one_lt_d9]
    have h1 := Real.log_lt_log (Real.exp_pos 1) hexp_lt
    rwa [Real.log_exp] at h1
  have hn_le_m : n ≤ m := by
    have hL1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
    have hn0 : (0 : ℝ) ≤ (n : ℝ) := by positivity
    have hLlog : 1 ≤ (L : ℝ) * Real.log (D : ℝ) := by nlinarith
    have hreal : (n : ℝ) ≤ 40 * (L : ℝ) * (n : ℝ) * Real.log (D : ℝ) := by nlinarith
    have hfloor : n ≤ boundNat := Nat.le_floor hreal
    omega
  have hm_pos : 1 ≤ m := by omega
  have hpick : ∀ γ : Fin m → Bool, ∃ θ : Params d L s,
      ∀ i : Fin m, (y i < eval θ (x i)) ↔ γ i = true := fun γ ↦ by
    obtain ⟨f, hf, hiff⟩ := hshat γ
    obtain ⟨θ, rfl⟩ := mem_hypothesisSpace_iff.mp hf
    exact ⟨θ, hiff⟩
  choose θ hθ using hpick
  let S : Finset (Fin n → ℝ) :=
    (Finset.univ : Finset (Fin m → Bool)).image fun γ ↦ flatten (θ γ)
  obtain ⟨parts, hlen, hcov, hdeg, heval⟩ := partition_layers hd hn_le_m x S L le_rfl
  let Φ_out : (Fin n → ℝ) → (Fin m → Bool) :=
    fun v i ↦ decide (0 < eval ((flattenEquiv d L s).symm v) (x i) - y i)
  let B : ℝ := Real.exp 1 * (D : ℝ) ^ 3 * (m : ℝ)
  have hB_ge1 : 1 ≤ B := by
    have h1 : (1 : ℝ) < Real.exp 1 := by
      have h_exp1 := Real.add_one_le_exp (1 : ℝ)
      linarith
    have hD1 : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast (by omega : 1 ≤ D)
    have hD3 : (1 : ℝ) ≤ (D : ℝ) ^ 3 := one_le_pow₀ hD1
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_pos
    have hDm : (1 : ℝ) ≤ (D : ℝ) ^ 3 * (m : ℝ) := one_le_mul_of_one_le_of_one_le hD3 hm1
    dsimp [B]
    nlinarith
  have hcell_bnd : ∀ p ∈ parts, ((p.1.image Φ_out).card : ℝ) ≤ B ^ n := fun p hp ↦ by
    let Q : Fin m → MvPolynomial (Fin n) ℝ := fun i ↦
      (∑ j : Fin (d + L * s), MvPolynomial.X (outIdx j) * p.2 i j) - MvPolynomial.C (y i)
    have hQ_deg : ∀ i, (Q i).totalDegree ≤ L + 1 := fun i ↦ by
      refine (MvPolynomial.totalDegree_sub_C_le _ (y i)).trans ?_
      refine MvPolynomial.totalDegree_finsetSum_le fun j _ ↦ ?_
      refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      have hx : (MvPolynomial.X (outIdx j) : MvPolynomial (Fin n) ℝ).totalDegree ≤ 1 :=
        (MvPolynomial.totalDegree_X _).le
      have hh := hdeg p hp i j
      omega
    have himg_eq : p.1.image Φ_out =
        p.1.image (fun v i ↦ decide (0 < MvPolynomial.eval v (Q i))) := by
      refine Finset.image_congr fun v hv ↦ funext fun i ↦ ?_
      have hval : MvPolynomial.eval v (Q i) =
          eval ((flattenEquiv d L s).symm v) (x i) - y i := by
        rw [eval_def]
        dsimp only [Q]
        rw [map_sub, MvPolynomial.eval_C, map_sum]
        congr 1
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [map_mul, eval_X_outIdx, heval p hp v hv i j]
        have hlast : (⟨L, Nat.lt_succ_of_le le_rfl⟩ : Fin (L + 1)) = Fin.last L := Fin.ext rfl
        rw [hiddenState_cast_eq _ _ hlast j]
        rfl
      simp [Φ_out, hval]
    rw [himg_eq]
    have hwar := card_boolSignImage_le_warren (by omega : 1 ≤ L + 1) hn_pos hn_le_m Q hQ_deg p.1
    refine hwar.trans (pow_le_pow_left₀ (by positivity) ?_ n)
    have hLD : ((L + 1 : ℕ) : ℝ) ≤ (D : ℝ) := by exact_mod_cast (by omega : L + 1 ≤ D)
    have hD_pos : (0 : ℝ) ≤ (D : ℝ) := by positivity
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_pos
    calc Real.exp 1 * ((L + 1 : ℕ) : ℝ) ^ 2 * (m : ℝ) / (n : ℝ)
        ≤ Real.exp 1 * ((L + 1 : ℕ) : ℝ) ^ 2 * (m : ℝ) := div_le_self (by positivity) hn1
      _ ≤ Real.exp 1 * (D : ℝ) ^ 2 * (m : ℝ) := by gcongr
      _ ≤ Real.exp 1 * (D : ℝ) ^ 3 * (m : ℝ) := by
          have hD23 : (D : ℝ) ^ 2 ≤ (D : ℝ) ^ 3 := by
            have hD1 : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast (by omega : 1 ≤ D)
            nlinarith
          gcongr
  have hcov_out : ∀ γ ∈ S.image Φ_out, ∃ p ∈ parts, γ ∈ p.1.image Φ_out := fun γ hγ ↦ by
    rcases Finset.mem_image.mp hγ with ⟨v, hvS, rfl⟩
    obtain ⟨p, hp, hvp⟩ := hcov v hvS
    exact ⟨p, hp, Finset.mem_image_of_mem Φ_out hvp⟩
  have hS_bnd : ((S.image Φ_out).card : ℝ) ≤ (parts.length : ℝ) * B ^ n :=
    finset_card_le_list_mul parts (fun p ↦ p.1.image Φ_out) (S.image Φ_out) hcov_out hcell_bnd
  have huniv_sub : (Finset.univ : Finset (Fin m → Bool)) ⊆ S.image Φ_out := fun γ _ ↦ by
    refine Finset.mem_image.mpr ⟨flatten (θ γ),
      Finset.mem_image_of_mem _ (Finset.mem_univ γ), funext fun i ↦ ?_⟩
    dsimp only [Φ_out]
    rw [flattenEquiv_symm_apply, unflatten_flatten, Bool.eq_iff_iff, decide_eq_true_eq, sub_pos]
    exact hθ γ i
  have h2m_le : (2 : ℝ) ^ m ≤ ((S.image Φ_out).card : ℝ) := by
    have hcard : 2 ^ m ≤ (S.image Φ_out).card := by
      have h1 := Finset.card_le_card huniv_sub
      simpa [Fintype.card_pi, Fintype.card_bool] using h1
    exact_mod_cast hcard
  have hpow_le : (2 : ℝ) ^ m ≤ B ^ (2 * L * n) := by
    have hmul : (parts.length : ℝ) * B ^ n ≤ B ^ (L * n) * B ^ n :=
      mul_le_mul_of_nonneg_right hlen (by positivity)
    have hcomb : B ^ (L * n) * B ^ n = B ^ ((L + 1) * n) := by
      rw [← pow_add, Nat.succ_mul]
    have hexp_le : (L + 1) * n ≤ 2 * L * n := Nat.mul_le_mul_right n (by omega)
    exact h2m_le.trans (hS_bnd.trans (hmul.trans (hcomb ▸ pow_le_pow_right₀ hB_ge1 hexp_le)))
  have hm_le := log_bound_contradiction hL hn_pos hD_ge3 hm_pos hn_le_3D hL_lt hpow_le
  have hm_gt : 40 * (L : ℝ) * (n : ℝ) * Real.log (D : ℝ) < (m : ℝ) := by
    simp only [m, boundNat]
    push_cast
    exact Nat.lt_floor_add_one _
  linarith

/-- Pseudo-dimension upper bound `pseudoDim (hypothesisSpace d L s) ≤ ⌊40 * L * n_{L, s} *
log d_{L, s}⌋₊` for `1 ≤ d` and `1 ≤ L`. -/
theorem pseudoDim_hypothesisSpace_le {d L s : ℕ} (hd : 1 ≤ d) (hL : 1 ≤ L) :
    ProbabilityTheory.pseudoDim (hypothesisSpace d L s) ≤
      Nat.floor (40 * (L : ℝ) * (freeParamCount L s d : ℝ) *
        Real.log (neuronCount L s d : ℝ)) :=
  ProbabilityTheory.pseudoDim_le_iff_hasPseudoDimLe.mpr
    (hasPseudoDimLe_hypothesisSpace hd hL)

end

end PseudoDimensionBound

/-! ### 3. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

noncomputable section

/-- Non-vacuity upper-bound witness at `d = 2, L = 1, s = 2`: `pseudoDim (hypothesisSpace 2 1 2)`
is bounded above by `⌊440 * Real.log 7⌋₊` (and explicitly by `880`). -/
theorem witness_pseudoDim_upper_fin2 :
    ProbabilityTheory.HasPseudoDimLe (hypothesisSpace 2 1 2) (Nat.floor (440 * Real.log 7)) ∧
      ProbabilityTheory.pseudoDim (hypothesisSpace 2 1 2) ≤ 880 := by
  have hcounts := witness_counts_fin2
  have h1 := hasPseudoDimLe_hypothesisSpace (d := 2) (L := 1) (s := 2) (by omega) (by omega)
  have hnorm : 40 * ((1 : ℕ) : ℝ) * (freeParamCount 1 2 2 : ℝ) *
      Real.log (neuronCount 1 2 2 : ℝ) = 440 * Real.log 7 := by
    rw [hcounts.1, hcounts.2]
    norm_num
  rw [hnorm] at h1
  refine ⟨h1, ?_⟩
  have hlog7 : Real.log 7 ≤ 2 := by
    have h7_lt : (7 : ℝ) < Real.exp 2 := by
      have hgt : 2.7182818283 < Real.exp 1 := Real.exp_one_gt_d9
      have hexp2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
        rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
      rw [hexp2]
      nlinarith
    have hlog := Real.log_lt_log (by norm_num) h7_lt
    rw [Real.log_exp] at hlog
    exact hlog.le
  have hfl : Nat.floor (440 * Real.log 7) ≤ 880 :=
    Nat.floor_le_of_le (show 440 * Real.log 7 ≤ ((880 : ℕ) : ℝ) by norm_num; linarith)
  exact (ProbabilityTheory.pseudoDim_le_iff_hasPseudoDimLe.mpr h1).trans (Nat.cast_le.mpr hfl)

/-- Non-vacuity lower-bound witness at `d = 2, L = 1, s = 2`: `hypothesisSpace 2 1 2`
pseudo-shatters the 4 corners `{(0,0), (1,0), (0,1), (1,1)}` of the unit square in `ℝ²`,
giving `4 ≤ pseudoDim (hypothesisSpace 2 1 2)` and `¬ HasPseudoDimLe (hypothesisSpace 2 1 2) 3`. -/
theorem witness_pseudoShatters_fin2 :
    ProbabilityTheory.PseudoShatters (hypothesisSpace 2 1 2)
        ![WithLp.toLp 2 ![0, 0], WithLp.toLp 2 ![1, 0],
          WithLp.toLp 2 ![0, 1], WithLp.toLp 2 ![1, 1]]
        (![0, 0, 0, 0] : Fin 4 → ℝ) ∧
      (4 : ℕ∞) ≤ ProbabilityTheory.pseudoDim (hypothesisSpace 2 1 2) ∧
      ¬ ProbabilityTheory.HasPseudoDimLe (hypothesisSpace 2 1 2) 3 := by
  have hshat : ProbabilityTheory.PseudoShatters (hypothesisSpace 2 1 2)
      ![WithLp.toLp 2 ![0, 0], WithLp.toLp 2 ![1, 0],
        WithLp.toLp 2 ![0, 1], WithLp.toLp 2 ![1, 1]]
      (![0, 0, 0, 0] : Fin 4 → ℝ) := by
    intro γ
    let v : Fin 4 → ℝ := fun i ↦ if γ i then 1 else -1
    let θ : Params 2 1 2 :=
      { filters := fun _ ↦ ![1, 1, 0]
        biases := fun k j ↦ (![0, -1, 0, 1] : Fin 4 → ℝ) (j.cast (by have hk := k.isLt; omega))
        outWeights := ![v 1 - v 0, v 3 - v 1 - v 2 + v 0, v 2 - v 0, v 0] }
    refine ⟨eval θ, eval_mem_hypothesisSpace θ, fun i ↦ ?_⟩
    have h1 : (Fin.last 1 : Fin 2) = (0 : Fin 1).succ := rfl
    have hhs : ∀ z : EuclideanSpace ℝ (Fin 2),
        hiddenState θ z (Fin.last 1) =
          ![max 0 (z.ofLp 0), max 0 (z.ofLp 0 + z.ofLp 1 - 1), max 0 (z.ofLp 1), 1] := by
      intro z
      funext j
      rw [hiddenState_cast_eq θ z h1 j, hiddenState_succ]
      fin_cases j <;>
        simp [expansiveConv_apply, Fin.sum_univ_two, θ, ← sub_eq_add_neg]
    have hev : ∀ z : EuclideanSpace ℝ (Fin 2), eval θ z =
        (v 1 - v 0) * max 0 (z.ofLp 0) +
        (v 3 - v 1 - v 2 + v 0) * max 0 (z.ofLp 0 + z.ofLp 1 - 1) +
        (v 2 - v 0) * max 0 (z.ofLp 1) + v 0 := by
      intro z
      rw [eval_def, Fin.sum_univ_four, hhs]
      simp [θ]
    fin_cases i
    · change (0 : ℝ) < eval θ (WithLp.toLp 2 ![0, 0]) ↔ γ 0 = true
      rw [hev]; norm_num; dsimp only [v]; split_ifs with hγ <;> simp [hγ]
    · change (0 : ℝ) < eval θ (WithLp.toLp 2 ![1, 0]) ↔ γ 1 = true
      rw [hev]; norm_num; dsimp only [v]; split_ifs with hγ <;> simp [hγ]
    · change (0 : ℝ) < eval θ (WithLp.toLp 2 ![0, 1]) ↔ γ 2 = true
      rw [hev]; norm_num; dsimp only [v]; split_ifs with hγ <;> simp [hγ]
    · change (0 : ℝ) < eval θ (WithLp.toLp 2 ![1, 1]) ↔ γ 3 = true
      have hval : eval θ (WithLp.toLp 2 ![1, 1]) = v 3 := by
        rw [hev]; norm_num; ring
      rw [hval]; dsimp only [v]; split_ifs with hγ <;> simp [hγ]
  have hpdim : (4 : ℕ∞) ≤ ProbabilityTheory.pseudoDim (hypothesisSpace 2 1 2) :=
    ProbabilityTheory.le_pseudoDim_of_pseudoShatters hshat
  refine ⟨hshat, hpdim, fun hle ↦ ?_⟩
  have hle' := ProbabilityTheory.pseudoDim_le_iff_hasPseudoDimLe.mpr hle
  have h43 : (4 : ℕ∞) ≤ (3 : ℕ∞) := hpdim.trans hle'
  exact absurd h43 (by decide)

/-- Sharpness witness for `1 ≤ L`: at `L = 0, d = 2, s = 2`, the right-hand side
`⌊40 * 0 * freeParamCount 0 2 2 * Real.log (neuronCount 0 2 2)⌋₊` vanishes, yet
`hypothesisSpace 2 0 2` pseudo-shatters `![WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![0, 1]]`,
so `¬ HasPseudoDimLe (hypothesisSpace 2 0 2) 0`. -/
theorem witness_not_hasPseudoDimLe_depth_zero :
    Nat.floor (40 * ((0 : ℕ) : ℝ) * (freeParamCount 0 2 2 : ℝ) *
        Real.log (neuronCount 0 2 2 : ℝ)) = 0 ∧
      ProbabilityTheory.PseudoShatters (hypothesisSpace 2 0 2)
        ![WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![0, 1]] (![0, 0] : Fin 2 → ℝ) ∧
      ¬ ProbabilityTheory.HasPseudoDimLe (hypothesisSpace 2 0 2) 0 := by
  have hzero : Nat.floor (40 * ((0 : ℕ) : ℝ) * (freeParamCount 0 2 2 : ℝ) *
      Real.log (neuronCount 0 2 2 : ℝ)) = 0 := by
    simp
  have hshat : ProbabilityTheory.PseudoShatters (hypothesisSpace 2 0 2)
      ![WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![0, 1]] (![0, 0] : Fin 2 → ℝ) := by
    intro γ
    let θ : Params 2 0 2 :=
      { filters := Fin.elim0
        biases := fun k ↦ k.elim0
        outWeights := fun j ↦ if γ j then 1 else -1 }
    refine ⟨eval θ, eval_mem_hypothesisSpace θ, fun i ↦ ?_⟩
    have hev : ∀ z : EuclideanSpace ℝ (Fin 2), eval θ z =
        (if γ 0 then (1 : ℝ) else -1) * z.ofLp 0 +
        (if γ 1 then (1 : ℝ) else -1) * z.ofLp 1 := by
      intro z
      rw [eval_depth_zero, Fin.sum_univ_two]
      simp [θ]
    fin_cases i
    · change (0 : ℝ) < eval θ (WithLp.toLp 2 ![1, 0]) ↔ γ 0 = true
      rw [hev]; norm_num; cases γ 0 <;> norm_num
    · change (0 : ℝ) < eval θ (WithLp.toLp 2 ![0, 1]) ↔ γ 1 = true
      rw [hev]; norm_num; cases γ 1 <;> norm_num
  refine ⟨hzero, hshat, fun hle ↦ ?_⟩
  have hpdim := ProbabilityTheory.le_pseudoDim_of_pseudoShatters hshat
  have hle' := ProbabilityTheory.pseudoDim_le_iff_hasPseudoDimLe.mpr hle
  have h20 : (2 : ℕ∞) ≤ (0 : ℕ∞) := hpdim.trans hle'
  exact absurd h20 (by decide)

end

end Witnesses

end ConvolutionalNetwork.EDCNN
