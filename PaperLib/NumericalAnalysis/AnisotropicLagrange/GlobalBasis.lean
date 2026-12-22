module

public import PaperLib.NumericalAnalysis.AnisotropicLagrange.TensorMesh

/-!
# Global Nodal Basis $\theta_{i,j}^{s,t}$ and Global Lagrange Interpolant $v^I$

One-dimensional and two-dimensional global cardinal nodal basis functions on a regular
tensor-product mesh `T`, global Lagrange interpolation `v^I`, piecewise `\mathcal{Q}_k`
reproduction, expansion of functions in `V^N` in the interior basis, and nontriviality of `V^N`.

## Main declarations

* `FiniteElement.AnisotropicLagrange.nodeFinset`,
  `FiniteElement.AnisotropicLagrange.hat1D`,
  `FiniteElement.AnisotropicLagrange.TensorMesh.hatX`,
  `FiniteElement.AnisotropicLagrange.TensorMesh.hatY`,
  `FiniteElement.AnisotropicLagrange.TensorMesh.hat2D`,
  `FiniteElement.AnisotropicLagrange.TensorMesh.lagrangeInterp`,
  `FiniteElement.AnisotropicLagrange.TensorMesh.lagrangeInterp_eq_explicit_sums`,
  `FiniteElement.AnisotropicLagrange.TensorMesh.lagrangeInterp_eq_on_rect`,
  `FiniteElement.AnisotropicLagrange.TensorMesh.lagrangeInterp_eq_self_of_isPiecewiseQk`,
  `FiniteElement.AnisotropicLagrange.TensorMesh.eq_sum_interior_hat2D_of_memFiniteElementSpace`,
  `FiniteElement.AnisotropicLagrange.TensorMesh.exists_memFiniteElementSpace_nonzero`.

## References

* Jin Zhang, Yanhui Lv, *Finite element method for singularly perturbed problems with two
  parameters on a Bakhvalov-type mesh in 2D*, arXiv:2011.12718 (2020) (source licensed under CC
  BY 4.0).
-/

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace FiniteElement.AnisotropicLagrange

/-! ### 1. Global 1D Nodal Basis `hat1D` -/

/-- Global 1D nodal index set `{ (i, s) | (i < N ∧ s < k) ∨ (i = N ∧ s = 0) }`. -/
def nodeFinset (N k : ℕ) : Finset (ℕ × ℕ) :=
  insert (N, 0) (Finset.range N ×ˢ Finset.range k)

theorem nodeFinset_def (N k : ℕ) :
    nodeFinset N k = insert (N, 0) (Finset.range N ×ˢ Finset.range k) := rfl

@[simp, grind =] theorem mem_nodeFinset_iff {N k i s : ℕ} :
    (i, s) ∈ nodeFinset N k ↔ (i < N ∧ s < k) ∨ (i = N ∧ s = 0) := by
  simp only [nodeFinset_def, Finset.mem_insert, Prod.mk.injEq, Finset.mem_product,
    Finset.mem_range]
  tauto

/-- Core global 1D degree-`k` nodal basis function for `(i, s) ∈ nodeFinset N k`. -/
def hat1DCore (N k : ℕ) (xs : ℕ → ℝ) (i s : ℕ) (x : ℝ) : ℝ :=
  if _hk : 1 ≤ k then
    if _hs0 : s = 0 then
      if _hi0 : i = 0 then
        if x ≤ xs 1 then scaledBasis k (xs 0) (xs 1) 0 x else 0
      else if _hiN : i < N then
        if x < xs i then
          if xs (i - 1) ≤ x then scaledBasis k (xs (i - 1)) (xs i) (Fin.last k) x else 0
        else if x ≤ xs (i + 1) then scaledBasis k (xs i) (xs (i + 1)) 0 x
        else 0
      else if _hiEq : i = N then
        if xs (N - 1) ≤ x then scaledBasis k (xs (N - 1)) (xs N) (Fin.last k) x else 0
      else 0
    else if hsk : s < k then
      if _hiN : i < N then
        if _hx : xs i ≤ x ∧ x ≤ xs (i + 1) then
          scaledBasis k (xs i) (xs (i + 1)) ⟨s, Nat.lt_succ_of_lt hsk⟩ x
        else 0
      else 0
    else 0
  else 0

/-- Global 1D degree-`k` cardinal nodal basis function associated with subnode `(i, s)`, forwarding
right-endpoint local index `(i, k)` (`i < N`) to `(i + 1, 0)`. -/
def hat1D (N k : ℕ) (xs : ℕ → ℝ) (i s : ℕ) (x : ℝ) : ℝ :=
  if _hs : s = k ∧ i < N then hat1DCore N k xs (i + 1) 0 x else hat1DCore N k xs i s x

@[simp, grind =] theorem hat1D_last_eq_succ_zero {N k i : ℕ} (hk : 1 ≤ k) (hi : i < N)
    (xs : ℕ → ℝ) (x : ℝ) :
    hat1D N k xs i k x = hat1D N k xs (i + 1) 0 x := by
  have hne : (0 : ℕ) ≠ k := by omega
  unfold hat1D
  rw [dite_eq_left ⟨rfl, hi⟩, dite_eq_right (fun h ↦ hne h.1)]

private lemma scaledBasis_zero_left {k : ℕ} {a b : ℝ} (hab : a ≠ b) :
    scaledBasis k a b 0 a = 1 := by
  simpa [localNode_zero] using scaledBasis_eval_localNode k hab 0 0

private lemma scaledBasis_last_left {k : ℕ} (hk : 1 ≤ k) {a b : ℝ} (hab : a ≠ b) :
    scaledBasis k a b (Fin.last k) a = 0 := by
  have hne : (Fin.last k : Fin (k + 1)) ≠ 0 := by
    intro h; have := congrArg Fin.val h; simp at this; omega
  simpa [localNode_zero, hne] using scaledBasis_eval_localNode k hab (Fin.last k) 0

private lemma scaledBasis_last_right {k : ℕ} (hk : 1 ≤ k) {a b : ℝ} (hab : a ≠ b) :
    scaledBasis k a b (Fin.last k) b = 1 := by
  simpa [localNode_last hk] using scaledBasis_eval_localNode k hab (Fin.last k) (Fin.last k)

private lemma scaledBasis_zero_right {k : ℕ} (hk : 1 ≤ k) {a b : ℝ} (hab : a ≠ b) :
    scaledBasis k a b 0 b = 0 := by
  have hne : (0 : Fin (k + 1)) ≠ Fin.last k := by
    intro h; have := congrArg Fin.val h; simp at this; omega
  simpa [localNode_last hk, hne] using scaledBasis_eval_localNode k hab 0 (Fin.last k)

private lemma scaledBasis_inner_endpoints {k : ℕ} {a b : ℝ} (hab : a ≠ b)
    {s : Fin (k + 1)} (hs0 : 0 < (s : ℕ)) (hsk : (s : ℕ) < k) :
    scaledBasis k a b s a = 0 ∧ scaledBasis k a b s b = 0 := by
  have hk1 : 1 ≤ k := by omega
  have hne0 : s ≠ 0 := fun h ↦ by simp [h] at hs0
  have hnek : s ≠ Fin.last k := fun h ↦ by simp [h] at hsk
  exact ⟨by simpa [localNode_zero, hne0] using scaledBasis_eval_localNode k hab s 0,
    by simpa [localNode_last hk1, hnek] using scaledBasis_eval_localNode k hab s (Fin.last k)⟩

private lemma hat1DCore_eq_on_Icc {N k i s : ℕ} (hk : 1 ≤ k)
    {xs : ℕ → ℝ} (hxs : StrictMonoOn xs (Set.Iic N)) {m : ℕ} (hm : m < N)
    {x : ℝ} (hx : x ∈ Set.Icc (xs m) (xs (m + 1))) :
    hat1DCore N k xs i s x =
      if i = m ∧ s = 0 then scaledBasis k (xs m) (xs (m + 1)) 0 x
      else if i = m + 1 ∧ s = 0 then scaledBasis k (xs m) (xs (m + 1)) (Fin.last k) x
      else if hmem : i = m ∧ 0 < s ∧ s < k then
        scaledBasis k (xs m) (xs (m + 1)) ⟨s, Nat.lt_succ_of_lt hmem.2.2⟩ x
      else 0 := by
  have hlt : ∀ u v, u < v → v ≤ N → xs u < xs v :=
    fun u v huv hv ↦ hxs (huv.le.trans hv) hv huv
  have hle : ∀ u v, u ≤ v → v ≤ N → xs u ≤ xs v :=
    fun u v huv hv ↦ hxs.monotoneOn (huv.trans hv) hv huv
  unfold hat1DCore
  rw [dite_eq_left hk]
  by_cases hs0 : s = 0
  · subst hs0
    simp only [↓reduceDIte, and_true, Nat.not_lt_zero, and_false, false_and]
    by_cases hi0 : i = 0
    · subst hi0
      simp only [↓reduceDIte]
      by_cases hm0 : m = 0
      · subst hm0; simp [hx.2]
      · have h1m : 1 ≤ m := Nat.pos_of_ne_zero hm0
        rcases eq_or_lt_of_le h1m with rfl | hlt1
        · rcases eq_or_lt_of_le hx.1 with hx1 | hxgt
          · rw [← hx1]
            simp only [le_refl, ↓reduceIte, Nat.reduceEqDiff]
            exact scaledBasis_zero_right hk (hlt 0 1 zero_lt_one hm.le).ne
          · simp [not_le.mpr hxgt]
        · have hgt : xs 1 < x := (hlt 1 m hlt1 hm.le).trans_le hx.1
          have hm0' : (0 : ℕ) ≠ m := fun h ↦ hm0 h.symm
          simp [not_le.mpr hgt, hm0']
    · by_cases hiN : i < N
      · simp only [hi0, ↓reduceDIte, hiN]
        by_cases heqm : i = m
        · subst heqm
          have hnot : ¬ (x < xs i) := not_lt.mpr hx.1
          simp [hnot, hx.2]
        · by_cases heqm1 : i = m + 1
          · subst heqm1
            have hm1 : m + 1 ≠ m := by omega
            simp only [hm1, ↓reduceIte]
            rcases lt_or_eq_of_le hx.2 with hlt_x | heq_x
            · simp [hlt_x, hx.1]
            · rw [heq_x]
              have hle2 : xs (m + 1) ≤ xs (m + 1 + 1) :=
                hle (m + 1) (m + 1 + 1) (Nat.le_succ _) hiN
              simp [hle2,
                scaledBasis_zero_left (hlt (m + 1) (m + 1 + 1) (Nat.lt_succ_self _) hiN).ne,
                scaledBasis_last_right hk (hlt m (m + 1) (Nat.lt_succ_self m) hm).ne]
          · simp only [heqm, heqm1, ↓reduceIte]
            rcases lt_or_gt_of_ne heqm with him | hmi
            · have him1 : i + 1 ≤ m := by omega
              have hnotlt : ¬ (x < xs i) := not_lt.mpr ((hle i m him.le hm.le).trans hx.1)
              simp only [hnotlt, ↓reduceIte]
              rcases eq_or_lt_of_le him1 with hEq | hlt'
              · rcases eq_or_lt_of_le hx.1 with hxEq | hxlt
                · have hxEq' : x = xs (i + 1) := by rw [← hxEq, hEq]
                  simp [hxEq', scaledBasis_zero_right hk
                    (hlt i (i + 1) (Nat.lt_succ_self i) (by omega)).ne]
                · have hxgt : xs (i + 1) < x := by rw [hEq]; exact hxlt
                  simp [not_le.mpr hxgt]
              · have hgt : xs (i + 1) < x := (hlt (i + 1) m hlt' hm.le).trans_le hx.1
                simp [not_le.mpr hgt]
            · have hmi1 : m + 1 < i := by omega
              have hlt1 : x < xs i := hx.2.trans_lt (hlt (m + 1) i hmi1 hiN.le)
              simp only [hlt1, ↓reduceIte]
              rcases eq_or_lt_of_le (by omega : m + 1 ≤ i - 1) with hEq | hlt'
              · rcases eq_or_lt_of_le hx.2 with hxEq | hxlt
                · have hxEq' : x = xs (i - 1) := by rw [hxEq, hEq]
                  simp [hxEq', scaledBasis_last_left hk
                    (hlt (i - 1) i (by omega) hiN.le).ne]
                · have hxlt' : x < xs (i - 1) := by rw [← hEq]; exact hxlt
                  simp [not_le.mpr hxlt']
              · have hlt2 : x < xs (i - 1) := hx.2.trans_lt (hlt (m + 1) (i - 1) hlt' (by omega))
                simp [not_le.mpr hlt2]
      · by_cases hiEq : i = N
        · subst hiEq
          simp only [hi0, ↓reduceDIte, hiN]
          have hm1 : i ≠ m := by omega
          simp only [hm1, ↓reduceIte]
          by_cases hmN : i = m + 1
          · rw [hmN]; simp [hx.1]
          · simp only [hmN, ↓reduceIte]
            rcases eq_or_lt_of_le (by omega : m + 1 ≤ i - 1) with hEq | hlt'
            · rcases eq_or_lt_of_le hx.2 with hxEq | hxlt
              · have hxEq' : x = xs (i - 1) := by rw [hxEq, hEq]
                simp [hxEq', scaledBasis_last_left hk (hlt (i - 1) i (by omega) le_rfl).ne]
              · have hxlt' : x < xs (i - 1) := by rw [← hEq]; exact hxlt
                simp [not_le.mpr hxlt']
            · have hlt2 : x < xs (i - 1) := hx.2.trans_lt (hlt (m + 1) (i - 1) hlt' (by omega))
              simp [not_le.mpr hlt2]
        · have hm1 : i ≠ m := fun h ↦ by omega
          have hm2 : i ≠ m + 1 := fun h ↦ by omega
          simp [hi0, hiN, hiEq, hm1, hm2]
  · simp only [hs0, ↓reduceDIte, and_false]
    by_cases hsk : s < k
    · have hspos : 0 < s := Nat.pos_of_ne_zero hs0
      simp only [hsk, ↓reduceDIte, hspos, and_true]
      by_cases hiN : i < N
      · simp only [hiN, ↓reduceDIte]
        by_cases heqm : i = m
        · subst heqm
          rw [dite_eq_left (⟨hx.1, hx.2⟩ : xs i ≤ x ∧ x ≤ xs (i + 1)), dite_eq_left rfl]
          simp
        · simp only [heqm, ↓reduceDIte]
          by_cases hle' : xs i ≤ x ∧ x ≤ xs (i + 1)
          · rw [dite_eq_left hle']
            rcases lt_or_gt_of_ne heqm with him | hmi
            · have him1 : i + 1 ≤ m := by omega
              have hle_im : xs (i + 1) ≤ xs m := hle (i + 1) m him1 hm.le
              have hx_eq : x = xs (i + 1) := by linarith [hle'.2, hx.1, hle_im]
              rw [hx_eq]
              exact (scaledBasis_inner_endpoints
                (hlt i (i + 1) (Nat.lt_succ_self i) hiN).ne hspos hsk).2
            · have hm1i : m + 1 ≤ i := by omega
              have hle_mi : xs (m + 1) ≤ xs i := hle (m + 1) i hm1i hiN.le
              have hx_eq : x = xs i := by linarith [hx.2, hle'.1, hle_mi]
              rw [hx_eq]
              exact (scaledBasis_inner_endpoints
                (hlt i (i + 1) (Nat.lt_succ_self i) hiN).ne hspos hsk).1
          · simp [hle']
      · simp [hiN, (show i ≠ m from fun h ↦ by omega)]
    · simp [hsk]

private lemma hat1DCore_eq_zero_of_not_mem_nodeFinset {N k i s : ℕ} (xs : ℕ → ℝ)
    (hnot : (i, s) ∉ nodeFinset N k) (x : ℝ) : hat1DCore N k xs i s x = 0 := by
  rw [mem_nodeFinset_iff] at hnot
  unfold hat1DCore
  by_cases hk : 1 ≤ k
  · rw [dite_eq_left hk]
    by_cases hs0 : s = 0
    · subst hs0
      rw [dite_eq_left rfl]
      by_cases hi0 : i = 0
      · subst hi0
        exfalso; apply hnot
        rcases Nat.eq_zero_or_pos N with rfl | hN
        · exact Or.inr ⟨rfl, rfl⟩
        · exact Or.inl ⟨hN, hk⟩
      · rw [dite_eq_right hi0]
        by_cases hiN : i < N
        · exact absurd (Or.inl ⟨hiN, hk⟩) hnot
        · rw [dite_eq_right hiN]
          by_cases hiEq : i = N
          · exact absurd (Or.inr ⟨hiEq, rfl⟩) hnot
          · exact dite_eq_right hiEq
    · rw [dite_eq_right hs0]
      by_cases hsk : s < k
      · rw [dite_eq_left hsk]
        by_cases hiN : i < N
        · exact absurd (Or.inl ⟨hiN, hsk⟩) hnot
        · exact dite_eq_right hiN
      · exact dite_eq_right hsk
  · exact dite_eq_right hk

private lemma hat1DCore_eval_subnode {N k i₁ s₁ i₂ s₂ : ℕ} (hN : 0 < N) (hk : 1 ≤ k)
    {xs : ℕ → ℝ} (hxs : StrictMonoOn xs (Set.Iic N))
    (h1 : (i₁, s₁) ∈ nodeFinset N k) (h2 : (i₂, s₂) ∈ nodeFinset N k) :
    hat1DCore N k xs i₁ s₁ (xs i₂ + ((s₂ : ℝ) / (k : ℝ)) * (xs (i₂ + 1) - xs i₂)) =
      if i₁ = i₂ ∧ s₁ = s₂ then 1 else 0 := by
  have hlt : ∀ u v, u < v → v ≤ N → xs u < xs v :=
    fun u v huv hv ↦ hxs (huv.le.trans hv) hv huv
  rcases mem_nodeFinset_iff.mp h2 with ⟨hi₂, hs₂⟩ | ⟨hi₂N, hs₂z⟩
  · have hxmem : xs i₂ + ((s₂ : ℝ) / (k : ℝ)) * (xs (i₂ + 1) - xs i₂) ∈
        Set.Icc (xs i₂) (xs (i₂ + 1)) := by
      simpa [localNode_def, refNode_def] using
        localNode_mem_Icc k (hlt i₂ (i₂ + 1) (Nat.lt_succ_self i₂) hi₂).le
          ⟨s₂, Nat.lt_succ_of_lt hs₂⟩
    have hne : xs i₂ ≠ xs (i₂ + 1) := (hlt i₂ (i₂ + 1) (Nat.lt_succ_self i₂) hi₂).ne
    have hval := hat1DCore_eq_on_Icc hk hxs hi₂ hxmem (i := i₁) (s := s₁)
    rw [hval]
    rcases mem_nodeFinset_iff.mp h1 with ⟨hi₁, hs₁⟩ | ⟨hi₁N, hs₁z⟩
    · by_cases hs2z : s₂ = 0
      · subst hs2z
        simp only [Nat.cast_zero, zero_div, zero_mul, add_zero]
        by_cases h11 : i₁ = i₂ ∧ s₁ = 0
        · rcases h11 with ⟨rfl, rfl⟩
          simp [scaledBasis_zero_left hne]
        · rw [ite_eq_right h11]
          by_cases h12 : i₁ = i₂ + 1 ∧ s₁ = 0
          · rcases h12 with ⟨rfl, rfl⟩
            rw [ite_eq_left ⟨rfl, rfl⟩, ite_eq_right (by omega : ¬ (i₂ + 1 = i₂ ∧ (0 : ℕ) = 0))]
            exact scaledBasis_last_left hk hne
          · rw [ite_eq_right h12]
            by_cases h13 : i₁ = i₂ ∧ 0 < s₁ ∧ s₁ < k
            · rw [dite_eq_left h13, ite_eq_right h11]
              exact (scaledBasis_inner_endpoints hne h13.2.1 h13.2.2).1
            · rw [dite_eq_right h13, ite_eq_right h11]
      · have hs2pos : 0 < s₂ := Nat.pos_of_ne_zero hs2z
        let r : Fin (k + 1) := ⟨s₂, Nat.lt_succ_of_lt hs₂⟩
        have hnode : xs i₂ + ((s₂ : ℝ) / (k : ℝ)) * (xs (i₂ + 1) - xs i₂) =
            localNode k (xs i₂) (xs (i₂ + 1)) r := by
          simp [localNode_def, refNode_def, r]
        rw [hnode]
        by_cases hc1 : i₁ = i₂ ∧ s₁ = 0
        · rcases hc1 with ⟨rfl, rfl⟩
          have hne0 : (0 : Fin (k + 1)) ≠ r := by
            intro h
            have hv : (0 : ℕ) = s₂ := by simpa [r] using congrArg Fin.val h
            exact hs2z hv.symm
          have hfalse' : ¬ (i₁ = i₁ ∧ (0 : ℕ) = s₂) := fun h ↦ hs2z h.2.symm
          rw [ite_eq_left ⟨rfl, rfl⟩, scaledBasis_eval_localNode k hne 0 r,
            ite_eq_right hne0, ite_eq_right hfalse']
        · rw [ite_eq_right hc1]
          by_cases hc2 : i₁ = i₂ + 1 ∧ s₁ = 0
          · rcases hc2 with ⟨rfl, rfl⟩
            have hnek : Fin.last k ≠ r := fun h ↦ by
              have hval := congrArg Fin.val h; simp [r] at hval; omega
            have hfalse' : ¬ (i₂ + 1 = i₂ ∧ (0 : ℕ) = s₂) := by omega
            rw [ite_eq_left ⟨rfl, rfl⟩, scaledBasis_eval_localNode k hne (Fin.last k) r,
              ite_eq_right hnek, ite_eq_right hfalse']
          · rw [ite_eq_right hc2]
            by_cases hc3 : i₁ = i₂ ∧ 0 < s₁ ∧ s₁ < k
            · let r₁ : Fin (k + 1) := ⟨s₁, Nat.lt_succ_of_lt hc3.2.2⟩
              rw [dite_eq_left hc3, scaledBasis_eval_localNode k hne r₁ r]
              have hiff : r₁ = r ↔ i₁ = i₂ ∧ s₁ = s₂ := by
                simp [r₁, r, Fin.ext_iff, hc3.1]
              simp [hiff]
            · have hfalse' : ¬ (i₁ = i₂ ∧ s₁ = s₂) := by
                rintro ⟨rfl, rfl⟩; exact hc3 ⟨rfl, hs2pos, hs₂⟩
              rw [dite_eq_right hc3, ite_eq_right hfalse']
    · rcases hi₁N, hs₁z with ⟨rfl, rfl⟩
      have hfalse1 : ¬ (i₁ = i₂ ∧ (0 : ℕ) = 0) := fun h ↦ by omega
      have hfalse : ¬ (i₁ = i₂ ∧ (0 : ℕ) = s₂) := fun h ↦ by omega
      rw [ite_eq_right hfalse1]
      by_cases h12 : i₁ = i₂ + 1
      · rw [ite_eq_left ⟨h12, rfl⟩]
        by_cases hs2z : s₂ = 0
        · subst hs2z
          rw [Nat.cast_zero, zero_div, zero_mul, add_zero, scaledBasis_last_left hk hne,
            ite_eq_right hfalse]
        · let r : Fin (k + 1) := ⟨s₂, Nat.lt_succ_of_lt hs₂⟩
          have hnode : xs i₂ + ((s₂ : ℝ) / (k : ℝ)) * (xs (i₂ + 1) - xs i₂) =
              localNode k (xs i₂) (xs (i₂ + 1)) r := by
            simp [localNode_def, refNode_def, r]
          have hnek : Fin.last k ≠ r := fun h ↦ by
            have := congrArg Fin.val h; simp [r] at this; omega
          rw [hnode, scaledBasis_eval_localNode k hne (Fin.last k) r, ite_eq_right hnek,
            ite_eq_right hfalse]
      · rw [ite_eq_right (fun h ↦ h12 h.1), dite_eq_right (fun h ↦ by omega), ite_eq_right hfalse]
  · rcases hi₂N, hs₂z with ⟨rfl, rfl⟩
    have hm : i₂ - 1 < i₂ := Nat.pred_lt hN.ne'
    have hsucc : i₂ - 1 + 1 = i₂ := Nat.sub_add_cancel hN
    have hne : xs (i₂ - 1) ≠ xs (i₂ - 1 + 1) :=
      (hlt (i₂ - 1) (i₂ - 1 + 1) (by omega) hsucc.le).ne
    have hxmem : xs i₂ + ((0 : ℕ) : ℝ) / (k : ℝ) * (xs (i₂ + 1) - xs i₂) ∈
        Set.Icc (xs (i₂ - 1)) (xs (i₂ - 1 + 1)) := by
      simp only [Nat.cast_zero, zero_div, zero_mul, add_zero, hsucc]
      exact ⟨(hlt (i₂ - 1) i₂ hm le_rfl).le, le_rfl⟩
    rw [hat1DCore_eq_on_Icc hk hxs hm hxmem]
    simp only [Nat.cast_zero, zero_div, zero_mul, add_zero]
    rcases mem_nodeFinset_iff.mp h1 with ⟨hi₁, hs₁⟩ | ⟨hi₁N, hs₁z⟩
    · have hfalse : ¬ (i₁ = i₂ ∧ s₁ = 0) := fun h ↦ by omega
      rw [ite_eq_right hfalse]
      by_cases hc1 : i₁ = i₂ - 1 ∧ s₁ = 0
      · rcases hc1 with ⟨rfl, rfl⟩
        rw [ite_eq_left ⟨rfl, rfl⟩, ← hsucc]
        exact scaledBasis_zero_right hk hne
      · rw [ite_eq_right hc1]
        have hc2 : ¬ (i₁ = i₂ - 1 + 1 ∧ s₁ = 0) := fun h ↦ by omega
        rw [ite_eq_right hc2]
        by_cases hc3 : i₁ = i₂ - 1 ∧ 0 < s₁ ∧ s₁ < k
        · rw [dite_eq_left hc3]
          simpa [hsucc] using (scaledBasis_inner_endpoints hne hc3.2.1 hc3.2.2).2
        · rw [dite_eq_right hc3]
    · rcases hi₁N, hs₁z with ⟨rfl, rfl⟩
      have hfalse1 : ¬ (i₁ = i₁ - 1 ∧ (0 : ℕ) = 0) := fun h ↦ by omega
      rw [ite_eq_right hfalse1, ite_eq_left ⟨hsucc.symm, rfl⟩, ite_eq_left ⟨rfl, rfl⟩]
      simpa [hsucc] using scaledBasis_last_right hk hne

private lemma continuous_hat1DCore {N k i s : ℕ} (hN : 0 < N) (hk : 1 ≤ k)
    {xs : ℕ → ℝ} (hxs : StrictMonoOn xs (Set.Iic N)) : Continuous (hat1DCore N k xs i s) := by
  have hlt : ∀ u v, u < v → v ≤ N → xs u < xs v :=
    fun u v huv hv ↦ hxs (huv.le.trans hv) hv huv
  by_cases hmem : (i, s) ∈ nodeFinset N k
  · rcases mem_nodeFinset_iff.mp hmem with ⟨hi, hs⟩ | ⟨hiN, hs0⟩
    · by_cases hs0 : s = 0
      · subst hs0
        by_cases hi0 : i = 0
        · subst hi0
          have hfn : hat1DCore N k xs 0 0 =
              fun x ↦ if x ≤ xs 1 then scaledBasis k (xs 0) (xs 1) 0 x else 0 := by
            ext x; unfold hat1DCore; simp [hk]
          rw [hfn]
          refine continuous_if ?_
            (contDiff_scaledBasis (n := 0) k (xs 0) (xs 1) 0).continuous.continuousOn
            continuousOn_const
          intro x hx
          have hfr : x = xs 1 := by simpa using frontier_Iic_subset (xs 1) hx
          subst hfr
          exact scaledBasis_zero_right hk (hlt 0 1 zero_lt_one hN).ne
        · have hfn : hat1DCore N k xs i 0 =
              fun x ↦ if x ≤ xs i then
                if xs (i - 1) ≤ x then scaledBasis k (xs (i - 1)) (xs i) (Fin.last k) x else 0
              else if x ≤ xs (i + 1) then scaledBasis k (xs i) (xs (i + 1)) 0 x else 0 := by
            ext x
            unfold hat1DCore
            rw [dite_eq_left hk, dite_eq_left rfl, dite_eq_right hi0, dite_eq_left hi]
            rcases lt_trichotomy x (xs i) with hlt' | rfl | hgt'
            · simp [hlt', hlt'.le]
            · have hle_prev : xs (i - 1) ≤ xs i := (hlt (i - 1) i (by omega) hi.le).le
              have hle_next : xs i ≤ xs (i + 1) := (hlt i (i + 1) (Nat.lt_succ_self i) hi).le
              simp [hle_prev, hle_next,
                scaledBasis_last_right hk (hlt (i - 1) i (by omega) hi.le).ne,
                scaledBasis_zero_left (hlt i (i + 1) (Nat.lt_succ_self i) hi).ne]
            · simp [not_lt.mpr hgt'.le, not_le.mpr hgt']
          rw [hfn]
          refine continuous_if ?_ ?_ ?_
          · intro x hx
            have hx_eq : x = xs i := by simpa using frontier_Iic_subset (xs i) hx
            subst hx_eq
            have hle_prev : xs (i - 1) ≤ xs i := (hlt (i - 1) i (by omega) hi.le).le
            have hle_next : xs i ≤ xs (i + 1) := (hlt i (i + 1) (Nat.lt_succ_self i) hi).le
            simp [hle_prev, hle_next,
              scaledBasis_last_right hk (hlt (i - 1) i (by omega) hi.le).ne,
              scaledBasis_zero_left (hlt i (i + 1) (Nat.lt_succ_self i) hi).ne]
          · refine Continuous.continuousOn ?_
            refine continuous_if ?_
              (contDiff_scaledBasis (n := 0) k (xs (i - 1)) (xs i)
                (Fin.last k)).continuous.continuousOn
              continuousOn_const
            intro x hx
            have hx_eq : x = xs (i - 1) := by simpa using frontier_Ici_subset (xs (i - 1)) hx
            subst hx_eq
            exact scaledBasis_last_left hk (hlt (i - 1) i (by omega) hi.le).ne
          · refine Continuous.continuousOn ?_
            refine continuous_if ?_
              (contDiff_scaledBasis (n := 0) k (xs i) (xs (i + 1)) 0).continuous.continuousOn
              continuousOn_const
            intro x hx
            have hx_eq : x = xs (i + 1) := by simpa using frontier_Iic_subset (xs (i + 1)) hx
            subst hx_eq
            exact scaledBasis_zero_right hk (hlt i (i + 1) (Nat.lt_succ_self i) hi).ne
      · have hspos : 0 < s := Nat.pos_of_ne_zero hs0
        have hfn : hat1DCore N k xs i s =
            fun x ↦ if xs i ≤ x ∧ x ≤ xs (i + 1) then
              scaledBasis k (xs i) (xs (i + 1)) ⟨s, Nat.lt_succ_of_lt hs⟩ x else 0 := by
          ext x; unfold hat1DCore; simp [hk, hs0, hs, hi]
        rw [hfn]
        refine continuous_if ?_
          (contDiff_scaledBasis (n := 0) k (xs i) (xs (i + 1))
            ⟨s, Nat.lt_succ_of_lt hs⟩).continuous.continuousOn
          continuousOn_const
        intro x hx
        have hxfr : x ∈ frontier (Set.Icc (xs i) (xs (i + 1))) := by simpa [Set.Icc] using hx
        have hlt_step := hlt i (i + 1) (Nat.lt_succ_self i) hi
        rw [frontier_Icc hlt_step.le] at hxfr
        rcases hxfr with rfl | rfl
        · exact (scaledBasis_inner_endpoints hlt_step.ne hspos hs).1
        · exact (scaledBasis_inner_endpoints hlt_step.ne hspos hs).2
    · rcases hiN, hs0 with ⟨rfl, rfl⟩
      have hfn : hat1DCore i k xs i 0 = fun x ↦
          if xs (i - 1) ≤ x then scaledBasis k (xs (i - 1)) (xs i) (Fin.last k) x else 0 := by
        ext x; unfold hat1DCore; simp [hk, hN.ne']
      rw [hfn]
      refine continuous_if ?_
        (contDiff_scaledBasis (n := 0) k (xs (i - 1)) (xs i)
          (Fin.last k)).continuous.continuousOn
        continuousOn_const
      intro x hx
      have hx_eq : x = xs (i - 1) := by simpa using frontier_Ici_subset (xs (i - 1)) hx
      subst hx_eq
      exact scaledBasis_last_left hk (hlt (i - 1) i (Nat.pred_lt hN.ne') le_rfl).ne
  · rw [show hat1DCore N k xs i s = 0 from funext (hat1DCore_eq_zero_of_not_mem_nodeFinset xs hmem)]
    exact continuous_zero

namespace TensorMesh

/-! ### 2. Tensor-Product Nodal Basis $\theta_{i,j}^{s,t}$ and Global Interpolant $v^I$ -/

/-- Global 1D horizontal nodal basis function `\theta_{i,s}^x` on `T`. -/
def hatX (T : TensorMesh) (k i s : ℕ) (x : ℝ) : ℝ := hat1D T.N k T.x i s x

theorem hatX_def (T : TensorMesh) (k i s : ℕ) (x : ℝ) :
    T.hatX k i s x = hat1D T.N k T.x i s x := rfl

/-- Global 1D vertical nodal basis function `\theta_{j,t}^y` on `T`. -/
def hatY (T : TensorMesh) (k j t : ℕ) (y : ℝ) : ℝ := hat1D T.N k T.y j t y

theorem hatY_def (T : TensorMesh) (k j t : ℕ) (y : ℝ) :
    T.hatY k j t y = hat1D T.N k T.y j t y := rfl

/-- Global 2D tensor-product nodal basis function `\theta_{i,j}^{s,t}(x, y) = \theta_{i,s}^x(x)
\theta_{j,t}^y(y)` on `T`. -/
def hat2D (T : TensorMesh) (k i s j t : ℕ) (p : ℝ × ℝ) : ℝ :=
  T.hatX k i s p.1 * T.hatY k j t p.2

theorem hat2D_def (T : TensorMesh) (k i s j t : ℕ) (p : ℝ × ℝ) :
    T.hat2D k i s j t p = T.hatX k i s p.1 * T.hatY k j t p.2 := rfl

private lemma hat1D_eq_core_of_mem_nodeFinset {N k i s : ℕ}
    (hmem : (i, s) ∈ nodeFinset N k) (xs : ℕ → ℝ) (x : ℝ) :
    hat1D N k xs i s x = hat1DCore N k xs i s x := by
  have hnot : ¬ (s = k ∧ i < N) := by
    rcases mem_nodeFinset_iff.mp hmem with ⟨_, hs⟩ | ⟨hiN, _⟩
    · exact fun h ↦ hs.ne h.1
    · exact fun h ↦ absurd h.2 (by rw [hiN]; exact Nat.lt_irrefl N)
  unfold hat1D
  exact dite_eq_right hnot

theorem continuous_hat1D {N k i s : ℕ} (hN : 0 < N) (hk : 1 ≤ k)
    {xs : ℕ → ℝ} (hxs : StrictMonoOn xs (Set.Iic N)) : Continuous (hat1D N k xs i s) := by
  by_cases hlast : s = k ∧ i < N
  · have hfn : hat1D N k xs i s = hat1DCore N k xs (i + 1) 0 := by
      ext x; unfold hat1D; exact dite_eq_left hlast
    rw [hfn]; exact continuous_hat1DCore hN hk hxs
  · have hfn : hat1D N k xs i s = hat1DCore N k xs i s := by
      ext x; unfold hat1D; exact dite_eq_right hlast
    rw [hfn]; exact continuous_hat1DCore hN hk hxs

theorem IsRegular.hatX_continuous {T : TensorMesh} (hT : T.IsRegular) {k : ℕ} (hk : 1 ≤ k)
    (i s : ℕ) : Continuous (T.hatX k i s) := continuous_hat1D hT.pos hk hT.2.1

theorem IsRegular.hatY_continuous {T : TensorMesh} (hT : T.IsRegular) {k : ℕ} (hk : 1 ≤ k)
    (j t : ℕ) : Continuous (T.hatY k j t) := continuous_hat1D hT.pos hk hT.2.2.1

theorem IsRegular.hat2D_continuous {T : TensorMesh} (hT : T.IsRegular) {k : ℕ} (hk : 1 ≤ k)
    (i s j t : ℕ) : Continuous (T.hat2D k i s j t) :=
  ((hT.hatX_continuous hk i s).comp continuous_fst).mul
    ((hT.hatY_continuous hk j t).comp continuous_snd)

private lemma scaledBasis_mem_polyQkOn_of_hat1D {k : ℕ} {xs : ℕ → ℝ} {ys : ℕ → ℝ}
    {m n : ℕ} (r₁ r₂ : Fin (k + 1)) (s : Set (ℝ × ℝ)) :
    MemPolyQkOn k s (fun p ↦ scaledBasis k (xs m) (xs (m + 1)) r₁ p.1 *
      scaledBasis k (ys n) (ys (n + 1)) r₂ p.2) := by
  let P₁ : Polynomial ℝ := (refBasisPoly k r₁).comp
    (Polynomial.C ((xs (m + 1) - xs m)⁻¹) * (Polynomial.X - Polynomial.C (xs m)))
  let P₂ : Polynomial ℝ := (refBasisPoly k r₂).comp
    (Polynomial.C ((ys (n + 1) - ys n)⁻¹) * (Polynomial.X - Polynomial.C (ys n)))
  have hP₁ : P₁ ∈ Polynomial.degreeLE ℝ k := by
    rw [Polynomial.mem_degreeLE]
    have h1 : (refBasisPoly k r₁).natDegree ≤ k := by
      have := Lagrange.natDegree_basis (injective_refNode k).injOn (Finset.mem_univ r₁)
      simpa [refBasisPoly_def] using this.le
    have h2 : (Polynomial.C ((xs (m + 1) - xs m)⁻¹) *
        (Polynomial.X - Polynomial.C (xs m))).natDegree ≤ 1 :=
      Polynomial.natDegree_mul_le.trans (by simp)
    exact Polynomial.degree_le_natDegree.trans (WithBot.coe_le_coe.mpr
      (Polynomial.natDegree_comp_le.trans (by nlinarith)))
  have hP₂ : P₂ ∈ Polynomial.degreeLE ℝ k := by
    rw [Polynomial.mem_degreeLE]
    have h1 : (refBasisPoly k r₂).natDegree ≤ k := by
      have := Lagrange.natDegree_basis (injective_refNode k).injOn (Finset.mem_univ r₂)
      simpa [refBasisPoly_def] using this.le
    have h2 : (Polynomial.C ((ys (n + 1) - ys n)⁻¹) *
        (Polynomial.X - Polynomial.C (ys n))).natDegree ≤ 1 :=
      Polynomial.natDegree_mul_le.trans (by simp)
    exact Polynomial.degree_le_natDegree.trans (WithBot.coe_le_coe.mpr
      (Polynomial.natDegree_comp_le.trans (by nlinarith)))
  have heval : (fun p : ℝ × ℝ ↦ P₁.eval p.1 * P₂.eval p.2) =
      fun p ↦ scaledBasis k (xs m) (xs (m + 1)) r₁ p.1 *
        scaledBasis k (ys n) (ys (n + 1)) r₂ p.2 := by
    ext ⟨x, y⟩
    simp [P₁, P₂, scaledBasis_def, refBasis_def, Polynomial.eval_comp, div_eq_mul_inv, mul_comm]
  rw [← heval]
  exact MemPolyQkOn.sepProd_poly k s P₁ P₂ hP₁ hP₂

private lemma hat1DCore_mem_piecewise_on_Icc {N k i s : ℕ} (hk : 1 ≤ k)
    {xs : ℕ → ℝ} (hxs : StrictMonoOn xs (Set.Iic N)) {m : ℕ} (hm : m < N) :
    (∀ x ∈ Set.Icc (xs m) (xs (m + 1)), hat1DCore N k xs i s x = 0) ∨
      ∃ r : Fin (k + 1), ∀ x ∈ Set.Icc (xs m) (xs (m + 1)),
        hat1DCore N k xs i s x = scaledBasis k (xs m) (xs (m + 1)) r x := by
  by_cases h1 : i = m ∧ s = 0
  · exact Or.inr ⟨0, fun x hx ↦ by rw [hat1DCore_eq_on_Icc hk hxs hm hx, ite_eq_left h1]⟩
  · by_cases h2 : i = m + 1 ∧ s = 0
    · exact Or.inr ⟨Fin.last k, fun x hx ↦ by
        rw [hat1DCore_eq_on_Icc hk hxs hm hx, ite_eq_right h1, ite_eq_left h2]⟩
    · by_cases h3 : i = m ∧ 0 < s ∧ s < k
      · exact Or.inr ⟨⟨s, Nat.lt_succ_of_lt h3.2.2⟩, fun x hx ↦ by
          rw [hat1DCore_eq_on_Icc hk hxs hm hx, ite_eq_right h1, ite_eq_right h2,
            dite_eq_left h3]⟩
      · exact Or.inl fun x hx ↦ by
          rw [hat1DCore_eq_on_Icc hk hxs hm hx, ite_eq_right h1, ite_eq_right h2,
            dite_eq_right h3]

theorem IsRegular.hat2D_isPiecewiseQk {T : TensorMesh} (hT : T.IsRegular) {k : ℕ} (hk : 1 ≤ k)
    (i s j t : ℕ) : T.IsPiecewiseQk k (T.hat2D k i s j t) := by
  refine ⟨(hT.hat2D_continuous hk i s j t).continuousOn, fun m hm n hn ↦ ?_⟩
  have hX : (∀ x ∈ Set.Icc (T.x m) (T.x (m + 1)), T.hatX k i s x = 0) ∨
      ∃ r : Fin (k + 1), ∀ x ∈ Set.Icc (T.x m) (T.x (m + 1)),
        T.hatX k i s x = scaledBasis k (T.x m) (T.x (m + 1)) r x := by
    by_cases hlast : s = k ∧ i < T.N
    · simpa [hatX_def, hat1D, hlast] using
        hat1DCore_mem_piecewise_on_Icc hk hT.2.1 hm (i := i + 1) (s := 0)
    · simpa [hatX_def, hat1D, hlast] using
        hat1DCore_mem_piecewise_on_Icc hk hT.2.1 hm (i := i) (s := s)
  have hY : (∀ y ∈ Set.Icc (T.y n) (T.y (n + 1)), T.hatY k j t y = 0) ∨
      ∃ r : Fin (k + 1), ∀ y ∈ Set.Icc (T.y n) (T.y (n + 1)),
        T.hatY k j t y = scaledBasis k (T.y n) (T.y (n + 1)) r y := by
    by_cases hlast : t = k ∧ j < T.N
    · simpa [hatY_def, hat1D, hlast] using
        hat1DCore_mem_piecewise_on_Icc hk hT.2.2.1 hn (i := j + 1) (s := 0)
    · simpa [hatY_def, hat1D, hlast] using
        hat1DCore_mem_piecewise_on_Icc hk hT.2.2.1 hn (i := j) (s := t)
  rcases hX with hX0 | ⟨rx, hXr⟩
  · refine ⟨0, fun p hp ↦ ?_⟩
    rw [T.rect_def, Set.mem_prod] at hp
    simp [hat2D_def, hX0 p.1 hp.1]
  · rcases hY with hY0 | ⟨ry, hYr⟩
    · refine ⟨0, fun p hp ↦ ?_⟩
      rw [T.rect_def, Set.mem_prod] at hp
      simp [hat2D_def, hY0 p.2 hp.2]
    · obtain ⟨c, hc⟩ := scaledBasis_mem_polyQkOn_of_hat1D (xs := T.x) (ys := T.y) (m := m) (n := n)
        rx ry (T.rect m n)
      refine ⟨c, fun p hp ↦ ?_⟩
      have hp' : p.1 ∈ Set.Icc (T.x m) (T.x (m + 1)) ∧ p.2 ∈ Set.Icc (T.y n) (T.y (n + 1)) := by
        rw [T.rect_def, Set.mem_prod] at hp; exact hp
      rw [hat2D_def, hXr p.1 hp'.1, hYr p.2 hp'.2]
      exact hc p hp

private lemma hat1DCore_zero_at_endpoints {N k i s : ℕ} (hN : 0 < N) (hk : 1 ≤ k)
    {xs : ℕ → ℝ} (hxs : StrictMonoOn xs (Set.Iic N))
    (hmem : (i, s) ∈ nodeFinset N k) (hnot0 : ¬ (i = 0 ∧ s = 0))
    (hnotN : ¬ (i = N ∧ s = 0)) :
    hat1DCore N k xs i s (xs 0) = 0 ∧ hat1DCore N k xs i s (xs N) = 0 := by
  have h0mem : (0, 0) ∈ nodeFinset N k := mem_nodeFinset_iff.mpr (Or.inl ⟨hN, hk⟩)
  have hNmem : (N, 0) ∈ nodeFinset N k := mem_nodeFinset_iff.mpr (Or.inr ⟨rfl, rfl⟩)
  have e0 := hat1DCore_eval_subnode hN hk hxs hmem h0mem
  have eN := hat1DCore_eval_subnode hN hk hxs hmem hNmem
  simp only [Nat.cast_zero, zero_div, zero_mul, add_zero] at e0 eN
  rw [ite_eq_right hnot0] at e0
  rw [ite_eq_right hnotN] at eN
  exact ⟨e0, eN⟩

theorem IsRegular.hat2D_vanishesOnBoundary {T : TensorMesh} (hT : T.IsRegular) {k : ℕ}
    (hk : 1 ≤ k) {i s j t : ℕ}
    (hix : (i, s) ∈ nodeFinset T.N k) (hjy : (j, t) ∈ nodeFinset T.N k)
    (hx0 : ¬ (i = 0 ∧ s = 0)) (hxN : ¬ (i = T.N ∧ s = 0))
    (hy0 : ¬ (j = 0 ∧ t = 0)) (hyN : ¬ (j = T.N ∧ t = 0)) :
    VanishesOnBoundary (T.hat2D k i s j t) := by
  intro p hp
  rw [mem_unitSquareBoundary_iff_sides] at hp
  have hXb := hat1DCore_zero_at_endpoints hT.pos hk hT.2.1 hix hx0 hxN
  have hYb := hat1DCore_zero_at_endpoints hT.pos hk hT.2.2.1 hjy hy0 hyN
  rw [hat2D_def, hatX_def, hatY_def, hat1D_eq_core_of_mem_nodeFinset hix,
    hat1D_eq_core_of_mem_nodeFinset hjy]
  rcases hp.2 with h0 | h1 | h2 | h3
  · rw [h0.trans hT.2.2.2.1.symm, hXb.1, zero_mul]
  · rw [h1.trans hT.2.2.2.2.1.symm, hXb.2, zero_mul]
  · rw [h2.trans hT.2.2.2.2.2.1.symm, hYb.1, mul_zero]
  · rw [h3.trans hT.2.2.2.2.2.2.symm, hYb.2, mul_zero]

theorem IsRegular.hat2D_memFiniteElementSpace {T : TensorMesh} (hT : T.IsRegular) {k : ℕ}
    (hk : 1 ≤ k) {i s j t : ℕ}
    (hix : (i, s) ∈ nodeFinset T.N k) (hjy : (j, t) ∈ nodeFinset T.N k)
    (hx0 : ¬ (i = 0 ∧ s = 0)) (hxN : ¬ (i = T.N ∧ s = 0))
    (hy0 : ¬ (j = 0 ∧ t = 0)) (hyN : ¬ (j = T.N ∧ t = 0)) :
    T.MemFiniteElementSpace k (T.hat2D k i s j t) :=
  ⟨hT.hat2D_isPiecewiseQk hk i s j t, hT.hat2D_vanishesOnBoundary hk hix hjy hx0 hxN hy0 hyN⟩

/-- Global degree-`k` Lagrange nodal interpolant `v^I` of `v : ℝ × ℝ → ℝ` on `T`. -/
def lagrangeInterp (T : TensorMesh) (k : ℕ) (v : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  ∑ q₁ ∈ nodeFinset T.N k, ∑ q₂ ∈ nodeFinset T.N k,
    v (T.subnodeX k q₁.1 q₁.2, T.subnodeY k q₂.1 q₂.2) * T.hat2D k q₁.1 q₁.2 q₂.1 q₂.2 p

theorem lagrangeInterp_def (T : TensorMesh) (k : ℕ) (v : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    T.lagrangeInterp k v p =
      ∑ q₁ ∈ nodeFinset T.N k, ∑ q₂ ∈ nodeFinset T.N k,
        v (T.subnodeX k q₁.1 q₁.2, T.subnodeY k q₂.1 q₂.2) * T.hat2D k q₁.1 q₁.2 q₂.1 q₂.2 p :=
  rfl

/-- Explicit expansion of `T.lagrangeInterp k v p` separating interior cells from the right/top
boundary nodes `(T.N, 0)`. -/
theorem lagrangeInterp_eq_explicit_sums (T : TensorMesh) (k : ℕ) (v : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    T.lagrangeInterp k v p =
      (∑ i ∈ Finset.range T.N, ∑ s ∈ Finset.range k,
        ((∑ j ∈ Finset.range T.N, ∑ t ∈ Finset.range k,
            v (T.subnodeX k i s, T.subnodeY k j t) * T.hat2D k i s j t p) +
          v (T.subnodeX k i s, T.y T.N) * T.hat2D k i s T.N 0 p)) +
      ((∑ j ∈ Finset.range T.N, ∑ t ∈ Finset.range k,
          v (T.x T.N, T.subnodeY k j t) * T.hat2D k T.N 0 j t p) +
        v (T.x T.N, T.y T.N) * T.hat2D k T.N 0 T.N 0 p) := by
  have hmem_N : (T.N, 0) ∉ Finset.range T.N ×ˢ Finset.range k := by simp
  have split_sum : ∀ f : ℕ × ℕ → ℝ,
      ∑ q ∈ nodeFinset T.N k, f q =
        (∑ i ∈ Finset.range T.N, ∑ s ∈ Finset.range k, f (i, s)) + f (T.N, 0) := by
    intro f
    rw [nodeFinset_def, Finset.sum_insert hmem_N, Finset.sum_product, add_comm]
  rw [lagrangeInterp_def, split_sum]
  simp_rw [split_sum, subnodeX_zero, subnodeY_zero]

theorem IsRegular.lagrangeInterp_isPiecewiseQk {T : TensorMesh} (hT : T.IsRegular) {k : ℕ}
    (hk : 1 ≤ k) (v : ℝ × ℝ → ℝ) : T.IsPiecewiseQk k (T.lagrangeInterp k v) := by
  have hfn : T.lagrangeInterp k v = fun p ↦
      ∑ q₁ ∈ nodeFinset T.N k, ∑ q₂ ∈ nodeFinset T.N k,
        v (T.subnodeX k q₁.1 q₁.2, T.subnodeY k q₂.1 q₂.2) * T.hat2D k q₁.1 q₁.2 q₂.1 q₂.2 p :=
    funext (T.lagrangeInterp_def k v)
  rw [hfn]
  refine IsPiecewiseQk.finset_sum (nodeFinset T.N k) fun q₁ _ ↦ ?_
  refine IsPiecewiseQk.finset_sum (nodeFinset T.N k) fun q₂ _ ↦ ?_
  exact (hT.hat2D_isPiecewiseQk hk q₁.1 q₁.2 q₂.1 q₂.2).const_mul _

theorem IsRegular.lagrangeInterp_eval_subnode {T : TensorMesh} (hT : T.IsRegular) {k : ℕ}
    (hk : 1 ≤ k) (v : ℝ × ℝ → ℝ) {i s j t : ℕ}
    (hix : (i, s) ∈ nodeFinset T.N k) (hjy : (j, t) ∈ nodeFinset T.N k) :
    T.lagrangeInterp k v (T.subnodeX k i s, T.subnodeY k j t) =
      v (T.subnodeX k i s, T.subnodeY k j t) := by
  rw [lagrangeInterp_def]
  have hX_eval : ∀ q₁ ∈ nodeFinset T.N k,
      T.hatX k q₁.1 q₁.2 (T.subnodeX k i s) = if q₁ = (i, s) then 1 else 0 := by
    intro q₁ hq₁
    rw [hatX_def, hat1D_eq_core_of_mem_nodeFinset hq₁, subnodeX_def, hx_def]
    simpa [Prod.ext_iff] using hat1DCore_eval_subnode hT.pos hk hT.2.1 hq₁ hix
  have hY_eval : ∀ q₂ ∈ nodeFinset T.N k,
      T.hatY k q₂.1 q₂.2 (T.subnodeY k j t) = if q₂ = (j, t) then 1 else 0 := by
    intro q₂ hq₂
    rw [hatY_def, hat1D_eq_core_of_mem_nodeFinset hq₂, subnodeY_def, hy_def]
    simpa [Prod.ext_iff] using hat1DCore_eval_subnode hT.pos hk hT.2.2.1 hq₂ hjy
  calc ∑ q₁ ∈ nodeFinset T.N k, ∑ q₂ ∈ nodeFinset T.N k,
        v (T.subnodeX k q₁.1 q₁.2, T.subnodeY k q₂.1 q₂.2) *
          T.hat2D k q₁.1 q₁.2 q₂.1 q₂.2 (T.subnodeX k i s, T.subnodeY k j t)
      = ∑ q₁ ∈ nodeFinset T.N k, ∑ q₂ ∈ nodeFinset T.N k,
          if q₁ = (i, s) ∧ q₂ = (j, t) then v (T.subnodeX k i s, T.subnodeY k j t) else 0 := by
        refine Finset.sum_congr rfl fun q₁ hq₁ ↦ Finset.sum_congr rfl fun q₂ hq₂ ↦ ?_
        rw [hat2D_def, hX_eval q₁ hq₁, hY_eval q₂ hq₂]
        split_ifs with h12 h1 h2 <;> simp_all
    _ = v (T.subnodeX k i s, T.subnodeY k j t) := by
        rw [Finset.sum_eq_single (i, s) (fun q₁ _ hne ↦ by simp [hne]) (fun h ↦ absurd hix h)]
        rw [Finset.sum_eq_single (j, t) (fun q₂ _ hne ↦ by simp [hne]) (fun h ↦ absurd hjy h)]
        simp

private lemma sum_nodeFinset_hat1D_eq_local {N k : ℕ} (hk : 1 ≤ k)
    {xs : ℕ → ℝ} (hxs : StrictMonoOn xs (Set.Iic N)) {ℓ : ℕ} (hℓ : ℓ < N)
    {u : ℝ} (hu : u ∈ Set.Icc (xs ℓ) (xs (ℓ + 1))) (g : ℝ → ℝ) :
    (∑ q ∈ nodeFinset N k,
      g (xs q.1 + ((q.2 : ℝ) / (k : ℝ)) * (xs (q.1 + 1) - xs q.1)) * hat1D N k xs q.1 q.2 u) =
      ∑ r : Fin (k + 1),
        g (localNode k (xs ℓ) (xs (ℓ + 1)) r) * scaledBasis k (xs ℓ) (xs (ℓ + 1)) r u := by
  have hcongr : (∑ q ∈ nodeFinset N k,
      g (xs q.1 + ((q.2 : ℝ) / (k : ℝ)) * (xs (q.1 + 1) - xs q.1)) * hat1D N k xs q.1 q.2 u) =
      ∑ q ∈ nodeFinset N k,
        if q = (ℓ, 0) then g (xs ℓ) * scaledBasis k (xs ℓ) (xs (ℓ + 1)) 0 u
        else if q = (ℓ + 1, 0) then
          g (xs (ℓ + 1)) * scaledBasis k (xs ℓ) (xs (ℓ + 1)) (Fin.last k) u
        else if hmem : q.1 = ℓ ∧ 0 < q.2 ∧ q.2 < k then
          g (xs ℓ + ((q.2 : ℝ) / (k : ℝ)) * (xs (ℓ + 1) - xs ℓ)) *
            scaledBasis k (xs ℓ) (xs (ℓ + 1)) ⟨q.2, Nat.lt_succ_of_lt hmem.2.2⟩ u
        else 0 := by
    refine Finset.sum_congr rfl fun q hq ↦ ?_
    rw [hat1D_eq_core_of_mem_nodeFinset hq, hat1DCore_eq_on_Icc hk hxs hℓ hu]
    by_cases h1 : q.1 = ℓ ∧ q.2 = 0
    · have hq1 : q = (ℓ, 0) := Prod.ext h1.1 h1.2
      rw [ite_eq_left h1, ite_eq_left hq1, h1.1, h1.2]
      simp
    · have hq1 : q ≠ (ℓ, 0) := fun h ↦ h1 ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
      rw [ite_eq_right h1, ite_eq_right hq1]
      by_cases h2 : q.1 = ℓ + 1 ∧ q.2 = 0
      · have hq2 : q = (ℓ + 1, 0) := Prod.ext h2.1 h2.2
        rw [ite_eq_left h2, ite_eq_left hq2, h2.1, h2.2]
        simp
      · have hq2 : q ≠ (ℓ + 1, 0) := fun h ↦ h2 ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
        rw [ite_eq_right h2, ite_eq_right hq2]
        by_cases h3 : q.1 = ℓ ∧ 0 < q.2 ∧ q.2 < k
        · rw [dite_eq_left h3, dite_eq_left h3]
          congr 1; simp only [h3.1]
        · rw [dite_eq_right h3, dite_eq_right h3, mul_zero]
  rw [hcongr]
  have hsub : insert (ℓ, 0) (insert (ℓ + 1, 0) ((Finset.Ioo 0 k).image (fun s ↦ (ℓ, s)))) ⊆
      nodeFinset N k := by
    intro q hq
    simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_Ioo] at hq
    rcases hq with rfl | rfl | ⟨s, hs, rfl⟩
    · exact mem_nodeFinset_iff.mpr (Or.inl ⟨hℓ, hk⟩)
    · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hℓ) with hEq | hlt
      · exact mem_nodeFinset_iff.mpr (Or.inr ⟨hEq, rfl⟩)
      · exact mem_nodeFinset_iff.mpr (Or.inl ⟨hlt, hk⟩)
    · exact mem_nodeFinset_iff.mpr (Or.inl ⟨hℓ, hs.2⟩)
  rw [← Finset.sum_subset hsub]
  · have hℓ_ne : (ℓ, 0) ≠ (ℓ + 1, 0) := by simp
    have hℓ_notin : (ℓ, 0) ∉ insert (ℓ + 1, 0) ((Finset.Ioo 0 k).image (fun s ↦ (ℓ, s))) := by
      simp [hℓ_ne]
    have hℓ1_notin : (ℓ + 1, 0) ∉ (Finset.Ioo 0 k).image (fun s ↦ (ℓ, s)) := by simp
    rw [Finset.sum_insert hℓ_notin, Finset.sum_insert hℓ1_notin,
      Finset.sum_image (by intro a _ b _ h; exact (Prod.mk.inj h).2)]
    simp only [↓reduceIte, hℓ_ne.symm]
    have hinner : ∑ x ∈ Finset.Ioo 0 k,
        (if (ℓ, x) = (ℓ, 0) then g (xs ℓ) * scaledBasis k (xs ℓ) (xs (ℓ + 1)) 0 u
        else if (ℓ, x) = (ℓ + 1, 0) then
          g (xs (ℓ + 1)) * scaledBasis k (xs ℓ) (xs (ℓ + 1)) (Fin.last k) u
        else if hmem : True ∧ 0 < x ∧ x < k then
          g (xs ℓ + (x : ℝ) / (k : ℝ) * (xs (ℓ + 1) - xs ℓ)) *
            scaledBasis k (xs ℓ) (xs (ℓ + 1)) ⟨x, Nat.lt_succ_of_lt hmem.2.2⟩ u
        else 0) =
        ∑ s ∈ Finset.Ioo 0 k,
          if hs : 0 < s ∧ s < k then
            g (localNode k (xs ℓ) (xs (ℓ + 1)) ⟨s, Nat.lt_succ_of_lt hs.2⟩) *
              scaledBasis k (xs ℓ) (xs (ℓ + 1)) ⟨s, Nat.lt_succ_of_lt hs.2⟩ u
          else 0 := by
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      have hs' := Finset.mem_Ioo.mp hs
      have hne0 : (ℓ, s) ≠ (ℓ, 0) := by simp [hs'.1.ne']
      have hne1 : (ℓ, s) ≠ (ℓ + 1, 0) := by simp
      rw [ite_eq_right hne0, ite_eq_right hne1, dite_eq_left ⟨trivial, hs'⟩, dite_eq_left hs']
      simp [localNode_def, refNode_def]
    rw [hinner]
    have hdisj_fin : ({0, Fin.last k} : Finset (Fin (k + 1))) ⊆ Finset.univ := Finset.subset_univ _
    have h0_ne_last : (0 : Fin (k + 1)) ≠ Fin.last k := by
      intro h; have := congrArg Fin.val h; simp at this; omega
    have him : (Finset.univ \ {0, Fin.last k} : Finset (Fin (k + 1))) =
        (Finset.Ioo 0 k).attach.image fun s ↦
          ⟨s.val, Nat.lt_succ_of_lt (Finset.mem_Ioo.mp s.property).2⟩ := by
      ext ⟨s, hs⟩
      simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
        true_and, Fin.ext_iff, Fin.val_zero, Fin.val_last, not_or, Finset.mem_image,
        Finset.mem_attach, Subtype.exists, Finset.mem_Ioo]
      constructor
      · rintro ⟨h0, hk'⟩
        exact ⟨s, ⟨Nat.pos_of_ne_zero h0, Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hs) hk'⟩, rfl⟩
      · rintro ⟨s', ⟨hs0, hsk⟩, rfl⟩
        exact ⟨hs0.ne', hsk.ne⟩
    have hfin_split : ∑ r : Fin (k + 1),
        g (localNode k (xs ℓ) (xs (ℓ + 1)) r) * scaledBasis k (xs ℓ) (xs (ℓ + 1)) r u =
        g (xs ℓ) * scaledBasis k (xs ℓ) (xs (ℓ + 1)) 0 u +
          (g (xs (ℓ + 1)) * scaledBasis k (xs ℓ) (xs (ℓ + 1)) (Fin.last k) u +
            ∑ s ∈ Finset.Ioo 0 k,
              if hs : 0 < s ∧ s < k then
                g (localNode k (xs ℓ) (xs (ℓ + 1)) ⟨s, Nat.lt_succ_of_lt hs.2⟩) *
                  scaledBasis k (xs ℓ) (xs (ℓ + 1)) ⟨s, Nat.lt_succ_of_lt hs.2⟩ u
              else 0) := by
      rw [← Finset.sum_sdiff hdisj_fin, Finset.sum_pair h0_ne_last, localNode_zero,
        localNode_last hk, him, Finset.sum_image (by
          intro a _ b _ h; ext; exact congrArg Fin.val h)]
      have hmid : ∑ x ∈ (Finset.Ioo 0 k).attach,
          g (localNode k (xs ℓ) (xs (ℓ +
              1)) ⟨x.val, Nat.lt_succ_of_lt (Finset.mem_Ioo.mp x.property).2⟩) *
            scaledBasis k (xs ℓ) (xs (ℓ + 1))
              ⟨x.val, Nat.lt_succ_of_lt (Finset.mem_Ioo.mp x.property).2⟩ u =
          ∑ s ∈ Finset.Ioo 0 k,
            if hs : 0 < s ∧ s < k then
              g (localNode k (xs ℓ) (xs (ℓ + 1)) ⟨s, Nat.lt_succ_of_lt hs.2⟩) *
                scaledBasis k (xs ℓ) (xs (ℓ + 1)) ⟨s, Nat.lt_succ_of_lt hs.2⟩ u
            else 0 := by
        calc ∑ x ∈ (Finset.Ioo 0 k).attach,
              g (localNode k (xs ℓ) (xs (ℓ + 1))
                  ⟨x.val, Nat.lt_succ_of_lt (Finset.mem_Ioo.mp x.property).2⟩) *
                scaledBasis k (xs ℓ) (xs (ℓ + 1))
                  ⟨x.val, Nat.lt_succ_of_lt (Finset.mem_Ioo.mp x.property).2⟩ u
            = ∑ x ∈ (Finset.Ioo 0 k).attach,
                if hs : 0 < x.val ∧ x.val < k then
                  g (localNode k (xs ℓ) (xs (ℓ + 1)) ⟨x.val, Nat.lt_succ_of_lt hs.2⟩) *
                    scaledBasis k (xs ℓ) (xs (ℓ + 1)) ⟨x.val, Nat.lt_succ_of_lt hs.2⟩ u
                else 0 := by
              refine Finset.sum_congr rfl fun x _ ↦ ?_
              rw [dite_eq_left (Finset.mem_Ioo.mp x.property)]
          _ = _ := Finset.sum_attach (Finset.Ioo 0 k) fun s ↦
              if hs : 0 < s ∧ s < k then
                g (localNode k (xs ℓ) (xs (ℓ + 1)) ⟨s, Nat.lt_succ_of_lt hs.2⟩) *
                  scaledBasis k (xs ℓ) (xs (ℓ + 1)) ⟨s, Nat.lt_succ_of_lt hs.2⟩ u
              else 0
      rw [hmid]; ring
    exact hfin_split.symm
  · intro q _ hnot
    simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_Ioo, not_or, not_exists,
      not_and] at hnot
    have hne1 : q ≠ (ℓ, 0) := hnot.1
    have hne2 : q ≠ (ℓ + 1, 0) := hnot.2.1
    have hnot3 : ¬ (q.1 = ℓ ∧ 0 < q.2 ∧ q.2 < k) := fun h ↦
      hnot.2.2 q.2 ⟨h.2.1, h.2.2⟩ (Prod.ext h.1.symm rfl)
    rw [ite_eq_right hne1, ite_eq_right hne2, dite_eq_right hnot3]

/-- Local tensor-product Lagrange interpolant characterization on each closed cell `T.rect m n`. -/
theorem IsRegular.lagrangeInterp_eq_on_rect {T : TensorMesh} (hT : T.IsRegular) {k : ℕ}
    (hk : 1 ≤ k) (v : ℝ × ℝ → ℝ) {m n : ℕ} (hm : m < T.N) (hn : n < T.N)
    {p : ℝ × ℝ} (hp : p ∈ T.rect m n) :
    T.lagrangeInterp k v p =
      ∑ r₁ : Fin (k + 1), ∑ r₂ : Fin (k + 1),
        v (localNode k (T.x m) (T.x (m + 1)) r₁, localNode k (T.y n) (T.y (n + 1)) r₂) *
          scaledBasis k (T.x m) (T.x (m + 1)) r₁ p.1 *
          scaledBasis k (T.y n) (T.y (n + 1)) r₂ p.2 := by
  have hp' : p.1 ∈ Set.Icc (T.x m) (T.x (m + 1)) ∧ p.2 ∈ Set.Icc (T.y n) (T.y (n + 1)) := by
    rw [T.rect_def, Set.mem_prod] at hp; exact hp
  rw [lagrangeInterp_def]
  have step1 : ∀ q₁ ∈ nodeFinset T.N k,
      (∑ q₂ ∈ nodeFinset T.N k,
        v (T.subnodeX k q₁.1 q₁.2, T.subnodeY k q₂.1 q₂.2) * T.hat2D k q₁.1 q₁.2 q₂.1 q₂.2 p) =
      T.hatX k q₁.1 q₁.2 p.1 *
        ∑ r₂ : Fin (k + 1),
          v (T.subnodeX k q₁.1 q₁.2, localNode k (T.y n) (T.y (n + 1)) r₂) *
            scaledBasis k (T.y n) (T.y (n + 1)) r₂ p.2 := by
    intro q₁ _
    have hsum := sum_nodeFinset_hat1D_eq_local hk hT.2.2.1 hn hp'.2
      (fun y ↦ v (T.subnodeX k q₁.1 q₁.2, y))
    rw [Finset.mul_sum]
    calc ∑ q₂ ∈ nodeFinset T.N k,
          v (T.subnodeX k q₁.1 q₁.2, T.subnodeY k q₂.1 q₂.2) * T.hat2D k q₁.1 q₁.2 q₂.1 q₂.2 p
        = ∑ q₂ ∈ nodeFinset T.N k,
            T.hatX k q₁.1 q₁.2 p.1 *
              (v (T.subnodeX k q₁.1 q₁.2, T.y q₂.1 + ((q₂.2 : ℝ) / (k : ℝ)) *
                (T.y (q₂.1 + 1) - T.y q₂.1)) * hat1D T.N k T.y q₂.1 q₂.2 p.2) := by
          refine Finset.sum_congr rfl fun q₂ _ ↦ ?_
          rw [hat2D_def, hatY_def, subnodeY_def, hy_def]
          ring
      _ = ∑ r₂ : Fin (k + 1),
            T.hatX k q₁.1 q₁.2 p.1 *
              (v (T.subnodeX k q₁.1 q₁.2, localNode k (T.y n) (T.y (n + 1)) r₂) *
                scaledBasis k (T.y n) (T.y (n + 1)) r₂ p.2) := by
          rw [← Finset.mul_sum, hsum, Finset.mul_sum]
  rw [Finset.sum_congr rfl step1]
  have hsumX := fun r₂ : Fin (k + 1) ↦
    sum_nodeFinset_hat1D_eq_local hk hT.2.1 hm hp'.1
      (fun x ↦ v (x, localNode k (T.y n) (T.y (n + 1)) r₂))
  calc ∑ q₁ ∈ nodeFinset T.N k,
        T.hatX k q₁.1 q₁.2 p.1 *
          ∑ r₂ : Fin (k + 1),
            v (T.subnodeX k q₁.1 q₁.2, localNode k (T.y n) (T.y (n + 1)) r₂) *
              scaledBasis k (T.y n) (T.y (n + 1)) r₂ p.2
      = ∑ r₂ : Fin (k + 1),
          (∑ q₁ ∈ nodeFinset T.N k,
            v (T.x q₁.1 + ((q₁.2 : ℝ) / (k : ℝ)) * (T.x (q₁.1 + 1) - T.x q₁.1),
              localNode k (T.y n) (T.y (n + 1)) r₂) * hat1D T.N k T.x q₁.1 q₁.2 p.1) *
            scaledBasis k (T.y n) (T.y (n + 1)) r₂ p.2 := by
        simp_rw [Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun r₂ _ ↦ Finset.sum_congr rfl fun q₁ _ ↦ ?_
        rw [hatX_def, subnodeX_def, hx_def]
        ring
    _ = ∑ r₂ : Fin (k + 1),
          (∑ r₁ : Fin (k + 1),
            v (localNode k (T.x m) (T.x (m + 1)) r₁, localNode k (T.y n) (T.y (n + 1)) r₂) *
              scaledBasis k (T.x m) (T.x (m + 1)) r₁ p.1) *
            scaledBasis k (T.y n) (T.y (n + 1)) r₂ p.2 := by
        refine Finset.sum_congr rfl fun r₂ _ ↦ ?_
        rw [hsumX r₂]
    _ = ∑ r₁ : Fin (k + 1), ∑ r₂ : Fin (k + 1),
          v (localNode k (T.x m) (T.x (m + 1)) r₁, localNode k (T.y n) (T.y (n + 1)) r₂) *
            scaledBasis k (T.x m) (T.x (m + 1)) r₁ p.1 *
            scaledBasis k (T.y n) (T.y (n + 1)) r₂ p.2 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun r₂ _ ↦ ?_
        rw [Finset.sum_mul]

/-- **Piecewise $\mathcal{Q}_k$ reproduction**: if `T.IsPiecewiseQk k v`, then
`T.lagrangeInterp k v` agrees identically with `v` on `unitSquareClosed`. -/
theorem IsRegular.lagrangeInterp_eq_self_of_isPiecewiseQk {T : TensorMesh} (hT : T.IsRegular)
    {k : ℕ} (hk : 1 ≤ k) {v : ℝ × ℝ → ℝ} (hv : T.IsPiecewiseQk k v)
    {p : ℝ × ℝ} (hp : p ∈ unitSquareClosed) :
    T.lagrangeInterp k v p = v p := by
  rw [hT.unitSquareClosed_eq_biUnion_rect] at hp
  simp only [Set.mem_iUnion, Finset.mem_product, Finset.mem_range, exists_prop, Prod.exists] at hp
  rcases hp with ⟨m, n, ⟨hm, hn⟩, hpmn⟩
  rw [hT.lagrangeInterp_eq_on_rect hk v hm hn hpmn]
  rcases hv.2 m hm n hn with ⟨c, hc⟩
  have hxm : T.x m ≠ T.x (m + 1) := (hT.x_lt_x (Nat.lt_succ_self m) hm).ne
  have hyn : T.y n ≠ T.y (n + 1) := (hT.y_lt_y (Nat.lt_succ_self n) hn).ne
  have hnode_mem : ∀ r₁ r₂ : Fin (k + 1),
      (localNode k (T.x m) (T.x (m + 1)) r₁, localNode k (T.y n) (T.y (n + 1)) r₂) ∈
        T.rect m n := by
    intro r₁ r₂
    rw [T.rect_def, Set.mem_prod]
    exact ⟨localNode_mem_Icc k (hT.x_lt_x (Nat.lt_succ_self m) hm).le r₁,
      localNode_mem_Icc k (hT.y_lt_y (Nat.lt_succ_self n) hn).le r₂⟩
  have hreprodX : ∀ a : Fin (k + 1),
      ∑ r₁ : Fin (k + 1),
        (localNode k (T.x m) (T.x (m + 1)) r₁) ^ (a : ℕ) *
          scaledBasis k (T.x m) (T.x (m + 1)) r₁ p.1 = p.1 ^ (a : ℕ) := by
    intro a
    have hdeg : (Polynomial.X ^ (a : ℕ) : Polynomial ℝ) ∈ Polynomial.degreeLE ℝ k := by
      rw [Polynomial.mem_degreeLE]
      exact (Polynomial.degree_X_pow_le (a : ℕ)).trans
        (Nat.cast_le.mpr (Nat.lt_succ_iff.mp a.isLt))
    simpa [lagrangeInterp1D_def] using
      lagrangeInterp1D_eval_poly k hxm (Polynomial.X ^ (a : ℕ)) hdeg p.1
  have hreprodY : ∀ b : Fin (k + 1),
      ∑ r₂ : Fin (k + 1),
        (localNode k (T.y n) (T.y (n + 1)) r₂) ^ (b : ℕ) *
          scaledBasis k (T.y n) (T.y (n + 1)) r₂ p.2 = p.2 ^ (b : ℕ) := by
    intro b
    have hdeg : (Polynomial.X ^ (b : ℕ) : Polynomial ℝ) ∈ Polynomial.degreeLE ℝ k := by
      rw [Polynomial.mem_degreeLE]
      exact Polynomial.degree_X_pow_le (b : ℕ) |>.trans (Nat.cast_le.mpr
          (Nat.lt_succ_iff.mp b.isLt))
    simpa [lagrangeInterp1D_def] using
      lagrangeInterp1D_eval_poly k hyn (Polynomial.X ^ (b : ℕ)) hdeg p.2
  have step_in : ∀ r₁ r₂ : Fin (k + 1),
      v (localNode k (T.x m) (T.x (m + 1)) r₁, localNode k (T.y n) (T.y (n + 1)) r₂) *
        scaledBasis k (T.x m) (T.x (m + 1)) r₁ p.1 *
        scaledBasis k (T.y n) (T.y (n + 1)) r₂ p.2 =
      ∑ a : Fin (k + 1), ∑ b : Fin (k + 1),
        c a b *
          ((localNode k (T.x m) (T.x (m + 1)) r₁) ^ (a : ℕ) *
            scaledBasis k (T.x m) (T.x (m + 1)) r₁ p.1) *
          ((localNode k (T.y n) (T.y (n + 1)) r₂) ^ (b : ℕ) *
            scaledBasis k (T.y n) (T.y (n + 1)) r₂ p.2) := by
    intro r₁ r₂
    rw [hc _ (hnode_mem r₁ r₂)]
    simp only [Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    ring
  calc ∑ r₁ : Fin (k + 1), ∑ r₂ : Fin (k + 1),
        v (localNode k (T.x m) (T.x (m + 1)) r₁, localNode k (T.y n) (T.y (n + 1)) r₂) *
          scaledBasis k (T.x m) (T.x (m + 1)) r₁ p.1 *
          scaledBasis k (T.y n) (T.y (n + 1)) r₂ p.2
      = ∑ r₁ : Fin (k + 1), ∑ r₂ : Fin (k + 1), ∑ a : Fin (k + 1), ∑ b : Fin (k + 1),
          c a b *
            ((localNode k (T.x m) (T.x (m + 1)) r₁) ^ (a : ℕ) *
              scaledBasis k (T.x m) (T.x (m + 1)) r₁ p.1) *
            ((localNode k (T.y n) (T.y (n + 1)) r₂) ^ (b : ℕ) *
              scaledBasis k (T.y n) (T.y (n + 1)) r₂ p.2) :=
        Finset.sum_congr rfl fun r₁ _ ↦ Finset.sum_congr rfl fun r₂ _ ↦ step_in r₁ r₂
    _ = ∑ a : Fin (k + 1), ∑ b : Fin (k + 1),
          c a b *
            (∑ r₁ : Fin (k + 1),
              (localNode k (T.x m) (T.x (m + 1)) r₁) ^ (a : ℕ) *
                scaledBasis k (T.x m) (T.x (m + 1)) r₁ p.1) *
            (∑ r₂ : Fin (k + 1),
              (localNode k (T.y n) (T.y (n + 1)) r₂) ^ (b : ℕ) *
                scaledBasis k (T.y n) (T.y (n + 1)) r₂ p.2) := by
        let fx : Fin (k + 1) → Fin (k + 1) → ℝ := fun a r₁ ↦
          (localNode k (T.x m) (T.x (m + 1)) r₁) ^ (a : ℕ) *
            scaledBasis k (T.x m) (T.x (m + 1)) r₁ p.1
        let fy : Fin (k + 1) → Fin (k + 1) → ℝ := fun b r₂ ↦
          (localNode k (T.y n) (T.y (n + 1)) r₂) ^ (b : ℕ) *
            scaledBasis k (T.y n) (T.y (n + 1)) r₂ p.2
        change ∑ r₁, ∑ r₂, ∑ a, ∑ b, c a b * fx a r₁ * fy b r₂ =
          ∑ a, ∑ b, c a b * (∑ r₁, fx a r₁) * (∑ r₂, fy b r₂)
        calc ∑ r₁, ∑ r₂, ∑ a, ∑ b, c a b * fx a r₁ * fy b r₂
            = ∑ r₁, ∑ a, ∑ r₂, ∑ b, c a b * fx a r₁ * fy b r₂ := by
              refine Finset.sum_congr rfl fun r₁ _ ↦ Finset.sum_comm
          _ = ∑ a, ∑ r₁, ∑ r₂, ∑ b, c a b * fx a r₁ * fy b r₂ := Finset.sum_comm
          _ = ∑ a, ∑ r₁, ∑ b, ∑ r₂, c a b * fx a r₁ * fy b r₂ := by
              refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun r₁ _ ↦
                Finset.sum_comm
          _ = ∑ a, ∑ b, ∑ r₁, ∑ r₂, c a b * fx a r₁ * fy b r₂ := by
              refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_comm
          _ = ∑ a, ∑ b, c a b * (∑ r₁, fx a r₁) * (∑ r₂, fy b r₂) := by
              refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
              have h1 : ∀ r₁, (∑ r₂ : Fin (k + 1), c a b * fx a r₁ * fy b r₂) =
                  (c a b * fx a r₁) * ∑ r₂ : Fin (k + 1), fy b r₂ :=
                fun r₁ ↦ (Finset.mul_sum _ _ _).symm
              simp_rw [h1, ← Finset.sum_mul, ← Finset.mul_sum]
    _ = ∑ a : Fin (k + 1), ∑ b : Fin (k + 1), c a b * p.1 ^ (a : ℕ) * p.2 ^ (b : ℕ) := by
        refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
        rw [hreprodX a, hreprodY b]
    _ = v p := (hc p hpmn).symm

/-- Every `w ∈ V^N` equals the finite linear combination of the interior nodal basis functions
`\theta_{i,j}^{s,t}` on `unitSquareClosed`. -/
theorem IsRegular.eq_sum_interior_hat2D_of_memFiniteElementSpace {T : TensorMesh} (hT : T.IsRegular)
    {k : ℕ} (hk : 1 ≤ k) {w : ℝ × ℝ → ℝ} (hw : T.MemFiniteElementSpace k w)
    {p : ℝ × ℝ} (hp : p ∈ unitSquareClosed) :
    w p =
      ∑ i ∈ Finset.range T.N, ∑ s ∈ Finset.range k,
        ∑ j ∈ Finset.range T.N, ∑ t ∈ Finset.range k,
          (if (i = 0 ∧ s = 0) ∨ (j = 0 ∧ t = 0) then 0
           else w (T.subnodeX k i s, T.subnodeY k j t) * T.hat2D k i s j t p) := by
  rw [← hT.lagrangeInterp_eq_self_of_isPiecewiseQk hk hw.1 hp, lagrangeInterp_eq_explicit_sums]
  have hw0x : ∀ j ∈ Finset.range T.N, ∀ t ∈ Finset.range k,
      w (T.x T.N, T.subnodeY k j t) = 0 := by
    intro j hj t ht
    apply hw.2
    refine mem_unitSquareBoundary_iff_sides.mpr ⟨⟨?_, ?_, ?_, ?_⟩, Or.inr (Or.inl hT.2.2.2.2.1)⟩
    · exact (hT.x_mem_Icc le_rfl).1
    · exact (hT.x_mem_Icc le_rfl).2
    · exact (hT.subnodeY_mem_Icc (Finset.mem_range.mp hj) (Finset.mem_range.mp ht).le).1
    · exact (hT.subnodeY_mem_Icc (Finset.mem_range.mp hj) (Finset.mem_range.mp ht).le).2
  have hw0y : ∀ i ∈ Finset.range T.N, ∀ s ∈ Finset.range k,
      w (T.subnodeX k i s, T.y T.N) = 0 := by
    intro i hi s hs
    apply hw.2
    refine mem_unitSquareBoundary_iff_sides.mpr
      ⟨⟨?_, ?_, ?_, ?_⟩, Or.inr (Or.inr (Or.inr hT.2.2.2.2.2.2))⟩
    · exact (hT.subnodeX_mem_Icc (Finset.mem_range.mp hi) (Finset.mem_range.mp hs).le).1
    · exact (hT.subnodeX_mem_Icc (Finset.mem_range.mp hi) (Finset.mem_range.mp hs).le).2
    · exact (hT.y_mem_Icc le_rfl).1
    · exact (hT.y_mem_Icc le_rfl).2
  have hwNN : w (T.x T.N, T.y T.N) = 0 := by
    apply hw.2
    exact mem_unitSquareBoundary_iff_sides.mpr
      ⟨⟨(hT.x_mem_Icc le_rfl).1, (hT.x_mem_Icc le_rfl).2,
        (hT.y_mem_Icc le_rfl).1, (hT.y_mem_Icc le_rfl).2⟩, Or.inr (Or.inl hT.2.2.2.2.1)⟩
  have hw0s : ∀ j ∈ Finset.range T.N, ∀ t ∈ Finset.range k,
      w (T.subnodeX k 0 0, T.subnodeY k j t) = 0 := by
    intro j hj t ht
    apply hw.2
    refine mem_unitSquareBoundary_iff_sides.mpr ⟨⟨?_, ?_, ?_, ?_⟩, Or.inl (by
      rw [subnodeX_zero]; exact hT.2.2.2.1)⟩
    · exact (hT.subnodeX_mem_Icc hT.pos (Nat.zero_le k)).1
    · exact (hT.subnodeX_mem_Icc hT.pos (Nat.zero_le k)).2
    · exact (hT.subnodeY_mem_Icc (Finset.mem_range.mp hj) (Finset.mem_range.mp ht).le).1
    · exact (hT.subnodeY_mem_Icc (Finset.mem_range.mp hj) (Finset.mem_range.mp ht).le).2
  have hw0t : ∀ i ∈ Finset.range T.N, ∀ s ∈ Finset.range k,
      w (T.subnodeX k i s, T.subnodeY k 0 0) = 0 := by
    intro i hi s hs
    apply hw.2
    refine mem_unitSquareBoundary_iff_sides.mpr ⟨⟨?_, ?_, ?_, ?_⟩, Or.inr (Or.inr (Or.inl (by
      rw [subnodeY_zero]; exact hT.2.2.2.2.2.1)))⟩
    · exact (hT.subnodeX_mem_Icc (Finset.mem_range.mp hi) (Finset.mem_range.mp hs).le).1
    · exact (hT.subnodeX_mem_Icc (Finset.mem_range.mp hi) (Finset.mem_range.mp hs).le).2
    · exact (hT.subnodeY_mem_Icc hT.pos (Nat.zero_le k)).1
    · exact (hT.subnodeY_mem_Icc hT.pos (Nat.zero_le k)).2
  simp_rw [hwNN, zero_mul, add_zero]
  have hdropX : ∑ j ∈ Finset.range T.N, ∑ t ∈ Finset.range k,
      w (T.x T.N, T.subnodeY k j t) * T.hat2D k T.N 0 j t p = 0 :=
    Finset.sum_eq_zero fun j hj ↦ Finset.sum_eq_zero fun t ht ↦ by simp [hw0x j hj t ht]
  rw [hdropX, add_zero]
  refine Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl fun s hs ↦ ?_
  rw [hw0y i hi s hs, zero_mul, add_zero]
  refine Finset.sum_congr rfl fun j hj ↦ Finset.sum_congr rfl fun t ht ↦ ?_
  split_ifs with hbd
  · rcases hbd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [hw0s j hj t ht, zero_mul]
    · rw [hw0t i hi s hs, zero_mul]
  · rfl

/-- Nontriviality witness for the finite element space `V^N` whenever `1 ≤ k` and `2 ≤ T.N` (or
`2 ≤ k` and `1 ≤ T.N`): there exists `w ∈ V^N` with `w p ≠ 0` for some `p ∈ unitSquareOpen`. -/
theorem IsRegular.exists_memFiniteElementSpace_nonzero {T : TensorMesh} (hT : T.IsRegular)
    {k : ℕ} (hk : 1 ≤ k) (hdim : 2 ≤ T.N ∨ 2 ≤ k) :
    ∃ w : ℝ × ℝ → ℝ, T.MemFiniteElementSpace k w ∧ ∃ p ∈ unitSquareOpen, w p ≠ 0 := by
  have hmem_of : ∀ {i s j t : ℕ}, i < T.N → s < k → j < T.N → t < k →
      ¬ (i = 0 ∧ s = 0) → ¬ (j = 0 ∧ t = 0) →
      ∃ w : ℝ × ℝ → ℝ, T.MemFiniteElementSpace k w ∧ ∃ p ∈ unitSquareOpen, w p ≠ 0 := by
    intro i s j t hi hs hj ht hx0 hy0
    have hix : (i, s) ∈ nodeFinset T.N k := mem_nodeFinset_iff.mpr (Or.inl ⟨hi, hs⟩)
    have hjy : (j, t) ∈ nodeFinset T.N k := mem_nodeFinset_iff.mpr (Or.inl ⟨hj, ht⟩)
    have hxN : ¬ (i = T.N ∧ s = 0) := fun h ↦ hi.ne h.1
    have hyN : ¬ (j = T.N ∧ t = 0) := fun h ↦ hj.ne h.1
    refine ⟨T.hat2D k i s j t, hT.hat2D_memFiniteElementSpace hk hix hjy hx0 hxN hy0 hyN,
      (T.subnodeX k i s, T.subnodeY k j t), ?_, ?_⟩
    · rw [mem_unitSquareOpen_iff]
      have hkr : (0 : ℝ) < k := Nat.cast_pos.mpr hk
      have hs1 : (s : ℝ) / (k : ℝ) < 1 := (div_lt_one hkr).mpr (Nat.cast_lt.mpr hs)
      have ht1 : (t : ℝ) / (k : ℝ) < 1 := (div_lt_one hkr).mpr (Nat.cast_lt.mpr ht)
      have hx_pos : 0 < T.hx i := hT.hx_pos hi
      have hy_pos : 0 < T.hy j := hT.hy_pos hj
      have hx1 : T.x (i + 1) ≤ 1 := (hT.x_mem_Icc hi).2
      have hy1 : T.y (j + 1) ≤ 1 := (hT.y_mem_Icc hj).2
      have hpx_lo : 0 < T.subnodeX k i s := by
        rw [subnodeX_def]
        rcases Nat.eq_zero_or_pos i with rfl | hipos
        · have hspos : 0 < s := Nat.pos_of_ne_zero (fun h ↦ hx0 ⟨rfl, h⟩)
          have hq : 0 < (s : ℝ) / (k : ℝ) := div_pos (Nat.cast_pos.mpr hspos) hkr
          linarith [hT.2.2.2.1, mul_pos hq hx_pos]
        · have hx0' : 0 < T.x i := hT.2.2.2.1 ▸ hT.x_lt_x hipos hi.le
          have hq0 : 0 ≤ (s : ℝ) / (k : ℝ) := div_nonneg (Nat.cast_nonneg s) hkr.le
          linarith [mul_nonneg hq0 hx_pos.le]
      have hpy_lo : 0 < T.subnodeY k j t := by
        rw [subnodeY_def]
        rcases Nat.eq_zero_or_pos j with rfl | hjpos
        · have htpos : 0 < t := Nat.pos_of_ne_zero (fun h ↦ hy0 ⟨rfl, h⟩)
          have hq : 0 < (t : ℝ) / (k : ℝ) := div_pos (Nat.cast_pos.mpr htpos) hkr
          linarith [hT.2.2.2.2.2.1, mul_pos hq hy_pos]
        · have hy0' : 0 < T.y j := hT.2.2.2.2.2.1 ▸ hT.y_lt_y hjpos hj.le
          have hq0 : 0 ≤ (t : ℝ) / (k : ℝ) := div_nonneg (Nat.cast_nonneg t) hkr.le
          linarith [mul_nonneg hq0 hy_pos.le]
      have hpx_hi : T.subnodeX k i s < 1 := by
        rw [subnodeX_def]
        have hlt_x : T.x i + ((s : ℝ) / (k : ℝ)) * T.hx i < T.x (i + 1) := by
          have := mul_lt_of_lt_one_left hx_pos hs1
          rw [hx_def] at *; linarith
        exact hlt_x.trans_le hx1
      have hpy_hi : T.subnodeY k j t < 1 := by
        rw [subnodeY_def]
        have hlt_y : T.y j + ((t : ℝ) / (k : ℝ)) * T.hy j < T.y (j + 1) := by
          have := mul_lt_of_lt_one_left hy_pos ht1
          rw [hy_def] at *; linarith
        exact hlt_y.trans_le hy1
      exact ⟨hpx_lo, hpx_hi, hpy_lo, hpy_hi⟩
    · rw [hat2D_def, hatX_def, hatY_def, hat1D_eq_core_of_mem_nodeFinset hix,
        hat1D_eq_core_of_mem_nodeFinset hjy, subnodeX_def, subnodeY_def, hx_def, hy_def]
      rw [hat1DCore_eval_subnode hT.pos hk hT.2.1 hix hix,
        hat1DCore_eval_subnode hT.pos hk hT.2.2.1 hjy hjy]
      norm_num
  rcases hdim with hN2 | hk2
  · exact hmem_of (i := 1) (s := 0) (j := 1) (t := 0) (by omega) hk (by omega) hk
      (by simp) (by simp)
  · exact hmem_of (i := 0) (s := 1) (j := 0) (t := 1) hT.pos (by omega) hT.pos (by omega)
      (by simp) (by simp)

end TensorMesh

end FiniteElement.AnisotropicLagrange
