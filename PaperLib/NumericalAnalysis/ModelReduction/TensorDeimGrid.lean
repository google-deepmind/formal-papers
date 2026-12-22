module

public import PaperLib.NumericalAnalysis.ModelReduction.DeterministicDeim
public import PaperLib.NumericalAnalysis.ModelReduction.TensorDeim

/-!
# Greedy TEIM Index Selection and Rectangular-Grid Equivalence

Greedy two-dimensional Tensor Empirical Interpolation Method (TEIM) index selection on real
matrices and its equivalence with the Cartesian product of deterministic 1D DEIM index sequences:

1. **Greedy TEIM residual and prefix selection**:
   `Matrix.teimStepGram`, `Matrix.teimStepGram_apply`, `Matrix.teimResidual`,
   `Matrix.teimGreedyStep`, `Matrix.teimIndicesPrefix`, `Matrix.teimIndicesPrefix_zero`,
   `Matrix.teimIndices`, `Matrix.teimIndicesSeq`.
2. **Rectangular-grid theorem**:
   whenever `U : Matrix (Fin n₁) (Fin m₁) ℝ` and `V : Matrix (Fin n₂) (Fin m₂) ℝ` have linearly
   independent columns, the greedy TEIM point sequence `Matrix.teimIndices U V (k, l)` equals
   `(deimFirstIndices U k, deimFirstIndices V l)` (`Matrix.teimIndicesPrefix_eq`,
   `Matrix.teimIndices_eq_prod`, `Matrix.teimIndices_fst_eq`, `Matrix.teimIndices_snd_eq`).

## Main declarations

* `Matrix.teimStepGram`, `Matrix.teimStepGram_apply`, `Matrix.teimResidual`,
  `Matrix.teimGreedyStep`, `Matrix.teimIndicesPrefix`, `Matrix.teimIndicesPrefix_zero`,
  `Matrix.teimIndices`, `Matrix.teimIndicesSeq`, `Matrix.teimIndices_def`,
  `Matrix.teimIndicesSeq_def`.
* `Matrix.teimIndicesPrefix_eq`, `Matrix.teimIndices_eq_prod`, `Matrix.teimIndices_fst_eq`,
  `Matrix.teimIndices_snd_eq`.

## References

* Brij Nandan Tripathi, Hanumant Singh Shekhawat, Seip Weiland, *Tensor-based empirical
  interpolation method and its application in model reduction*, arXiv:2410.21770 (2024) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Matrix

namespace Matrix

section TeimGridDefinitions

/-- Prefix Gram matrix `(P₁ᵀ U₁) ⊙ (P₂ᵀ U₂)` at step `s ≤ m₁ * m₂` of the TEIM algorithm. -/
def teimStepGram {n₁ n₂ m₁ m₂ s : ℕ}
    (U : Matrix (Fin n₁) (Fin m₁) ℝ) (V : Matrix (Fin n₂) (Fin m₂) ℝ)
    (pts : Fin s → Fin n₁ × Fin n₂) (hs : s ≤ m₁ * m₂) : Matrix (Fin s) (Fin s) ℝ :=
  Matrix.of fun a b ↦
    have hm₂ : 0 < m₂ := Nat.pos_of_ne_zero fun h ↦ by
      rw [h, mul_zero] at hs
      exact absurd (lt_of_lt_of_le b.isLt hs) (Nat.not_lt_zero _)
    let kb : Fin m₁ :=
        ⟨b.val / m₂, Nat.div_lt_of_lt_mul (mul_comm m₁ m₂ ▸ lt_of_lt_of_le b.isLt hs)⟩
    let lb : Fin m₂ := ⟨b.val % m₂, Nat.mod_lt b.val hm₂⟩
    U (pts a).1 kb * V (pts a).2 lb

/-- Entrywise evaluation of `Matrix.teimStepGram`. -/
@[simp]
theorem teimStepGram_apply {n₁ n₂ m₁ m₂ s : ℕ}
    (U : Matrix (Fin n₁) (Fin m₁) ℝ) (V : Matrix (Fin n₂) (Fin m₂) ℝ)
    (pts : Fin s → Fin n₁ × Fin n₂) (hs : s ≤ m₁ * m₂) (a b : Fin s) :
    have hm₂ : 0 < m₂ := Nat.pos_of_ne_zero fun h ↦ by
      rw [h, mul_zero] at hs
      exact absurd (lt_of_lt_of_le b.isLt hs) (Nat.not_lt_zero _)
    teimStepGram U V pts hs a b =
      U (pts a).1 ⟨b.val / m₂, Nat.div_lt_of_lt_mul (mul_comm m₁ m₂ ▸ lt_of_lt_of_le b.isLt hs)⟩ *
      V (pts a).2 ⟨b.val % m₂, Nat.mod_lt b.val hm₂⟩ := by rfl

/-- TEIM residual matrix `R_s` at step `s` (`hs : s + 1 ≤ m₁ * m₂`). -/
noncomputable def teimResidual {n₁ n₂ m₁ m₂ s : ℕ}
    (U : Matrix (Fin n₁) (Fin m₁) ℝ) (V : Matrix (Fin n₂) (Fin m₂) ℝ)
    (pts : Fin s → Fin n₁ × Fin n₂) (hs : s + 1 ≤ m₁ * m₂) :
    Matrix (Fin n₁) (Fin n₂) ℝ :=
  have hm₂ : 0 < m₂ := Nat.pos_of_ne_zero fun h ↦ by simp [h] at hs
  let k : Fin m₁ := ⟨s / m₂, Nat.div_lt_of_lt_mul (mul_comm m₁ m₂ ▸ hs)⟩
  let l : Fin m₂ := ⟨s % m₂, Nat.mod_lt s hm₂⟩
  let B := teimStepGram U V pts (Nat.le_of_succ_le hs)
  let rhs : Fin s → ℝ := fun a ↦ U (pts a).1 k * V (pts a).2 l
  let c : Fin s → ℝ := B⁻¹ *ᵥ rhs
  vecMulVec (fun i ↦ U i k) (fun j ↦ V j l) -
    ∑ b : Fin s,
      let kb : Fin m₁ := ⟨b.val / m₂, Nat.div_lt_of_lt_mul (mul_comm m₁ m₂ ▸ lt_trans b.isLt hs)⟩
      let lb : Fin m₂ := ⟨b.val % m₂, Nat.mod_lt b.val hm₂⟩
      c b • vecMulVec (fun i ↦ U i kb) (fun j ↦ V j lb)

/-- One greedy step of the TEIM algorithm appending `deimFirstArgmaxMat (teimResidual U V pts hs)`.
-/
noncomputable def teimGreedyStep {n₁ n₂ m₁ m₂ s : ℕ} [NeZero n₁] [NeZero n₂]
    (U : Matrix (Fin n₁) (Fin m₁) ℝ) (V : Matrix (Fin n₂) (Fin m₂) ℝ)
    (pts : Fin s → Fin n₁ × Fin n₂) (hs : s + 1 ≤ m₁ * m₂) :
    Fin (s + 1) → Fin n₁ × Fin n₂ :=
  Fin.snoc pts (deimFirstArgmaxMat (teimResidual U V pts hs))

/-- Prefix of the first `s ≤ m₁ * m₂` TEIM interpolation points. -/
noncomputable def teimIndicesPrefix {n₁ n₂ m₁ m₂ : ℕ} [NeZero n₁] [NeZero n₂]
    (U : Matrix (Fin n₁) (Fin m₁) ℝ) (V : Matrix (Fin n₂) (Fin m₂) ℝ) :
    (s : ℕ) → s ≤ m₁ * m₂ → (Fin s → Fin n₁ × Fin n₂)
  | 0, _ => Fin.elim0
  | s + 1, hs => teimGreedyStep U V (teimIndicesPrefix U V s (Nat.le_of_succ_le hs)) hs

@[simp]
theorem teimIndicesPrefix_zero {n₁ n₂ m₁ m₂ : ℕ} [NeZero n₁] [NeZero n₂]
    (U : Matrix (Fin n₁) (Fin m₁) ℝ) (V : Matrix (Fin n₂) (Fin m₂) ℝ) (h0 : 0 ≤ m₁ * m₂) :
    teimIndicesPrefix U V 0 h0 = Fin.elim0 := by rfl

/-- Complete grid-indexed sequence of TEIM interpolation points
`teimIndices U V : Fin m₁ × Fin m₂ → Fin n₁ × Fin n₂`. -/
noncomputable def teimIndices {n₁ n₂ m₁ m₂ : ℕ} [NeZero n₁] [NeZero n₂]
    (U : Matrix (Fin n₁) (Fin m₁) ℝ) (V : Matrix (Fin n₂) (Fin m₂) ℝ) :
    Fin m₁ × Fin m₂ → Fin n₁ × Fin n₂ :=
  teimIndicesPrefix U V (m₁ * m₂) le_rfl ∘ finProdFinEquiv

/-- Linear sequence of `m₁ * m₂` TEIM interpolation points
`teimIndicesSeq U V : Fin (m₁ * m₂) → Fin n₁ × Fin n₂`. -/
noncomputable def teimIndicesSeq {n₁ n₂ m₁ m₂ : ℕ} [NeZero n₁] [NeZero n₂]
    (U : Matrix (Fin n₁) (Fin m₁) ℝ) (V : Matrix (Fin n₂) (Fin m₂) ℝ) :
    Fin (m₁ * m₂) → Fin n₁ × Fin n₂ :=
  teimIndicesPrefix U V (m₁ * m₂) le_rfl

/-- Definitional expansion of `Matrix.teimIndices`. -/
theorem teimIndices_def {n₁ n₂ m₁ m₂ : ℕ} [NeZero n₁] [NeZero n₂]
    (U : Matrix (Fin n₁) (Fin m₁) ℝ) (V : Matrix (Fin n₂) (Fin m₂) ℝ) :
    teimIndices U V = teimIndicesPrefix U V (m₁ * m₂) le_rfl ∘ finProdFinEquiv := by rfl

/-- Definitional expansion of `Matrix.teimIndicesSeq`. -/
theorem teimIndicesSeq_def {n₁ n₂ m₁ m₂ : ℕ} [NeZero n₁] [NeZero n₂]
    (U : Matrix (Fin n₁) (Fin m₁) ℝ) (V : Matrix (Fin n₂) (Fin m₂) ℝ) :
    teimIndicesSeq U V = teimIndicesPrefix U V (m₁ * m₂) le_rfl := by rfl

end TeimGridDefinitions

section TeimGridProofs

private lemma mulVec_eq_zero_of_isUnit_det {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℝ} (hM : IsUnit M) {v : n → ℝ} (hv : M *ᵥ v = 0) : v = 0 := by
  calc v = 1 *ᵥ v := (one_mulVec v).symm
    _ = (M⁻¹ * M) *ᵥ v := by
        rw [Matrix.nonsing_inv_mul M ((Matrix.isUnit_iff_isUnit_det M).mp hM)]
    _ = M⁻¹ *ᵥ (M *ᵥ v) := (mulVec_mulVec _ _ _).symm
    _ = 0 := by rw [hv, mulVec_zero]

private lemma sum_univ_castLE {a b : ℕ} (h : a ≤ b) (f : Fin b → ℝ) :
    (∑ i : Fin a, f (i.castLE h)) = ∑ i : Fin b, if i.val < a then f i else 0 := by
  symm
  have heq : (∑ i : Fin b, if i.val < a then f i else 0) =
      ∑ i : Fin (a + (b - a)), if i.val < a then f (i.cast (Nat.add_sub_of_le h)) else 0 := by
    refine Fintype.sum_equiv (finCongr (Nat.add_sub_of_le h).symm) _ _ fun i ↦ ?_
    simp
  rw [heq, Fin.sum_trunc]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Fin.val_castAdd, i.isLt, ↓reduceIte]
    rfl
  · intro j
    simp

private def teimCandCoeff {m₂ s : ℕ}
    (α : Fin (s / m₂) → ℝ) (β : Fin (s % m₂) → ℝ) (b : Fin s) : ℝ :=
  if hkb : b.val / m₂ < s / m₂ then
    if b.val % m₂ = s % m₂ then α ⟨b.val / m₂, hkb⟩
    else if hlb_lt : b.val % m₂ < s % m₂ then -(α ⟨b.val / m₂, hkb⟩ * β ⟨b.val % m₂, hlb_lt⟩)
    else 0
  else if hlb_lt : b.val % m₂ < s % m₂ then β ⟨b.val % m₂, hlb_lt⟩ else 0

private lemma teimResidual_cand_sum_eq {n₁ n₂ m₁ m₂ s : ℕ}
    (U : Matrix (Fin n₁) (Fin m₁) ℝ) (V : Matrix (Fin n₂) (Fin m₂) ℝ)
    (hs : s + 1 ≤ m₁ * m₂) (α : Fin (s / m₂) → ℝ) (β : Fin (s % m₂) → ℝ)
    (i : Fin n₁) (j : Fin n₂) :
    let hm₂ : 0 < m₂ := Nat.pos_of_ne_zero fun h ↦ by simp [h] at hs
    let k : Fin m₁ := ⟨s / m₂, Nat.div_lt_of_lt_mul (mul_comm m₁ m₂ ▸ hs)⟩
    let l : Fin m₂ := ⟨s % m₂, Nat.mod_lt s hm₂⟩
    let c₀ : Fin s → ℝ := teimCandCoeff α β
    (∑ b : Fin s, c₀ b *
      (U i ⟨b.val / m₂, Nat.div_lt_of_lt_mul (mul_comm m₁ m₂ ▸ lt_trans b.isLt hs)⟩ *
       V j ⟨b.val % m₂, Nat.mod_lt b.val hm₂⟩)) =
    (∑ kb : Fin k.val, α kb * (U i (kb.castLE k.isLt.le) * V j l)) -
    (∑ kb : Fin k.val, ∑ lb : Fin l.val,
      (α kb * β lb) * (U i (kb.castLE k.isLt.le) * V j (lb.castLE l.isLt.le))) +
    (∑ lb : Fin l.val, β lb * (U i k * V j (lb.castLE l.isLt.le))) := by
  intro hm₂ k l c₀
  have hs_eq : s = k.val * m₂ + l.val := by rw [mul_comm, Nat.div_add_mod]
  let e : Fin s ≃ (Fin k.val × Fin m₂) ⊕ Fin l.val :=
    { toFun := fun b ↦
        if hkb : b.val < k.val * m₂ then
          Sum.inl (⟨b.val / m₂, Nat.div_lt_of_lt_mul (mul_comm k.val m₂ ▸ hkb)⟩,
            ⟨b.val % m₂, Nat.mod_lt b.val hm₂⟩)
        else
          Sum.inr ⟨b.val - k.val * m₂, by omega⟩
      invFun := fun
        | Sum.inl (kb, lb) => ⟨kb.val * m₂ + lb.val, by
            have h1 : (kb.val + 1) * m₂ ≤ k.val * m₂ := Nat.mul_le_mul_right m₂ kb.isLt
            rw [Nat.add_mul, Nat.one_mul] at h1
            omega⟩
        | Sum.inr lb => ⟨k.val * m₂ + lb.val, by omega⟩
      left_inv := fun b ↦ by
        by_cases hkb : b.val < k.val * m₂
        · ext; simp only [hkb, ↓reduceDIte, Fin.val_mk]; rw [mul_comm, Nat.div_add_mod]
        · ext; simp only [hkb, ↓reduceDIte, Fin.val_mk]; omega
      right_inv := fun
        | Sum.inl (kb, lb) => by
            have h1 : (kb.val + 1) * m₂ ≤ k.val * m₂ := Nat.mul_le_mul_right m₂ kb.isLt
            rw [Nat.add_mul, Nat.one_mul] at h1
            have hkb : kb.val * m₂ + lb.val < k.val * m₂ := by omega
            have hdiv : (kb.val * m₂ + lb.val) / m₂ = kb.val := by
              rw [Nat.mul_comm kb.val m₂, Nat.mul_add_div hm₂,
                Nat.div_eq_of_lt lb.isLt, Nat.add_zero]
            have hmod : (kb.val * m₂ + lb.val) % m₂ = lb.val := by
              rw [Nat.mul_comm kb.val m₂, Nat.mul_add_mod, Nat.mod_eq_of_lt lb.isLt]
            simp [hkb, hdiv, hmod]
        | Sum.inr lb => by
            have hnot : ¬ (k.val * m₂ + lb.val < k.val * m₂) := by omega
            simp [hnot] }
  let g : (Fin k.val × Fin m₂) ⊕ Fin l.val → ℝ
    | Sum.inl (kb, lb) =>
        (if lb.val = l.val then α kb
          else if hlt : lb.val < l.val then -(α kb * β ⟨lb.val, hlt⟩) else 0) *
          (U i (kb.castLE k.isLt.le) * V j lb)
    | Sum.inr lb => β lb * (U i k * V j (lb.castLE l.isLt.le))
  have heq : (∑ b : Fin s, c₀ b *
      (U i ⟨b.val / m₂, Nat.div_lt_of_lt_mul (mul_comm m₁ m₂ ▸ lt_trans b.isLt hs)⟩ *
       V j ⟨b.val % m₂, Nat.mod_lt b.val hm₂⟩)) = ∑ x, g x := by
    refine Fintype.sum_equiv e _ g fun b ↦ ?_
    by_cases hkb : b.val < k.val * m₂
    · have hdiv : b.val / m₂ < k.val := Nat.div_lt_of_lt_mul (mul_comm k.val m₂ ▸ hkb)
      have he_val : e b = Sum.inl (⟨b.val / m₂, hdiv⟩, ⟨b.val % m₂, Nat.mod_lt b.val hm₂⟩) := by
        simp [e, hkb]
      have hc_val : c₀ b =
          if b.val % m₂ = l.val then α ⟨b.val / m₂, hdiv⟩
          else if hlb_lt : b.val % m₂ < l.val then
            -(α ⟨b.val / m₂, hdiv⟩ * β ⟨b.val % m₂, hlb_lt⟩)
          else 0 := by
        have hdiv' : b.val / m₂ < s / m₂ := hdiv
        dsimp only [c₀, teimCandCoeff]
        simp only [hdiv', ↓reduceDIte]
        rfl
      rw [he_val, hc_val]
      rfl
    · have hkeq : b.val / m₂ = k.val := by
        have hb_lt : b.val < (k.val + 1) * m₂ := by
          rw [Nat.add_mul, Nat.one_mul]
          exact lt_of_lt_of_le (hs_eq ▸ b.isLt) (Nat.add_le_add_left l.isLt.le _)
        have hle : b.val / m₂ ≤ k.val :=
          Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul (mul_comm (k.val + 1) m₂ ▸ hb_lt))
        have hge : k.val ≤ b.val / m₂ := (Nat.le_div_iff_mul_le hm₂).mpr (Nat.le_of_not_lt hkb)
        omega
      have hdiv : (b.val / m₂) * m₂ + b.val % m₂ = b.val := by rw [mul_comm, Nat.div_add_mod]
      have hmod : b.val % m₂ = b.val - k.val * m₂ := by rw [hkeq] at hdiv; omega
      have hlt_l : b.val % m₂ < l.val := by
        have hb' : b.val < k.val * m₂ + l.val := hs_eq ▸ b.isLt
        omega
      have hnotdiv : ¬ (b.val / m₂ < k.val) := by omega
      have he_val : e b = Sum.inr ⟨b.val - k.val * m₂, by omega⟩ := by simp [e, hkb]
      have hc_val : c₀ b = β ⟨b.val % m₂, hlt_l⟩ := by
        have hnotdiv' : ¬ (b.val / m₂ < s / m₂) := hnotdiv
        have hlt_l' : b.val % m₂ < s % m₂ := hlt_l
        dsimp only [c₀, teimCandCoeff]
        simp only [hnotdiv', ↓reduceDIte, hlt_l']
      have hU : (⟨b.val / m₂,
          Nat.div_lt_of_lt_mul (mul_comm m₁ m₂ ▸ lt_trans b.isLt hs)⟩ : Fin m₁) = k :=
        Fin.ext hkeq
      have hV : (⟨b.val % m₂, Nat.mod_lt b.val hm₂⟩ : Fin m₂) =
          (⟨b.val - k.val * m₂, by omega⟩ : Fin l.val).castLE l.isLt.le :=
        Fin.ext hmod
      rw [he_val, hc_val, hU, hV]
      simp only [g]
      congr 2
      exact Fin.ext hmod
  rw [heq, Fintype.sum_sum_type, Fintype.sum_prod_type]
  let β₀ : ℕ → ℝ := fun m ↦ if hm : m < l.val then β ⟨m, hm⟩ else 0
  have hfirst : (∑ kb : Fin k.val, ∑ lb : Fin m₂, g (Sum.inl (kb, lb))) =
      (∑ kb : Fin k.val, α kb * (U i (kb.castLE k.isLt.le) * V j l)) -
      (∑ kb : Fin k.val, ∑ lb : Fin l.val,
        (α kb * β lb) * (U i (kb.castLE k.isLt.le) * V j (lb.castLE l.isLt.le))) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun kb _ ↦ ?_
    have hsub : ∀ lb : Fin m₂, g (Sum.inl (kb, lb)) =
        (if lb = l then α kb * (U i (kb.castLE k.isLt.le) * V j lb) else 0) -
        (if lb.val < l.val then α kb * β₀ lb.val * (U i
            (kb.castLE k.isLt.le) * V j lb) else 0) := by
      intro lb
      by_cases hle : lb = l
      · subst hle; simp [g]
      · have hne : lb.val ≠ l.val := fun h ↦ hle (Fin.ext h)
        by_cases hlt : lb.val < l.val
        · have hlt' : lb < l := hlt
          simp [g, hle, hne, hlt, hlt', β₀]
        · have hlt' : ¬ lb < l := hlt
          simp [g, hle, hne, hlt, hlt']
    rw [Finset.sum_congr rfl fun lb _ ↦ hsub lb, Finset.sum_sub_distrib]
    have hfst : (∑ lb : Fin m₂,
        if lb = l then α kb * (U i (kb.castLE k.isLt.le) * V j lb) else 0) =
        α kb * (U i (kb.castLE k.isLt.le) * V j l) := by
      simp
    rw [hfst]
    congr 1
    rw [← sum_univ_castLE l.isLt.le
      (fun lb : Fin m₂ ↦ α kb * β₀ lb.val * (U i (kb.castLE k.isLt.le) * V j lb))]
    refine Finset.sum_congr rfl fun lb _ ↦ ?_
    simp [β₀, lb.isLt]
  rw [hfirst]

private lemma teimResidual_cand_eq_vecMulVec {n₁ n₂ m₁ m₂ s : ℕ}
    (U : Matrix (Fin n₁) (Fin m₁) ℝ) (V : Matrix (Fin n₂) (Fin m₂) ℝ)
    (hs : s + 1 ≤ m₁ * m₂) (α : Fin (s / m₂) → ℝ) (β : Fin (s % m₂) → ℝ) :
    let hm₂ : 0 < m₂ := Nat.pos_of_ne_zero fun h ↦ by simp [h] at hs
    let k : Fin m₁ := ⟨s / m₂, Nat.div_lt_of_lt_mul (mul_comm m₁ m₂ ▸ hs)⟩
    let l : Fin m₂ := ⟨s % m₂, Nat.mod_lt s hm₂⟩
    let r₁ : Fin n₁ → ℝ :=
      (fun i ↦ U i k) - ∑ kb : Fin k.val, α kb • (fun i ↦ U i (kb.castLE k.isLt.le))
    let r₂ : Fin n₂ → ℝ :=
      (fun j ↦ V j l) - ∑ lb : Fin l.val, β lb • (fun j ↦ V j (lb.castLE l.isLt.le))
    let c₀ : Fin s → ℝ := teimCandCoeff α β
    vecMulVec (fun i ↦ U i k) (fun j ↦ V j l) -
      (∑ b : Fin s,
        let kb : Fin m₁ :=
          ⟨b.val / m₂, Nat.div_lt_of_lt_mul (mul_comm m₁ m₂ ▸ lt_trans b.isLt hs)⟩
        let lb : Fin m₂ := ⟨b.val % m₂, Nat.mod_lt b.val hm₂⟩
        c₀ b • vecMulVec (fun i ↦ U i kb) (fun j ↦ V j lb)) =
    vecMulVec r₁ r₂ := by
  intro hm₂ k l r₁ r₂ c₀
  ext i j
  simp only [Matrix.sub_apply, vecMulVec_apply]
  have hsum_mat :
      (∑ b : Fin s,
        let kb : Fin m₁ :=
          ⟨b.val / m₂, Nat.div_lt_of_lt_mul (mul_comm m₁ m₂ ▸ lt_trans b.isLt hs)⟩
        let lb : Fin m₂ := ⟨b.val % m₂, Nat.mod_lt b.val hm₂⟩
        c₀ b • vecMulVec (fun i ↦ U i kb) (fun j ↦ V j lb)) i j =
      ∑ b : Fin s, c₀ b *
        (U i ⟨b.val / m₂, Nat.div_lt_of_lt_mul (mul_comm m₁ m₂ ▸ lt_trans b.isLt hs)⟩ *
         V j ⟨b.val % m₂, Nat.mod_lt b.val hm₂⟩) := by
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, vecMulVec_apply]
  rw [hsum_mat, teimResidual_cand_sum_eq U V hs α β i j]
  have s1 : (∑ kb : Fin k.val, α kb * (U i (kb.castLE k.isLt.le) * V j l)) =
      (∑ kb : Fin k.val, α kb * U i (kb.castLE k.isLt.le)) * V j l := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun _ _ ↦ by ring
  have s2 : (∑ kb : Fin k.val, ∑ lb : Fin l.val,
      (α kb * β lb) * (U i (kb.castLE k.isLt.le) * V j (lb.castLE l.isLt.le))) =
      (∑ kb : Fin k.val, α kb * U i (kb.castLE k.isLt.le)) *
        (∑ lb : Fin l.val, β lb * V j (lb.castLE l.isLt.le)) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun kb _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun lb _ ↦ by ring
  have s3 : (∑ lb : Fin l.val, β lb * (U i k * V j (lb.castLE l.isLt.le))) =
      U i k * (∑ lb : Fin l.val, β lb * V j (lb.castLE l.isLt.le)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [s1, s2, s3]
  simp only [r₁, r₂, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  ring

private lemma teimStepGram_sum_prod_eq {n₁ n₂ m₁ m₂ s : ℕ}
    (U : Matrix (Fin n₁) (Fin m₁) ℝ) (V : Matrix (Fin n₂) (Fin m₂) ℝ)
    (pts : Fin s → Fin n₁ × Fin n₂) (hs : s + 1 ≤ m₁ * m₂) (w : Fin s → ℝ) (a : Fin s) :
    have hm₂ : 0 < m₂ := Nat.pos_of_ne_zero fun h ↦ by simp [h] at hs
    let W : Fin m₁ → Fin m₂ → ℝ := fun kb lb ↦
      if hkb : kb.val * m₂ + lb.val < s then w ⟨kb.val * m₂ + lb.val, hkb⟩ else 0
    (∑ kb : Fin m₁, ∑ lb : Fin m₂, W kb lb * (U (pts a).1 kb * V (pts a).2 lb)) =
      ∑ b : Fin s, w b *
        (U (pts a).1 ⟨b.val / m₂, Nat.div_lt_of_lt_mul (mul_comm m₁ m₂ ▸ lt_trans b.isLt hs)⟩ *
         V (pts a).2 ⟨b.val % m₂, Nat.mod_lt b.val hm₂⟩) := by
  intro hm₂ W
  have hs_le : s ≤ m₁ * m₂ := Nat.le_of_succ_le hs
  have h1 : (∑ x : Fin (m₁ * m₂),
      if hx : x.val < s then
        w ⟨x.val, hx⟩ *
          (U (pts a).1 ⟨x.val / m₂, Nat.div_lt_of_lt_mul (mul_comm m₁ m₂ ▸ x.isLt)⟩ *
           V (pts a).2 ⟨x.val % m₂, Nat.mod_lt x.val hm₂⟩)
      else 0) =
      ∑ b : Fin s, w b *
        (U (pts a).1 ⟨b.val / m₂, Nat.div_lt_of_lt_mul (mul_comm m₁ m₂ ▸ lt_trans b.isLt hs)⟩ *
         V (pts a).2 ⟨b.val % m₂, Nat.mod_lt b.val hm₂⟩) := by
    have heq : (∑ x : Fin (m₁ * m₂),
        if hx : x.val < s then
          w ⟨x.val, hx⟩ *
            (U (pts a).1 ⟨x.val / m₂, Nat.div_lt_of_lt_mul (mul_comm m₁ m₂ ▸ x.isLt)⟩ *
             V (pts a).2 ⟨x.val % m₂, Nat.mod_lt x.val hm₂⟩)
        else 0) =
        ∑ x : Fin (s + (m₁ * m₂ - s)),
          if hx : x.val < s then
            w ⟨x.val, hx⟩ *
              (U (pts a).1 ⟨x.val / m₂,
                Nat.div_lt_of_lt_mul (mul_comm m₁ m₂ ▸ lt_of_lt_of_le hx hs_le)⟩ *
               V (pts a).2 ⟨x.val % m₂, Nat.mod_lt x.val hm₂⟩)
          else 0 := by
      refine Fintype.sum_equiv (finCongr (Nat.add_sub_of_le hs_le).symm) _ _ fun x ↦ ?_
      simp
    rw [heq, Fin.sum_trunc]
    · refine Finset.sum_congr rfl fun b _ ↦ ?_
      simp only [Fin.val_castAdd, b.isLt, ↓reduceDIte]
    · intro j
      simp
  have h2 : (∑ kb : Fin m₁, ∑ lb : Fin m₂,
      W kb lb * (U (pts a).1 kb * V (pts a).2 lb)) =
      ∑ x : Fin (m₁ * m₂),
        if hx : x.val < s then
          w ⟨x.val, hx⟩ *
            (U (pts a).1 ⟨x.val / m₂, Nat.div_lt_of_lt_mul (mul_comm m₁ m₂ ▸ x.isLt)⟩ *
             V (pts a).2 ⟨x.val % m₂, Nat.mod_lt x.val hm₂⟩)
        else 0 := by
    let f : Fin m₁ × Fin m₂ → ℝ :=
      fun p ↦ W p.1 p.2 * (U (pts a).1 p.1 * V (pts a).2 p.2)
    change (∑ kb : Fin m₁, ∑ lb : Fin m₂, f (kb, lb)) = _
    rw [← Fintype.sum_prod_type f]
    refine Fintype.sum_equiv finProdFinEquiv _ _ fun ⟨kb, lb⟩ ↦ ?_
    have hval : (finProdFinEquiv (kb, lb)).val = kb.val * m₂ + lb.val := by
      simp [finProdFinEquiv, Nat.mul_comm, Nat.add_comm]
    have hdiv : (kb.val * m₂ + lb.val) / m₂ = kb.val := by
      rw [Nat.mul_comm kb.val m₂, Nat.mul_add_div hm₂, Nat.div_eq_of_lt lb.isLt, Nat.add_zero]
    have hmod : (kb.val * m₂ + lb.val) % m₂ = lb.val := by
      rw [Nat.mul_comm kb.val m₂, Nat.mul_add_mod, Nat.mod_eq_of_lt lb.isLt]
    simp only [f, hval]
    by_cases hkb : kb.val * m₂ + lb.val < s
    · have hlt_m : kb.val * m₂ + lb.val < m₁ * m₂ := by
        rw [← hval]
        exact (finProdFinEquiv (kb, lb)).isLt
      have hkb' :
          (⟨(kb.val * m₂ + lb.val) / m₂,
            Nat.div_lt_of_lt_mul (mul_comm m₁ m₂ ▸ hlt_m)⟩ : Fin m₁) = kb :=
        Fin.ext hdiv
      have hlb' :
          (⟨(kb.val * m₂ + lb.val) % m₂, Nat.mod_lt _ hm₂⟩ : Fin m₂) = lb :=
        Fin.ext hmod
      simp only [W, hkb, ↓reduceDIte, hkb', hlb']
    · simp only [W, hkb, ↓reduceDIte, zero_mul]
  exact h2.trans h1

private noncomputable def teimGridPoints {n₁ n₂ m₁ m₂ s : ℕ} [NeZero n₁] [NeZero n₂]
    (U : Matrix (Fin n₁) (Fin m₁) ℝ) (V : Matrix (Fin n₂) (Fin m₂) ℝ)
    (hs : s + 1 ≤ m₁ * m₂) (a : Fin s) : Fin n₁ × Fin n₂ :=
  have hm₂ : 0 < m₂ := Nat.pos_of_ne_zero fun h ↦ by simp [h] at hs
  (deimFirstIndices U
    ⟨a.val / m₂, Nat.div_lt_of_lt_mul (mul_comm m₁ m₂ ▸ lt_trans a.isLt hs)⟩,
   deimFirstIndices V ⟨a.val % m₂, Nat.mod_lt a.val hm₂⟩)

private lemma teimStepGram_ker_ge_l {n₁ n₂ m₁ m₂ s : ℕ} [NeZero n₁] [NeZero n₂]
    (U : Matrix (Fin n₁) (Fin m₁) ℝ) (V : Matrix (Fin n₂) (Fin m₂) ℝ)
    (hs : s + 1 ≤ m₁ * m₂)
    (hInv1 : ∀ (k : ℕ) (hk : k ≤ m₁),
      IsUnit ((deimSelectionMatrix (deimFirstIndicesPrefix U k hk))ᵀ * deimPrefixMatrix U k hk))
    (hInv2 : ∀ (l : ℕ) (hl : l ≤ m₂),
      IsUnit ((deimSelectionMatrix (deimFirstIndicesPrefix V l hl))ᵀ * deimPrefixMatrix V l hl))
    (W : Fin m₁ → Fin m₂ → ℝ)
    (hW_sum : ∀ a : Fin s, (∑ kb : Fin m₁, ∑ lb : Fin m₂,
      W kb lb * (U (teimGridPoints U V hs a).1 kb * V (teimGridPoints U V hs a).2 lb)) = 0)
    (hW_ge_k : ∀ (kb : Fin m₁) (lb : Fin m₂), s / m₂ < kb.val → W kb lb = 0)
    (hW_eq_k_ge_l : ∀ (lb : Fin m₂), s % m₂ ≤ lb.val →
      W ⟨s / m₂, Nat.div_lt_of_lt_mul (mul_comm m₁ m₂ ▸ hs)⟩ lb = 0) :
    ∀ (kb : Fin m₁) (lb : Fin m₂), s % m₂ ≤ lb.val → W kb lb = 0 := by
  have hm₂ : 0 < m₂ := Nat.pos_of_ne_zero fun h ↦ by simp [h] at hs
  let k : Fin m₁ := ⟨s / m₂, Nat.div_lt_of_lt_mul (mul_comm m₁ m₂ ▸ hs)⟩
  let l : Fin m₂ := ⟨s % m₂, Nat.mod_lt s hm₂⟩
  have hcol_zero : ∀ (lb : Fin m₂), l.val ≤ lb.val → ∀ (ka : Fin k.val),
      (∑ kb : Fin m₁, W kb lb *
        U (deimFirstIndices U ⟨ka.val, lt_trans ka.isLt k.isLt⟩) kb) = 0 := by
    intro lb hlb ka
    let f : Fin m₂ → ℝ := fun lb' ↦
      ∑ kb : Fin m₁, W kb lb' * U (deimFirstIndices U ⟨ka.val, lt_trans ka.isLt k.isLt⟩) kb
    have hf_mul : ((deimSelectionMatrix (deimFirstIndices V))ᵀ * V) *ᵥ f = 0 := by
      ext la
      have hla : ka.val * m₂ + la.val < s := by
        have hs_eq : s = k.val * m₂ + l.val := by rw [mul_comm, Nat.div_add_mod]
        have h1 : ka.val * m₂ + la.val < ka.val * m₂ + m₂ := Nat.add_lt_add_left la.isLt _
        have h2 : ka.val * m₂ + m₂ ≤ k.val * m₂ := by
          rw [← Nat.add_one_mul]; exact Nat.mul_le_mul_right m₂ ka.isLt
        omega
      have hdiv : (ka.val * m₂ + la.val) / m₂ = ka.val := by
        rw [Nat.mul_comm ka.val m₂, Nat.mul_add_div hm₂, Nat.div_eq_of_lt la.isLt, Nat.add_zero]
      have hmod : (ka.val * m₂ + la.val) % m₂ = la.val := by
        rw [Nat.mul_comm ka.val m₂, Nat.mul_add_mod, Nat.mod_eq_of_lt la.isLt]
      have hpt1 : (teimGridPoints U V hs ⟨ka.val * m₂ + la.val, hla⟩).1 =
          deimFirstIndices U ⟨ka.val, lt_trans ka.isLt k.isLt⟩ := by
        simp [teimGridPoints, hdiv]
      have hpt2 : (teimGridPoints U V hs ⟨ka.val * m₂ + la.val, hla⟩).2 =
          deimFirstIndices V la := by
        simp [teimGridPoints, hmod]
      have ha0 := hW_sum ⟨ka.val * m₂ + la.val, hla⟩
      rw [hpt1, hpt2] at ha0
      simp only [mulVec, dotProduct, transpose_deimSelectionMatrix_mul,
        submatrix_apply, id_eq, Pi.zero_apply, f]
      rw [← ha0, Finset.sum_comm]
      refine Finset.sum_congr rfl fun lb' _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun kb _ ↦ ?_
      ring
    have hf0 : f = 0 := mulVec_eq_zero_of_isUnit_det
      (by simpa only [deimFirstIndices_def, deimPrefixMatrix_self] using hInv2 m₂ le_rfl) hf_mul
    exact congrFun hf0 lb
  intro kb lb hlb
  by_cases hkb : kb.val < k.val
  · let g : Fin k.val → ℝ := fun kb' ↦ W (kb'.castLE k.isLt.le) lb
    have hg_mul : ((deimSelectionMatrix (deimFirstIndicesPrefix U k.val k.isLt.le))ᵀ *
        deimPrefixMatrix U k.val k.isLt.le) *ᵥ g = 0 := by
      ext ka
      simp only [mulVec, dotProduct, transpose_deimSelectionMatrix_mul,
        submatrix_apply, id_eq, deimPrefixMatrix_apply, g]
      have hsum_cut :
          (∑ kb' : Fin k.val, U (deimFirstIndicesPrefix U k.val k.isLt.le ka)
            (kb'.castLE k.isLt.le) * W (kb'.castLE k.isLt.le) lb) =
          ∑ kb' : Fin m₁, W kb' lb *
            U (deimFirstIndices U ⟨ka.val, lt_trans ka.isLt k.isLt⟩) kb' := by
        rw [sum_univ_castLE k.isLt.le
          (fun kb' : Fin m₁ ↦ U (deimFirstIndicesPrefix U k.val k.isLt.le ka) kb' * W kb' lb)]
        refine Finset.sum_congr rfl fun kb' _ ↦ ?_
        split_ifs with hlt
        · have hp_eq : deimFirstIndicesPrefix U k.val k.isLt.le ka =
              deimFirstIndices U ⟨ka.val, lt_trans ka.isLt k.isLt⟩ := by
            have hcast :
                (⟨ka.val, lt_trans ka.isLt k.isLt⟩ : Fin m₁) = ka.castLE k.isLt.le := Fin.ext rfl
            rw [deimFirstIndices_def, hcast, deimFirstIndicesPrefix_castLE]
          rw [hp_eq, mul_comm]
        · have hge : k.val ≤ kb'.val := Nat.le_of_not_lt hlt
          rcases eq_or_lt_of_le hge with heq | hgt
          · have hk_eq : kb' = k := Fin.ext heq.symm
            subst hk_eq
            rw [hW_eq_k_ge_l lb hlb, zero_mul]
          · rw [hW_ge_k kb' lb hgt, zero_mul]
      rw [hsum_cut]
      exact hcol_zero lb hlb ka
    have hg0 : g = 0 := mulVec_eq_zero_of_isUnit_det (hInv1 k.val k.isLt.le) hg_mul
    exact congrFun hg0 ⟨kb.val, hkb⟩
  · have hge : k.val ≤ kb.val := Nat.le_of_not_lt hkb
    rcases eq_or_lt_of_le hge with heq | hgt
    · exact Fin.ext heq.symm ▸ hW_eq_k_ge_l lb hlb
    · exact hW_ge_k kb lb hgt

private lemma teimStepGram_ker_lt_l {n₁ n₂ m₁ m₂ s : ℕ} [NeZero n₁] [NeZero n₂]
    (U : Matrix (Fin n₁) (Fin m₁) ℝ) (V : Matrix (Fin n₂) (Fin m₂) ℝ)
    (hs : s + 1 ≤ m₁ * m₂) (hm₂ : 0 < m₂)
    (hInv1 : ∀ (k : ℕ) (hk : k ≤ m₁),
      IsUnit ((deimSelectionMatrix (deimFirstIndicesPrefix U k hk))ᵀ * deimPrefixMatrix U k hk))
    (hInv2 : ∀ (l : ℕ) (hl : l ≤ m₂),
      IsUnit ((deimSelectionMatrix (deimFirstIndicesPrefix V l hl))ᵀ * deimPrefixMatrix V l hl))
    (W : Fin m₁ → Fin m₂ → ℝ)
    (hW_sum : ∀ a : Fin s, (∑ kb : Fin m₁, ∑ lb : Fin m₂,
      W kb lb * (U (teimGridPoints U V hs a).1 kb * V (teimGridPoints U V hs a).2 lb)) = 0)
    (hW_ge_k : ∀ (kb : Fin m₁) (lb : Fin m₂), s / m₂ < kb.val → W kb lb = 0)
    (hW_ge_l : ∀ (kb : Fin m₁) (lb : Fin m₂), s % m₂ ≤ lb.val → W kb lb = 0) :
    ∀ (kb : Fin m₁) (lb : Fin (s % m₂)),
      W kb (lb.castLE (Nat.mod_lt s hm₂).le) = 0 := by
  let k : Fin m₁ := ⟨s / m₂, Nat.div_lt_of_lt_mul (mul_comm m₁ m₂ ▸ hs)⟩
  let l : Fin m₂ := ⟨s % m₂, Nat.mod_lt s hm₂⟩
  have hcol_zero : ∀ (lb : Fin l.val) (ka : Fin (k.val + 1)),
      (∑ kb : Fin m₁, W kb (lb.castLE l.isLt.le) *
        U (deimFirstIndices U ⟨ka.val, lt_of_lt_of_le ka.isLt (Nat.succ_le_of_lt k.isLt)⟩) kb) =
      0 := by
    intro lb ka
    let f : Fin l.val → ℝ := fun lb' ↦
      ∑ kb : Fin m₁, W kb (lb'.castLE l.isLt.le) *
        U (deimFirstIndices U ⟨ka.val, lt_of_lt_of_le ka.isLt (Nat.succ_le_of_lt k.isLt)⟩) kb
    have hf_mul : ((deimSelectionMatrix (deimFirstIndicesPrefix V l.val l.isLt.le))ᵀ *
        deimPrefixMatrix V l.val l.isLt.le) *ᵥ f = 0 := by
      ext la
      have hla : ka.val * m₂ + la.val < s := by
        have hs_eq : s = k.val * m₂ + l.val := by rw [mul_comm, Nat.div_add_mod]
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ ka.isLt) with hlt | heq
        · have h1 : ka.val * m₂ + la.val < ka.val * m₂ + m₂ :=
            Nat.add_lt_add_left (lt_trans la.isLt l.isLt) _
          have h2 : ka.val * m₂ + m₂ ≤ k.val * m₂ := by
            rw [← Nat.add_one_mul]; exact Nat.mul_le_mul_right m₂ hlt
          omega
        · rw [heq]; omega
      have hdiv : (ka.val * m₂ + la.val) / m₂ = ka.val := by
        have hla2 : la.val < m₂ := lt_trans la.isLt l.isLt
        rw [Nat.mul_comm ka.val m₂, Nat.mul_add_div hm₂, Nat.div_eq_of_lt hla2, Nat.add_zero]
      have hmod : (ka.val * m₂ + la.val) % m₂ = la.val := by
        have hla2 : la.val < m₂ := lt_trans la.isLt l.isLt
        rw [Nat.mul_comm ka.val m₂, Nat.mul_add_mod, Nat.mod_eq_of_lt hla2]
      have hpt1 : (teimGridPoints U V hs ⟨ka.val * m₂ + la.val, hla⟩).1 =
          deimFirstIndices U ⟨ka.val, lt_of_lt_of_le ka.isLt (Nat.succ_le_of_lt k.isLt)⟩ := by
        simp [teimGridPoints, hdiv]
      have hpt2 : (teimGridPoints U V hs ⟨ka.val * m₂ + la.val, hla⟩).2 =
          deimFirstIndicesPrefix V l.val l.isLt.le la := by
        have hcast : (⟨(ka.val * m₂ + la.val) % m₂,
            Nat.mod_lt (ka.val * m₂ + la.val) hm₂⟩ : Fin m₂) = la.castLE l.isLt.le := Fin.ext hmod
        dsimp only [teimGridPoints]
        rw [deimFirstIndices_def, hcast, deimFirstIndicesPrefix_castLE]
      have ha0 := hW_sum ⟨ka.val * m₂ + la.val, hla⟩
      rw [hpt1, hpt2] at ha0
      simp only [mulVec, dotProduct, transpose_deimSelectionMatrix_mul,
        submatrix_apply, id_eq, deimPrefixMatrix_apply, Pi.zero_apply, f]
      have hcut :
          (∑ lb' : Fin l.val,
            V (deimFirstIndicesPrefix V l.val l.isLt.le la) (lb'.castLE l.isLt.le) *
              ∑ kb : Fin m₁, W kb (lb'.castLE l.isLt.le) *
                U (deimFirstIndices U
                  ⟨ka.val, lt_of_lt_of_le ka.isLt (Nat.succ_le_of_lt k.isLt)⟩) kb) =
          ∑ lb' : Fin m₂,
            V (deimFirstIndicesPrefix V l.val l.isLt.le la) lb' *
              ∑ kb : Fin m₁, W kb lb' *
                U (deimFirstIndices U
                  ⟨ka.val, lt_of_lt_of_le ka.isLt (Nat.succ_le_of_lt k.isLt)⟩) kb := by
        rw [sum_univ_castLE l.isLt.le
          (fun lb' : Fin m₂ ↦ V (deimFirstIndicesPrefix V l.val l.isLt.le la) lb' *
            ∑ kb : Fin m₁, W kb lb' *
              U (deimFirstIndices U
                ⟨ka.val, lt_of_lt_of_le ka.isLt (Nat.succ_le_of_lt k.isLt)⟩) kb)]
        refine Finset.sum_congr rfl fun lb' _ ↦ ?_
        split_ifs with hlt
        · rfl
        · have hge : l.val ≤ lb'.val := Nat.le_of_not_lt hlt
          have hzero : (∑ kb : Fin m₁, W kb lb' *
              U (deimFirstIndices U
                ⟨ka.val, lt_of_lt_of_le ka.isLt (Nat.succ_le_of_lt k.isLt)⟩) kb) = 0 :=
            Finset.sum_eq_zero fun kb _ ↦ by
              have hw0' : W kb lb' = 0 := hW_ge_l kb lb' hge
              simp [hw0']
          simp [hzero]
      rw [hcut, ← ha0, Finset.sum_comm]
      refine Finset.sum_congr rfl fun lb' _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun kb _ ↦ ?_
      ring
    have hf0 : f = 0 := mulVec_eq_zero_of_isUnit_det (hInv2 l.val l.isLt.le) hf_mul
    exact congrFun hf0 lb
  intro kb lb
  have hk1 : k.val + 1 ≤ m₁ := Nat.succ_le_of_lt k.isLt
  by_cases hkb : kb.val < k.val + 1
  · let g : Fin (k.val + 1) → ℝ := fun kb' ↦ W (kb'.castLE hk1) (lb.castLE l.isLt.le)
    have hg_mul : ((deimSelectionMatrix (deimFirstIndicesPrefix U (k.val + 1) hk1))ᵀ *
        deimPrefixMatrix U (k.val + 1) hk1) *ᵥ g = 0 := by
      ext ka
      simp only [mulVec, dotProduct, transpose_deimSelectionMatrix_mul,
        submatrix_apply, id_eq, deimPrefixMatrix_apply, g]
      have hcut :
          (∑ kb' : Fin (k.val + 1), U (deimFirstIndicesPrefix U (k.val + 1) hk1 ka)
            (kb'.castLE hk1) * W (kb'.castLE hk1) (lb.castLE l.isLt.le)) =
          ∑ kb' : Fin m₁, W kb' (lb.castLE l.isLt.le) *
            U (deimFirstIndices U ⟨ka.val, lt_of_lt_of_le ka.isLt hk1⟩) kb' := by
        rw [sum_univ_castLE hk1
          (fun kb' : Fin m₁ ↦
            U (deimFirstIndicesPrefix U (k.val + 1) hk1 ka) kb' *
              W kb' (lb.castLE l.isLt.le))]
        refine Finset.sum_congr rfl fun kb' _ ↦ ?_
        split_ifs with hlt
        · have hp_eq : deimFirstIndicesPrefix U (k.val + 1) hk1 ka =
              deimFirstIndices U ⟨ka.val, lt_of_lt_of_le ka.isLt hk1⟩ := by
            have hcast :
                (⟨ka.val, lt_of_lt_of_le ka.isLt hk1⟩ : Fin m₁) = ka.castLE hk1 := Fin.ext rfl
            rw [deimFirstIndices_def, hcast, deimFirstIndicesPrefix_castLE]
          rw [hp_eq, mul_comm]
        · have hgt : k.val < kb'.val := by omega
          have hw0' : W kb' (lb.castLE l.isLt.le) = 0 :=
            hW_ge_k kb' (lb.castLE l.isLt.le) hgt
          simp [hw0']
      rw [hcut]
      exact hcol_zero lb ka
    have hg0 : g = 0 := mulVec_eq_zero_of_isUnit_det (hInv1 (k.val + 1) hk1) hg_mul
    exact congrFun hg0 ⟨kb.val, hkb⟩
  · have hk_eq : k.val = s / m₂ := rfl
    exact hW_ge_k kb (lb.castLE l.isLt.le) (by omega)

private lemma isUnit_teimStepGram_grid {n₁ n₂ m₁ m₂ s : ℕ} [NeZero n₁] [NeZero n₂]
    (U : Matrix (Fin n₁) (Fin m₁) ℝ) (V : Matrix (Fin n₂) (Fin m₂) ℝ)
    (hs : s + 1 ≤ m₁ * m₂)
    (hInv1 : ∀ (k : ℕ) (hk : k ≤ m₁),
      IsUnit ((deimSelectionMatrix (deimFirstIndicesPrefix U k hk))ᵀ * deimPrefixMatrix U k hk))
    (hInv2 : ∀ (l : ℕ) (hl : l ≤ m₂),
      IsUnit ((deimSelectionMatrix (deimFirstIndicesPrefix V l hl))ᵀ * deimPrefixMatrix V l hl)) :
    IsUnit (teimStepGram U V (teimGridPoints U V hs) (Nat.le_of_succ_le hs)) := by
  have hm₂ : 0 < m₂ := Nat.pos_of_ne_zero fun h ↦ by simp [h] at hs
  let k : Fin m₁ := ⟨s / m₂, Nat.div_lt_of_lt_mul (mul_comm m₁ m₂ ▸ hs)⟩
  let l : Fin m₂ := ⟨s % m₂, Nat.mod_lt s hm₂⟩
  refine (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr fun hdet ↦ ?_)
  obtain ⟨w, hw0, hw⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  apply hw0
  let W : Fin m₁ → Fin m₂ → ℝ := fun kb lb ↦
    if hkb : kb.val * m₂ + lb.val < s then w ⟨kb.val * m₂ + lb.val, hkb⟩ else 0
  have hW_sum : ∀ a : Fin s,
      (∑ kb : Fin m₁, ∑ lb : Fin m₂,
        W kb lb * (U (teimGridPoints U V hs a).1 kb * V (teimGridPoints U V hs a).2 lb)) = 0 :=
    fun a ↦ by
      have ha : ∑ i : Fin s,
          teimStepGram U V (teimGridPoints U V hs) (Nat.le_of_succ_le hs) a i * w i = 0 :=
        congrFun hw a
      refine (teimStepGram_sum_prod_eq U V (teimGridPoints U V hs) hs w a).trans ?_
      rw [← ha]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      simp only [teimStepGram, of_apply]
      ring
  have hs_eq : s = k.val * m₂ + l.val := by rw [mul_comm, Nat.div_add_mod]
  have hW_ge_k : ∀ (kb : Fin m₁) (lb : Fin m₂), s / m₂ < kb.val → W kb lb = 0 := by
    intro kb lb hkb
    have hnotlt : ¬ (kb.val * m₂ + lb.val < s) := by
      have h1 : (k.val + 1) * m₂ ≤ kb.val * m₂ := Nat.mul_le_mul_right m₂ hkb
      rw [Nat.add_mul, Nat.one_mul] at h1
      omega
    simp [W, hnotlt]
  have hW_eq_k_ge_l : ∀ (lb : Fin m₂), s % m₂ ≤ lb.val → W k lb = 0 := fun lb hlb ↦ by
    have hl_eq : l.val = s % m₂ := rfl
    have hnotlt : ¬ (k.val * m₂ + lb.val < s) := by omega
    simp [W, hnotlt]
  have hW_ge_l := teimStepGram_ker_ge_l U V hs hInv1 hInv2 W hW_sum hW_ge_k hW_eq_k_ge_l
  have hW_lt_l := teimStepGram_ker_lt_l U V hs hm₂ hInv1 hInv2 W hW_sum hW_ge_k hW_ge_l
  have hW_all : ∀ (kb : Fin m₁) (lb : Fin m₂), W kb lb = 0 := fun kb lb ↦ by
    by_cases hlb : lb.val < l.val
    · exact hW_lt_l kb ⟨lb.val, hlb⟩
    · exact hW_ge_l kb lb (Nat.le_of_not_lt hlb)
  ext b
  have hb_zero := hW_all
    ⟨b.val / m₂, Nat.div_lt_of_lt_mul (mul_comm m₁ m₂ ▸ lt_trans b.isLt hs)⟩
    ⟨b.val % m₂, Nat.mod_lt b.val hm₂⟩
  have hdiv_mod : (b.val / m₂) * m₂ + b.val % m₂ < s := by
      rw [mul_comm, Nat.div_add_mod]; exact b.isLt
  have hb_eq : (⟨(b.val / m₂) * m₂ + b.val % m₂, hdiv_mod⟩ : Fin s) = b :=
    Fin.ext (by dsimp; rw [mul_comm, Nat.div_add_mod])
  simp only [W, hdiv_mod, ↓reduceDIte, hb_eq] at hb_zero
  exact hb_zero

private lemma teimResidual_factor_and_zero {n₁ n₂ m₁ m₂ s : ℕ} [NeZero n₁] [NeZero n₂]
    (U : Matrix (Fin n₁) (Fin m₁) ℝ) (V : Matrix (Fin n₂) (Fin m₂) ℝ)
    (hs : s + 1 ≤ m₁ * m₂)
    (hInv1 : ∀ (k : ℕ) (hk : k ≤ m₁),
      IsUnit ((deimSelectionMatrix (deimFirstIndicesPrefix U k hk))ᵀ * deimPrefixMatrix U k hk))
    (hInv2 : ∀ (l : ℕ) (hl : l ≤ m₂),
      IsUnit ((deimSelectionMatrix (deimFirstIndicesPrefix V l hl))ᵀ * deimPrefixMatrix V l hl)) :
    let hm₂ : 0 < m₂ := Nat.pos_of_ne_zero fun h ↦ by simp [h] at hs
    let k : Fin m₁ := ⟨s / m₂, Nat.div_lt_of_lt_mul (mul_comm m₁ m₂ ▸ hs)⟩
    let l : Fin m₂ := ⟨s % m₂, Nat.mod_lt s hm₂⟩
    let r₁ := deimResidual (deimPrefixMatrix U k.val k.isLt.le)
      (deimFirstIndicesPrefix U k.val k.isLt.le) (fun i ↦ U i k)
    let r₂ := deimResidual (deimPrefixMatrix V l.val l.isLt.le)
      (deimFirstIndicesPrefix V l.val l.isLt.le) (fun j ↦ V j l)
    teimResidual U V (teimGridPoints U V hs) hs = vecMulVec r₁ r₂ := by
  intro hm₂ k l r₁ r₂
  let E₁k := deimSelectionMatrix (deimFirstIndicesPrefix U k.val k.isLt.le)
  let U_prev := deimPrefixMatrix U k.val k.isLt.le
  obtain ⟨α, hα⟩ : ∃ α : Fin k.val → ℝ,
      α = (E₁kᵀ * U_prev)⁻¹ *ᵥ (E₁kᵀ *ᵥ fun i ↦ U i k) := ⟨_, rfl⟩
  let E₂l := deimSelectionMatrix (deimFirstIndicesPrefix V l.val l.isLt.le)
  let V_prev := deimPrefixMatrix V l.val l.isLt.le
  obtain ⟨β, hβ⟩ : ∃ β : Fin l.val → ℝ,
      β = (E₂lᵀ * V_prev)⁻¹ *ᵥ (E₂lᵀ *ᵥ fun j ↦ V j l) := ⟨_, rfl⟩
  have hr₁_eq :
      r₁ = (fun i ↦ U i k) - ∑ kb : Fin k.val, α kb • (fun i ↦ U i (kb.castLE k.isLt.le)) := by
    ext i
    dsimp only [r₁]
    rw [deimResidual_def, ← hα]
    simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      mulVec, dotProduct, deimPrefixMatrix_apply]
    exact congrArg (_ - ·) (Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _)
  have hr₂_eq :
      r₂ = (fun j ↦ V j l) - ∑ lb : Fin l.val, β lb • (fun j ↦ V j (lb.castLE l.isLt.le)) := by
    ext j
    dsimp only [r₂]
    rw [deimResidual_def, ← hβ]
    simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      mulVec, dotProduct, deimPrefixMatrix_apply]
    exact congrArg (_ - ·) (Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _)
  let c₀ : Fin s → ℝ := teimCandCoeff α β
  have hR_cand :
      vecMulVec (fun i ↦ U i k) (fun j ↦ V j l) -
        (∑ b : Fin s,
          let kb : Fin m₁ :=
            ⟨b.val / m₂, Nat.div_lt_of_lt_mul (mul_comm m₁ m₂ ▸ lt_trans b.isLt hs)⟩
          let lb : Fin m₂ := ⟨b.val % m₂, Nat.mod_lt b.val hm₂⟩
          c₀ b • vecMulVec (fun i ↦ U i kb) (fun j ↦ V j lb)) =
      vecMulVec r₁ r₂ := by
    rw [hr₁_eq, hr₂_eq]
    exact teimResidual_cand_eq_vecMulVec U V hs α β
  have hB_sol : teimStepGram U V (teimGridPoints U V hs) (Nat.le_of_succ_le hs) *ᵥ c₀ =
      fun a ↦ U (teimGridPoints U V hs a).1 k * V (teimGridPoints U V hs a).2 l := by
    ext a
    have ha_lt : a.val < k.val * m₂ + l.val := by rw [mul_comm, Nat.div_add_mod]; exact a.isLt
    have hvanish : r₁ (teimGridPoints U V hs a).1 * r₂ (teimGridPoints U V hs a).2 = 0 := by
      by_cases hka : a.val / m₂ < k.val
      · have h1 : r₁ (teimGridPoints U V hs a).1 = 0 := by
          let ka : Fin k.val := ⟨a.val / m₂, hka⟩
          have hcast :
              (⟨a.val / m₂, Nat.div_lt_of_lt_mul (mul_comm m₁ m₂ ▸ lt_trans a.isLt hs)⟩ : Fin m₁) =
                ka.castLE k.isLt.le := Fin.ext rfl
          have hp_eq :
              (teimGridPoints U V hs a).1 = deimFirstIndicesPrefix U k.val k.isLt.le ka := by
            dsimp only [teimGridPoints]
            rw [deimFirstIndices_def, hcast, deimFirstIndicesPrefix_castLE]
          rw [hp_eq]
          exact deimFirstResidual_apply_prev_eq_zero (hInv1 k.val k.isLt.le) _ _
        rw [h1, zero_mul]
      · have hkeq : a.val / m₂ = k.val := by
          have ha_lt' : a.val < (k.val + 1) * m₂ := by
            rw [Nat.add_mul, Nat.one_mul]
            exact lt_of_lt_of_le ha_lt (Nat.add_le_add_left l.isLt.le _)
          have hle : a.val / m₂ ≤ k.val :=
            Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul (mul_comm (k.val + 1) m₂ ▸ ha_lt'))
          omega
        have hla : a.val % m₂ < l.val := by
          have hdiv : (a.val / m₂) * m₂ + a.val % m₂ = a.val := by rw [mul_comm, Nat.div_add_mod]
          rw [hkeq] at hdiv
          omega
        have h2 : r₂ (teimGridPoints U V hs a).2 = 0 := by
          let la : Fin l.val := ⟨a.val % m₂, hla⟩
          have hcast : (⟨a.val % m₂, Nat.mod_lt a.val hm₂⟩ : Fin m₂) = la.castLE l.isLt.le :=
            Fin.ext rfl
          have hq_eq :
              (teimGridPoints U V hs a).2 = deimFirstIndicesPrefix V l.val l.isLt.le la := by
            dsimp only [teimGridPoints]
            rw [deimFirstIndices_def, hcast, deimFirstIndicesPrefix_castLE]
          rw [hq_eq]
          exact deimFirstResidual_apply_prev_eq_zero (hInv2 l.val l.isLt.le) _ _
        rw [h2, mul_zero]
    have hRc := congrFun
      (congrFun hR_cand (teimGridPoints U V hs a).1) (teimGridPoints U V hs a).2
    simp only [Matrix.sub_apply, vecMulVec_apply, Matrix.sum_apply, Matrix.smul_apply,
      smul_eq_mul] at hRc
    rw [hvanish, sub_eq_zero] at hRc
    rw [mulVec, dotProduct, hRc]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    simp only [teimStepGram, of_apply, mul_comm _ (c₀ b)]
  have hc_eq : (teimStepGram U V (teimGridPoints U V hs) (Nat.le_of_succ_le hs))⁻¹ *ᵥ
      (fun a ↦ U (teimGridPoints U V hs a).1 k * V (teimGridPoints U V hs a).2 l) = c₀ := by
    have hInvB := isUnit_teimStepGram_grid U V hs hInv1 hInv2
    rw [← hB_sol, mulVec_mulVec, nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hInvB),
      one_mulVec]
  dsimp only [teimResidual]
  rw [hc_eq]
  exact hR_cand

/-- Prefix equivalence between greedy TEIM indices and the row-major product of deterministic 1D
DEIM indices on `U` and `V`. -/
theorem teimIndicesPrefix_eq {n₁ n₂ m₁ m₂ : ℕ} [NeZero n₁] [NeZero n₂]
    {U : Matrix (Fin n₁) (Fin m₁) ℝ} {V : Matrix (Fin n₂) (Fin m₂) ℝ}
    (hU : LinearIndependent ℝ U.col) (hV : LinearIndependent ℝ V.col)
    (hm₂ : 0 < m₂) :
    ∀ (s : ℕ) (hs : s ≤ m₁ * m₂) (b : Fin s),
      teimIndicesPrefix U V s hs b =
        (deimFirstIndices U
          ⟨b.val / m₂, Nat.div_lt_of_lt_mul (mul_comm m₁ m₂ ▸ lt_of_lt_of_le b.isLt hs)⟩,
         deimFirstIndices V ⟨b.val % m₂, Nat.mod_lt b.val hm₂⟩) := by
  intro s
  induction s with
  | zero =>
    intro _ b
    exact b.elim0
  | succ s ih =>
    intro hs b
    have hs' : s ≤ m₁ * m₂ := Nat.le_of_succ_le hs
    have hpts_eq : teimIndicesPrefix U V s hs' = teimGridPoints U V hs := by
      ext a <;> simp only [teimGridPoints, ih hs' a]
    let k : Fin m₁ := ⟨s / m₂, Nat.div_lt_of_lt_mul (mul_comm m₁ m₂ ▸ hs)⟩
    let l : Fin m₂ := ⟨s % m₂, Nat.mod_lt s hm₂⟩
    let r₁ := deimResidual (deimPrefixMatrix U k.val k.isLt.le)
      (deimFirstIndicesPrefix U k.val k.isLt.le) (fun i ↦ U i k)
    let r₂ := deimResidual (deimPrefixMatrix V l.val l.isLt.le)
      (deimFirstIndicesPrefix V l.val l.isLt.le) (fun j ↦ V j l)
    have hres : teimResidual U V (teimIndicesPrefix U V s hs') hs = vecMulVec r₁ r₂ := by
      rw [hpts_eq]
      exact teimResidual_factor_and_zero U V hs
        (fun i hi ↦ (deimFirstIndicesPrefix_injective_and_isUnit hU i hi).2)
        (fun j hj ↦ (deimFirstIndicesPrefix_injective_and_isUnit hV j hj).2)
    have hr₁ : r₁ ≠ 0 := deimFirstResidual_ne_zero_of_linearIndependent hU k.isLt _
    have hr₂ : r₂ ≠ 0 := deimFirstResidual_ne_zero_of_linearIndependent hV l.isLt _
    have hmax1 : deimFirstArgmax r₁ = deimFirstIndices U k := by
      have hk1 : k.val + 1 ≤ m₁ := Nat.succ_le_of_lt k.isLt
      have hlast : deimFirstArgmax r₁ =
          deimFirstIndicesPrefix U (k.val + 1) hk1 (Fin.last k.val) := by
        rw [deimFirstIndicesPrefix_succ, deimFirstGreedyStep_last]
      have hcast : deimFirstIndicesPrefix U m₁ le_rfl k =
          deimFirstIndicesPrefix U m₁ le_rfl ((Fin.last k.val).castLE hk1) :=
        congrArg (deimFirstIndicesPrefix U m₁ le_rfl) (Fin.ext rfl)
      rw [hlast, deimFirstIndices_def, hcast,
        deimFirstIndicesPrefix_castLE U m₁ (k.val + 1) hk1 le_rfl]
    have hmax2 : deimFirstArgmax r₂ = deimFirstIndices V l := by
      have hl1 : l.val + 1 ≤ m₂ := Nat.succ_le_of_lt l.isLt
      have hlast : deimFirstArgmax r₂ =
          deimFirstIndicesPrefix V (l.val + 1) hl1 (Fin.last l.val) := by
        rw [deimFirstIndicesPrefix_succ, deimFirstGreedyStep_last]
      have hcast : deimFirstIndicesPrefix V m₂ le_rfl l =
          deimFirstIndicesPrefix V m₂ le_rfl ((Fin.last l.val).castLE hl1) :=
        congrArg (deimFirstIndicesPrefix V m₂ le_rfl) (Fin.ext rfl)
      rw [hlast, deimFirstIndices_def, hcast,
        deimFirstIndicesPrefix_castLE V m₂ (l.val + 1) hl1 le_rfl]
    have hstep : deimFirstArgmaxMat (teimResidual U V (teimIndicesPrefix U V s hs') hs) =
        (deimFirstIndices U k, deimFirstIndices V l) := by
      rw [hres, deimFirstArgmaxMat_vecMulVec hr₁ hr₂, hmax1, hmax2]
    change teimGreedyStep U V (teimIndicesPrefix U V s hs') hs b = _
    rw [teimGreedyStep]
    refine Fin.lastCases ?_ (fun a ↦ ?_) b
    · simp only [Fin.snoc_last, Fin.val_last, hstep]
      rfl
    · simp only [Fin.snoc_castSucc, Fin.val_castSucc, ih hs' a]

/-- **Rectangular-grid theorem for TEIM**: when `U : Matrix (Fin n₁) (Fin m₁) ℝ` and
`V : Matrix (Fin n₂) (Fin m₂) ℝ` have linearly independent columns, the greedy TEIM algorithm
produces the Cartesian product grid `(deimFirstIndices U k, deimFirstIndices V l)`. -/
theorem teimIndices_eq_prod {n₁ n₂ m₁ m₂ : ℕ} [NeZero n₁] [NeZero n₂]
    {U : Matrix (Fin n₁) (Fin m₁) ℝ} {V : Matrix (Fin n₂) (Fin m₂) ℝ}
    (hU : LinearIndependent ℝ U.col) (hV : LinearIndependent ℝ V.col)
    (kl : Fin m₁ × Fin m₂) :
    teimIndices U V kl = (deimFirstIndices U kl.1, deimFirstIndices V kl.2) := by
  have hm₂ : 0 < m₂ := kl.2.pos
  rw [teimIndices_def, Function.comp_apply, teimIndicesPrefix_eq hU hV hm₂ (m₁ * m₂) le_rfl]
  have hval : (finProdFinEquiv kl).val = kl.1.val * m₂ + kl.2.val := by
    simp [finProdFinEquiv, Nat.mul_comm, Nat.add_comm]
  have hdiv : (kl.1.val * m₂ + kl.2.val) / m₂ = kl.1.val := by
    rw [Nat.mul_comm kl.1.val m₂, Nat.mul_add_div hm₂, Nat.div_eq_of_lt kl.2.isLt, Nat.add_zero]
  have hmod : (kl.1.val * m₂ + kl.2.val) % m₂ = kl.2.val := by
    rw [Nat.mul_comm kl.1.val m₂, Nat.mul_add_mod, Nat.mod_eq_of_lt kl.2.isLt]
  ext <;> simp [hval, hdiv, hmod]

/-- Row-coordinate extraction from the first column of each outer-loop block (`l = 0`) of TEIM
recovers 1D DEIM on `U`. -/
theorem teimIndices_fst_eq {n₁ n₂ m₁ m₂ : ℕ} [NeZero n₁] [NeZero n₂]
    {U : Matrix (Fin n₁) (Fin m₁) ℝ} {V : Matrix (Fin n₂) (Fin m₂) ℝ}
    (hU : LinearIndependent ℝ U.col) (hV : LinearIndependent ℝ V.col)
    (hm₂ : 0 < m₂) (k : Fin m₁) :
    (teimIndices U V (k, ⟨0, hm₂⟩)).1 = deimFirstIndices U k := by
  rw [teimIndices_eq_prod hU hV]

/-- Column-coordinate extraction from the first outer-loop block (`k = 0`) of TEIM recovers
1D DEIM on `V`. -/
theorem teimIndices_snd_eq {n₁ n₂ m₁ m₂ : ℕ} [NeZero n₁] [NeZero n₂]
    {U : Matrix (Fin n₁) (Fin m₁) ℝ} {V : Matrix (Fin n₂) (Fin m₂) ℝ}
    (hU : LinearIndependent ℝ U.col) (hV : LinearIndependent ℝ V.col)
    (hm₁ : 0 < m₁) (l : Fin m₂) :
    (teimIndices U V (⟨0, hm₁⟩, l)).2 = deimFirstIndices V l := by
  rw [teimIndices_eq_prod hU hV]

end TeimGridProofs

end Matrix
