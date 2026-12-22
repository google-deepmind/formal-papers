module

public import PaperLib.InformationTheory.Entropy.PolymatroidCone.Basic

import Mathlib.Data.Fin.VecNotation
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Conditional Independent Copies and the Zhang–Yeung Non-Shannon Inequality

Conditional independent copies of discrete probability mass functions, the four-variable conditional
copy construction, the Zhang–Yeung non-Shannon information inequality for all entropic polymatroid
rank functions, and a four-variable Vamos-type non-entropic polymatroid separation witness.

## Main definitions

- `PaperLib.InformationTheory.condCopyPMF`: conditional independent copy of a joint probability mass
  function `p : PMF (α × β)` over its second coordinate `β`.

## Main results

- `PaperLib.InformationTheory.condCopyPMF_map_fst_snd`,
  `PaperLib.InformationTheory.condCopyPMF_map_thd_snd`,
  `PaperLib.InformationTheory.pmfShannonEntropyReal_condCopyPMF`: marginal and Shannon entropy
  identities for conditional independent copies.
- `PaperLib.InformationTheory.exists_condCopy_four`: four-component conditional copy construction
  for a joint probability mass function on `α₁ × α₂ × β`.
- `PaperLib.InformationTheory.zhangYeung_fin_four`, `PaperLib.InformationTheory.zhangYeung_ineq`:
  the Zhang–Yeung four-variable non-Shannon information inequality for all entropic polymatroid rank
  functions.
- `PaperLib.InformationTheory.exists_fin_four_isPolymatroidRank_not_isEntropicRank`: strict
  separation between the polymatroid cone and the entropic region on `Fin 4` via a Vamos-type rank
  function.

## References

- Z. Zhang and R. W. Yeung, *On characterization of entropy function via information inequalities*,
  IEEE Trans. Inform. Theory 44 (1998), 1440–1452, DOI: `10.1109/18.681320`.
- T. H. Chan and R. W. Yeung, *On a relation between information inequalities and group theory*,
  IEEE Trans. Inform. Theory 48 (2002), 1992–1995, DOI: `10.1109/tit.2002.1013138`.
- R. Dougherty, C. Freiling, and K. Zeger, *Six new non-Shannon information inequalities*,
  Proc. IEEE ISIT (2006), 233–236, DOI: `10.1109/isit.2006.261840`.
- F. Matúš, *Infinitely many information inequalities*,
  Proc. IEEE ISIT (2007), 41–44, DOI: `10.1109/isit.2007.4557201`.
- T. M. Cover and J. A. Thomas, *Elements of Information Theory*, 2nd ed., Wiley, 2006.
- I. Csiszár and J. Körner, *Information Theory: Coding Theorems for Discrete Memoryless Systems*,
  2nd ed., Cambridge University Press, 2011.
* Stefan Mengel, Andrei Romashchenko, *Size Bounds for CQs Under Acyclic Constraints*,
  arXiv:2608.26775 (2026) (source licensed under CC BY 4.0).
-/

namespace PaperLib.InformationTheory

public section

noncomputable section

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory _root_.InformationTheory

/-! ### Conditional independent copies and conditional copy entropy identities -/

section ConditionalCopy

private lemma pmf_map_apply_fintype {α β : Type*} [Fintype α] [DecidableEq β]
    (p : PMF α) (f : α → β) (y : β) :
    p.map f y = ∑ x : α, if y = f x then p x else 0 := by
  classical
  rw [PMF.map_apply, tsum_fintype]
  exact Finset.sum_congr rfl fun x _ ↦ by by_cases h : y = f x <;> simp [h]

private lemma sum_prod_eq_ite {α β M : Type*} [Fintype α] [Fintype β] [DecidableEq α]
    [DecidableEq β] [AddCommMonoid M] (a : α) (b : β) (f : α × β → M) :
    (∑ x : α × β, if (a, b) = x then f x else 0) = f (a, b) := by
  rw [Finset.sum_eq_single (a, b)]
  · simp
  · intro x _ hx
    simp [hx.symm]
  · intro hmem
    exact False.elim (hmem (Finset.mem_univ (a, b)))

private lemma joinCondPMF_sum_thd {α β γ : Type*} [Finite α] [Fintype γ]
    (p : PMF (α × β)) (r : PMF (γ × β)) (hβ : p.map Prod.snd = r.map Prod.snd)
    (a : α) (b : β) :
    ∑ c : γ, p (a, b) * r (c, b) / p.map Prod.snd b = p (a, b) := by
  let _ := Fintype.ofFinite α
  simp_rw [div_eq_mul_inv, mul_right_comm (p (a, b)) _ _, ← Finset.mul_sum]
  have hsum : ∑ c : γ, r (c, b) = p.map Prod.snd b := by
    rw [← r.map_snd_apply_fintype b, hβ]
  rw [hsum]
  by_cases hb : p.map Prod.snd b = 0
  · have hp0 : p (a, b) = 0 := by
      have hle : p (a, b) ≤ p.map Prod.snd b := by
        rw [p.map_snd_apply_fintype b]
        exact Finset.single_le_sum (f := fun x ↦ p (x, b)) (fun _ _ ↦ zero_le)
          (Finset.mem_univ a)
      exact le_antisymm (hle.trans_eq hb) zero_le
    simp [hp0, hb]
  · rw [mul_assoc, ENNReal.inv_mul_cancel hb ((p.map Prod.snd).apply_ne_top b), mul_one]

private lemma joinCondPMF_sum_fst {α β γ : Type*} [Fintype α] [Finite γ]
    (p : PMF (α × β)) (r : PMF (γ × β)) (hβ : p.map Prod.snd = r.map Prod.snd)
    (b : β) (c : γ) :
    ∑ a : α, p (a, b) * r (c, b) / p.map Prod.snd b = r (c, b) := by
  let _ := Fintype.ofFinite γ
  have hcomm : ∀ a : α,
      p (a, b) * r (c, b) / p.map Prod.snd b = r (c, b) * p (a, b) / r.map Prod.snd b :=
    fun a ↦ by rw [mul_comm (p (a, b)) (r (c, b)), hβ]
  simp_rw [hcomm]
  exact joinCondPMF_sum_thd r p hβ.symm c b

private lemma joinCondPMF_hasSum {α β γ : Type*} [Finite α] [Finite β] [Finite γ]
    (p : PMF (α × β)) (r : PMF (γ × β)) (hβ : p.map Prod.snd = r.map Prod.snd) :
    HasSum (fun z : α × β × γ ↦ p (z.1, z.2.1) * r (z.2.2, z.2.1) / p.map Prod.snd z.2.1) 1 := by
  let _ := Fintype.ofFinite α
  let _ := Fintype.ofFinite β
  let _ := Fintype.ofFinite γ
  have hsum :
      (∑ z : α × β × γ, p (z.1, z.2.1) * r (z.2.2, z.2.1) / p.map Prod.snd z.2.1) = 1 := by
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type, joinCondPMF_sum_thd p r hβ]
    have hp := p.tsum_coe
    rw [tsum_fintype, Fintype.sum_prod_type] at hp
    exact hp
  exact hsum ▸ hasSum_fintype _

private def joinCondPMF {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (p : PMF (α × β)) (r : PMF (γ × β)) (hβ : p.map Prod.snd = r.map Prod.snd) :
    PMF (α × β × γ) :=
  ⟨fun z ↦ p (z.1, z.2.1) * r (z.2.2, z.2.1) / p.map Prod.snd z.2.1,
    joinCondPMF_hasSum p r hβ⟩

private lemma joinCondPMF_map_fst_snd {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (p : PMF (α × β)) (r : PMF (γ × β)) (hβ : p.map Prod.snd = r.map Prod.snd) :
    (joinCondPMF p r hβ).map (fun z ↦ (z.1, z.2.1)) = p := by
  classical
  ext ⟨a, b⟩
  rw [pmf_map_apply_fintype]
  rw [← (Equiv.prodAssoc α β γ).sum_comp
    (fun x : α × β × γ ↦ if (a, b) = (x.1, x.2.1) then joinCondPMF p r hβ x else 0)]
  rw [Fintype.sum_prod_type]
  have hinner :
      (∑ x : α × β, ∑ c : γ,
        if (a, b) = ((Equiv.prodAssoc α β γ (x, c)).1,
            (Equiv.prodAssoc α β γ (x, c)).2.1) then
          joinCondPMF p r hβ (Equiv.prodAssoc α β γ (x, c)) else 0) =
      ∑ x : α × β, if (a, b) = x then ∑ c : γ, joinCondPMF p r hβ (x.1, x.2, c) else 0 := by
    refine Finset.sum_congr rfl fun ⟨x₁, x₂⟩ _ ↦ ?_
    by_cases hx : (a, b) = (x₁, x₂) <;> simp [hx]
  rw [hinner, sum_prod_eq_ite a b (fun x ↦ ∑ c : γ, joinCondPMF p r hβ (x.1, x.2, c))]
  exact joinCondPMF_sum_thd p r hβ a b

private lemma joinCondPMF_map_thd_snd {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (p : PMF (α × β)) (r : PMF (γ × β)) (hβ : p.map Prod.snd = r.map Prod.snd) :
    (joinCondPMF p r hβ).map (fun z ↦ (z.2.2, z.2.1)) = r := by
  classical
  ext ⟨c, b⟩
  rw [pmf_map_apply_fintype, Fintype.sum_prod_type, Finset.sum_comm]
  have hinner :
      (∑ y : β × γ, ∑ a : α,
        if (c, b) = ((a, y).2.2, (a, y).2.1) then joinCondPMF p r hβ (a, y) else 0) =
      ∑ y : β × γ, if (b, c) = y then ∑ a : α, joinCondPMF p r hβ (a, y.1, y.2) else 0 := by
    refine Finset.sum_congr rfl fun ⟨b', c'⟩ _ ↦ ?_
    have heq : ((c, b) = (c', b')) ↔ ((b, c) = (b', c')) := by
      simp only [Prod.mk.injEq, and_comm]
    by_cases h : (b, c) = (b', c')
    · have h' : (c, b) = (c', b') := heq.mpr h
      simp [h, h']
    · have h' : (c, b) ≠ (c', b') := fun hc ↦ h (heq.mp hc)
      simp [h, h']
  rw [hinner, sum_prod_eq_ite b c (fun y ↦ ∑ a : α, joinCondPMF p r hβ (a, y.1, y.2))]
  exact joinCondPMF_sum_fst p r hβ b c

private lemma negMulLog_mul_div {u v w : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w)
    (huw : w = 0 → u = 0) :
    Real.negMulLog (u * v / w) =
      (v / w) * Real.negMulLog u + (u / w) * Real.negMulLog v -
        (u * v / w ^ 2) * Real.negMulLog w := by
  rcases eq_or_lt_of_le hu with rfl | hu_pos
  · simp
  rcases eq_or_lt_of_le hv with rfl | hv_pos
  · simp
  have hw_ne : w ≠ 0 := fun hw0 ↦ hu_pos.ne' (huw hw0)
  have hw_pos : 0 < w := lt_of_le_of_ne hw hw_ne.symm
  have huv_pos : 0 < u * v := mul_pos hu_pos hv_pos
  simp only [Real.negMulLog_def]
  rw [Real.log_div huv_pos.ne' hw_pos.ne', Real.log_mul hu_pos.ne' hv_pos.ne']
  field_simp
  ring

private lemma sum_toReal_fst_eq_snd {α β : Type*} [Fintype α]
    (p : PMF (α × β)) (b : β) :
    ∑ a : α, (p (a, b)).toReal = (p.map Prod.snd b).toReal := by
  rw [p.map_snd_apply_fintype b, ENNReal.toReal_sum fun a _ ↦ p.apply_ne_top (a, b)]

private lemma pmfShannonEntropyReal_joinCondPMF {α β γ : Type*} [Fintype α] [Fintype β]
    [Fintype γ] (p : PMF (α × β)) (r : PMF (γ × β)) (hβ : p.map Prod.snd = r.map Prod.snd) :
    pmfShannonEntropyReal (joinCondPMF p r hβ) =
      pmfShannonEntropyReal p + pmfShannonEntropyReal r -
        pmfShannonEntropyReal (p.map Prod.snd) := by
  set p₂ := p.map Prod.snd
  have hp_le : ∀ (a : α) (b : β), p₂ b = 0 → p (a, b) = 0 := fun a b hb ↦ by
    have hle : p (a, b) ≤ p₂ b := by
      rw [show p₂ b = p.map Prod.snd b from rfl, p.map_snd_apply_fintype b]
      exact Finset.single_le_sum (f := fun x ↦ p (x, b)) (fun _ _ ↦ zero_le)
        (Finset.mem_univ a)
    exact le_antisymm (hle.trans_eq hb) zero_le
  have hr_le : ∀ (c : γ) (b : β), p₂ b = 0 → r (c, b) = 0 := fun c b hb ↦ by
    have hle : r (c, b) ≤ p₂ b := by
      rw [hβ, r.map_snd_apply_fintype b]
      exact Finset.single_le_sum (f := fun x ↦ r (x, b)) (fun _ _ ↦ zero_le)
        (Finset.mem_univ c)
    exact le_antisymm (hle.trans_eq hb) zero_le
  have hpoint : ∀ (a : α) (b : β) (c : γ),
      Real.negMulLog (joinCondPMF p r hβ (a, b, c)).toReal =
        ((r (c, b)).toReal / (p₂ b).toReal) * Real.negMulLog (p (a, b)).toReal +
        ((p (a, b)).toReal / (p₂ b).toReal) * Real.negMulLog (r (c, b)).toReal -
        ((p (a, b)).toReal * (r (c, b)).toReal / (p₂ b).toReal ^ 2) *
          Real.negMulLog (p₂ b).toReal := fun a b c ↦ by
    have hval : (joinCondPMF p r hβ (a, b, c)).toReal =
        (p (a, b)).toReal * (r (c, b)).toReal / (p₂ b).toReal := by
      rw [show joinCondPMF p r hβ (a, b, c) =
          p (a, b) * r (c, b) / p₂ b from rfl, ENNReal.toReal_div, ENNReal.toReal_mul]
    rw [hval]
    refine negMulLog_mul_div ENNReal.toReal_nonneg ENNReal.toReal_nonneg
      ENNReal.toReal_nonneg fun hw ↦ ?_
    have hb0 : p₂ b = 0 :=
      ((ENNReal.toReal_eq_zero_iff (p₂ b)).1 hw).resolve_right (p₂.apply_ne_top b)
    simp [hp_le a b hb0]
  rw [pmfShannonEntropyReal_def, Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type, hpoint, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have ht1 :
      (∑ a : α, ∑ b : β, ∑ c : γ,
        ((r (c, b)).toReal / (p₂ b).toReal) * Real.negMulLog (p (a, b)).toReal) =
      pmfShannonEntropyReal p := by
    rw [pmfShannonEntropyReal_def, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    rw [← Finset.sum_mul, ← Finset.sum_div, sum_toReal_fst_eq_snd r b, ← hβ]
    by_cases hw : (p₂ b).toReal = 0
    · have hb0 : p₂ b = 0 :=
        ((ENNReal.toReal_eq_zero_iff (p₂ b)).1 hw).resolve_right (p₂.apply_ne_top b)
      simp [hp_le a b hb0]
    · rw [div_self hw, one_mul]
  have ht2 :
      (∑ a : α, ∑ b : β, ∑ c : γ,
        ((p (a, b)).toReal / (p₂ b).toReal) * Real.negMulLog (r (c, b)).toReal) =
      pmfShannonEntropyReal r := by
    conv_lhs => rw [Finset.sum_comm]
    conv_rhs => rw [pmfShannonEntropyReal_def, Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [← Finset.sum_mul, ← Finset.sum_div, sum_toReal_fst_eq_snd p b]
    by_cases hw : (p₂ b).toReal = 0
    · have hb0 : p₂ b = 0 :=
        ((ENNReal.toReal_eq_zero_iff (p₂ b)).1 hw).resolve_right (p₂.apply_ne_top b)
      simp [hr_le c b hb0]
    · rw [div_self hw, one_mul]
  have ht3 :
      (∑ a : α, ∑ b : β, ∑ c : γ,
        ((p (a, b)).toReal * (r (c, b)).toReal / (p₂ b).toReal ^ 2) *
          Real.negMulLog (p₂ b).toReal) =
      pmfShannonEntropyReal p₂ := by
    conv_lhs => rw [Finset.sum_comm]
    rw [pmfShannonEntropyReal_def]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    have hinner :
        (∑ a : α, ∑ c : γ,
          ((p (a, b)).toReal * (r (c, b)).toReal / (p₂ b).toReal ^ 2) *
            Real.negMulLog (p₂ b).toReal) =
        ((∑ a : α, (p (a, b)).toReal) * (∑ c : γ, (r (c, b)).toReal) /
          (p₂ b).toReal ^ 2) * Real.negMulLog (p₂ b).toReal := by
      simp_rw [← Finset.sum_mul, ← Finset.sum_div]
      refine congrArg (· / (p₂ b).toReal ^ 2 * Real.negMulLog (p₂ b).toReal) ?_
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    rw [hinner, sum_toReal_fst_eq_snd p b, sum_toReal_fst_eq_snd r b, ← hβ]
    by_cases hw : (p₂ b).toReal = 0
    · simp [hw]
    · have hsq : (p₂ b).toReal * (p₂ b).toReal / (p₂ b).toReal ^ 2 = 1 := by
        field_simp
      rw [hsq, one_mul]
  rw [ht1, ht2, ht3]

/-- Conditional independent copy `q (a, b, a') = p (a, b) * p (a', b) / p.map Prod.snd b` of a
joint probability mass function `p : PMF (α × β)` over its second coordinate `β`. -/
def condCopyPMF {α β : Type*} [Fintype α] [Fintype β] (p : PMF (α × β)) : PMF (α × β × α) :=
  ⟨fun z ↦ p (z.1, z.2.1) * p (z.2.2, z.2.1) / p.map Prod.snd z.2.1,
    by exact joinCondPMF_hasSum p p rfl⟩

/-- Definitional unfolding of `condCopyPMF`. -/
lemma condCopyPMF_def {α β : Type*} [Fintype α] [Fintype β] (p : PMF (α × β)) :
    (condCopyPMF p : α × β × α → ℝ≥0∞) =
      fun z ↦ p (z.1, z.2.1) * p (z.2.2, z.2.1) / p.map Prod.snd z.2.1 := by rfl

/-- Pointwise evaluation of `condCopyPMF p` at `z : α × β × α`. -/
@[simp, grind =] lemma condCopyPMF_apply {α β : Type*} [Fintype α] [Fintype β]
    (p : PMF (α × β)) (z : α × β × α) :
    condCopyPMF p z = p (z.1, z.2.1) * p (z.2.2, z.2.1) / p.map Prod.snd z.2.1 := by rfl

/-- The first-and-second coordinate marginal `(a, b)` of `condCopyPMF p` equals `p`. -/
theorem condCopyPMF_map_fst_snd {α β : Type*} [Fintype α] [Fintype β] (p : PMF (α × β)) :
    (condCopyPMF p).map (fun z ↦ (z.1, z.2.1)) = p := by
  have h : condCopyPMF p = joinCondPMF p p rfl := by ext z; rfl
  rw [h]
  exact joinCondPMF_map_fst_snd p p rfl

/-- The third-and-second coordinate marginal `(a', b)` of `condCopyPMF p` equals `p`. -/
theorem condCopyPMF_map_thd_snd {α β : Type*} [Fintype α] [Fintype β] (p : PMF (α × β)) :
    (condCopyPMF p).map (fun z ↦ (z.2.2, z.2.1)) = p := by
  have h : condCopyPMF p = joinCondPMF p p rfl := by ext z; rfl
  rw [h]
  exact joinCondPMF_map_thd_snd p p rfl

/-- Joint Shannon entropy identity for a conditional independent copy:
`pmfShannonEntropyReal (condCopyPMF p) =
2 * pmfShannonEntropyReal p - pmfShannonEntropyReal (p.map Prod.snd)`. -/
theorem pmfShannonEntropyReal_condCopyPMF {α β : Type*} [Fintype α] [Fintype β]
    (p : PMF (α × β)) :
    pmfShannonEntropyReal (condCopyPMF p) =
      2 * pmfShannonEntropyReal p - pmfShannonEntropyReal (p.map Prod.snd) := by
  have h : condCopyPMF p = joinCondPMF p p rfl := by ext z; rfl
  rw [h, pmfShannonEntropyReal_joinCondPMF p p rfl, two_mul]

private def condCopyFourEquiv (α₁ α₂ β : Type*) :
    ((α₁ × α₂) × β × α₁) ≃ (α₁ × α₂ × β × α₁) where
  toFun w := (w.1.1, w.1.2, w.2.1, w.2.2)
  invFun z := ((z.1, z.2.1), z.2.2.1, z.2.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

private lemma condCopyFour_snd_eq {α₁ α₂ β : Type*} (p : PMF (α₁ × α₂ × β)) :
    (p.map fun z ↦ ((z.1, z.2.1), z.2.2)).map Prod.snd =
      (p.map fun z ↦ (z.1, z.2.2)).map Prod.snd := by
  rw [PMF.map_comp, PMF.map_comp]
  rfl

private def condCopyFourPMF {α₁ α₂ β : Type*} [Fintype α₁] [Fintype α₂] [Fintype β]
    (p : PMF (α₁ × α₂ × β)) : PMF (α₁ × α₂ × β × α₁) :=
  (joinCondPMF (p.map fun z ↦ ((z.1, z.2.1), z.2.2))
    (p.map fun z ↦ (z.1, z.2.2)) (condCopyFour_snd_eq p)).map
    (condCopyFourEquiv α₁ α₂ β)

private lemma condCopyFourPMF_apply {α₁ α₂ β : Type*} [Fintype α₁] [Fintype α₂] [Fintype β]
    (p : PMF (α₁ × α₂ × β)) (a₁ : α₁) (a₂ : α₂) (b : β) (u : α₁) :
    condCopyFourPMF p (a₁, a₂, b, u) =
      p (a₁, a₂, b) * (p.map fun z ↦ (z.1, z.2.2)) (u, b) /
        (p.map fun z ↦ z.2.2) b := by
  classical
  let e := condCopyFourEquiv α₁ α₂ β
  let q₀ := joinCondPMF (p.map fun z ↦ ((z.1, z.2.1), z.2.2))
    (p.map fun z ↦ (z.1, z.2.2)) (condCopyFour_snd_eq p)
  have hmap : q₀.map e (a₁, a₂, b, u) = q₀ (e.symm (a₁, a₂, b, u)) := by
    rw [pmf_map_apply_fintype, Finset.sum_eq_single (e.symm (a₁, a₂, b, u))]
    · simp [e]
    · intro w _ hw
      have hne : (a₁, a₂, b, u) ≠ e w := fun heq ↦ hw (e.eq_symm_apply.mpr heq.symm)
      simp [hne]
    · intro hmem
      exact False.elim (hmem (Finset.mem_univ _))
  change q₀.map e (a₁, a₂, b, u) = _
  rw [hmap]
  have hp123 : (p.map fun z ↦ ((z.1, z.2.1), z.2.2)) ((a₁, a₂), b) = p (a₁, a₂, b) := by
    let e₀ : (α₁ × α₂ × β) ≃ ((α₁ × α₂) × β) :=
      { toFun := fun z ↦ ((z.1, z.2.1), z.2.2)
        invFun := fun w ↦ (w.1.1, w.1.2, w.2)
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [pmf_map_apply_fintype, Finset.sum_eq_single (a₁, a₂, b)]
    · simp
    · intro z _ hz
      have hne : ((a₁, a₂), b) ≠ e₀ z := fun heq ↦ hz (e₀.injective heq.symm)
      exact ite_eq_right_iff.mpr fun h ↦ False.elim (hne h)
    · intro hmem
      exact False.elim (hmem (Finset.mem_univ _))
  have hsnd : (p.map fun z ↦ ((z.1, z.2.1), z.2.2)).map Prod.snd = p.map fun z ↦ z.2.2 := by
    rw [PMF.map_comp]
    rfl
  change (p.map fun z ↦ ((z.1, z.2.1), z.2.2)) ((a₁, a₂), b) *
      (p.map fun z ↦ (z.1, z.2.2)) (u, b) /
      (p.map fun z ↦ ((z.1, z.2.1), z.2.2)).map Prod.snd b = _
  rw [hp123, hsnd]

private lemma condCopyFourPMF_map_fst {α₁ α₂ β : Type*} [Fintype α₁] [Fintype α₂] [Fintype β]
    (p : PMF (α₁ × α₂ × β)) :
    (condCopyFourPMF p).map (fun z ↦ (z.1, z.2.1, z.2.2.1)) = p := by
  let p₁₂₃ := p.map fun z ↦ ((z.1, z.2.1), z.2.2)
  let p₁₃ := p.map fun z ↦ (z.1, z.2.2)
  have h1 : (condCopyFourPMF p).map (fun z ↦ (z.1, z.2.1, z.2.2.1)) =
      ((joinCondPMF p₁₂₃ p₁₃ (condCopyFour_snd_eq p)).map (fun w ↦ (w.1, w.2.1))).map
        (fun u ↦ (u.1.1, u.1.2, u.2)) := by
    rw [condCopyFourPMF, PMF.map_comp, PMF.map_comp]
    rfl
  rw [h1, joinCondPMF_map_fst_snd, PMF.map_comp]
  exact p.map_id

private lemma condCopyFourPMF_map_thd {α₁ α₂ β : Type*} [Fintype α₁] [Fintype α₂] [Fintype β]
    (p : PMF (α₁ × α₂ × β)) :
    (condCopyFourPMF p).map (fun z ↦ (z.2.2.2, z.2.2.1)) = p.map (fun z ↦ (z.1, z.2.2)) := by
  rw [condCopyFourPMF, PMF.map_comp]
  exact joinCondPMF_map_thd_snd _ _ (condCopyFour_snd_eq p)

private lemma condCopyFourPMF_map_copy_fst {α₁ α₂ β : Type*} [Fintype α₁] [Fintype α₂] [Fintype β]
    (p : PMF (α₁ × α₂ × β)) :
    (condCopyFourPMF p).map (fun z ↦ (z.1, z.2.2.1, z.2.2.2)) =
      condCopyPMF (p.map fun z ↦ (z.1, z.2.2)) := by
  classical
  let p₁₃ := p.map fun z ↦ (z.1, z.2.2)
  let eSplit : (α₁ × β × α₁) × α₂ ≃ (α₁ × α₂ × β × α₁) :=
    { toFun := fun w ↦ (w.1.1, w.2, w.1.2.1, w.1.2.2)
      invFun := fun z ↦ ((z.1, z.2.2.1, z.2.2.2), z.2.1)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  ext ⟨a₁, b, u⟩
  rw [pmf_map_apply_fintype]
  rw [← eSplit.sum_comp
    (fun x : α₁ × α₂ × β × α₁ ↦
      if (a₁, b, u) = (x.1, x.2.2.1, x.2.2.2) then condCopyFourPMF p x else 0)]
  rw [Fintype.sum_prod_type]
  have h1 :
      (∑ w : α₁ × β × α₁, ∑ a₂ : α₂,
        if (a₁, b, u) = ((eSplit (w, a₂)).1, (eSplit (w, a₂)).2.2.1,
            (eSplit (w, a₂)).2.2.2) then
          condCopyFourPMF p (eSplit (w, a₂)) else 0) =
      ∑ a₂ : α₂, condCopyFourPMF p (a₁, a₂, b, u) := by
    have hpull :
        (∑ w : α₁ × β × α₁, ∑ a₂ : α₂,
          if (a₁, b, u) = w then condCopyFourPMF p (w.1, a₂, w.2.1, w.2.2) else 0) =
        ∑ w : α₁ × β × α₁,
          if (a₁, b, u) = w then ∑ a₂ : α₂, condCopyFourPMF p (w.1, a₂, w.2.1, w.2.2) else 0 :=
      Finset.sum_congr rfl fun w _ ↦ by by_cases hw : (a₁, b, u) = w <;> simp [hw]
    change (∑ w : α₁ × β × α₁, ∑ a₂ : α₂,
        if (a₁, b, u) = w then condCopyFourPMF p (w.1, a₂, w.2.1, w.2.2) else 0) = _
    rw [hpull]
    exact sum_prod_eq_ite a₁ (b, u) (fun w ↦ ∑ a₂ : α₂, condCopyFourPMF p (w.1, a₂, w.2.1, w.2.2))
  rw [h1]
  simp_rw [condCopyFourPMF_apply, div_eq_mul_inv, ← Finset.sum_mul]
  have hsum_a2 : ∑ a₂ : α₂, p (a₁, a₂, b) = p₁₃ (a₁, b) := by
    let eP : (α₁ × β) × α₂ ≃ (α₁ × α₂ × β) :=
      { toFun := fun w ↦ (w.1.1, w.2, w.1.2)
        invFun := fun z ↦ ((z.1, z.2.2), z.2.1)
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    symm
    rw [pmf_map_apply_fintype]
    rw [← eP.sum_comp (fun x : α₁ × α₂ × β ↦ if (a₁, b) = (x.1, x.2.2) then p x else 0)]
    rw [Fintype.sum_prod_type]
    have hpull :
        (∑ w : α₁ × β, ∑ a₂ : α₂,
          if (a₁, b) = w then p (w.1, a₂, w.2) else 0) =
        ∑ w : α₁ × β, if (a₁, b) = w then ∑ a₂ : α₂, p (w.1, a₂, w.2) else 0 :=
      Finset.sum_congr rfl fun w _ ↦ by by_cases hw : (a₁, b) = w <;> simp [hw]
    change (∑ w : α₁ × β, ∑ a₂ : α₂, if (a₁, b) = w then p (w.1, a₂, w.2) else 0) = _
    rw [hpull]
    exact sum_prod_eq_ite a₁ b (fun w ↦ ∑ a₂ : α₂, p (w.1, a₂, w.2))
  have hsnd_eq : p₁₃.map Prod.snd b = (p.map fun z ↦ z.2.2) b := by
    rw [PMF.map_comp]
    rfl
  rw [hsum_a2, ← hsnd_eq, ← div_eq_mul_inv]
  simp [p₁₃]

private lemma condCopyFourPMF_map_copy_snd {α₁ α₂ β : Type*} [Fintype α₁] [Fintype α₂] [Fintype β]
    (p : PMF (α₁ × α₂ × β)) :
    pmfShannonEntropyReal ((condCopyFourPMF p).map fun z ↦ (z.2.1, z.2.2.1, z.2.2.2)) =
      pmfShannonEntropyReal (p.map fun z ↦ (z.2.1, z.2.2)) +
        pmfShannonEntropyReal (p.map fun z ↦ (z.1, z.2.2)) -
        pmfShannonEntropyReal (p.map fun z ↦ z.2.2) := by
  classical
  let p₂₃ := p.map fun z ↦ (z.2.1, z.2.2)
  let p₁₃ := p.map fun z ↦ (z.1, z.2.2)
  have hβ : p₂₃.map Prod.snd = p₁₃.map Prod.snd := by
    rw [PMF.map_comp, PMF.map_comp]
    rfl
  have hmap : (condCopyFourPMF p).map (fun z ↦ (z.2.1, z.2.2.1, z.2.2.2)) =
      joinCondPMF p₂₃ p₁₃ hβ := by
    ext ⟨a₂, b, u⟩
    rw [pmf_map_apply_fintype, Fintype.sum_prod_type, Finset.sum_comm]
    have h1 :
        (∑ y : α₂ × β × α₁, ∑ a₁ : α₁,
          if (a₂, b, u) = (y.1, y.2.1, y.2.2) then condCopyFourPMF p (a₁, y) else 0) =
        ∑ a₁ : α₁, condCopyFourPMF p (a₁, a₂, b, u) := by
      have hpull :
          (∑ y : α₂ × β × α₁, ∑ a₁ : α₁,
            if (a₂, b, u) = y then condCopyFourPMF p (a₁, y.1, y.2.1, y.2.2) else 0) =
          ∑ y : α₂ × β × α₁,
            if (a₂, b, u) = y then ∑ a₁ : α₁, condCopyFourPMF p (a₁, y.1, y.2.1, y.2.2) else 0 :=
        Finset.sum_congr rfl fun y _ ↦ by by_cases hy : (a₂, b, u) = y <;> simp [hy]
      change (∑ y : α₂ × β × α₁, ∑ a₁ : α₁,
          if (a₂, b, u) = y then condCopyFourPMF p (a₁, y.1, y.2.1, y.2.2) else 0) = _
      rw [hpull]
      exact sum_prod_eq_ite a₂ (b, u) (fun y ↦ ∑ a₁ : α₁, condCopyFourPMF p (a₁, y.1, y.2.1, y.2.2))
    rw [h1]
    simp_rw [condCopyFourPMF_apply, div_eq_mul_inv, ← Finset.sum_mul]
    have hsum_a1 : p₂₃ (a₂, b) = ∑ a₁ : α₁, p (a₁, a₂, b) := by
      rw [pmf_map_apply_fintype, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun a₁ _ ↦ ?_
      exact sum_prod_eq_ite a₂ b (fun y ↦ p (a₁, y.1, y.2))
    have hsnd_eq : p₂₃.map Prod.snd b = (p.map fun z ↦ z.2.2) b := by
      rw [PMF.map_comp]
      rfl
    rw [← hsum_a1, ← hsnd_eq, ← div_eq_mul_inv]
    rfl
  rw [hmap, pmfShannonEntropyReal_joinCondPMF p₂₃ p₁₃ hβ, PMF.map_comp]
  rfl

private lemma pmfShannonEntropyReal_condCopyFourPMF {α₁ α₂ β : Type*} [Fintype α₁] [Fintype α₂]
    [Fintype β] (p : PMF (α₁ × α₂ × β)) :
    pmfShannonEntropyReal (condCopyFourPMF p) =
      pmfShannonEntropyReal p + pmfShannonEntropyReal (p.map fun z ↦ (z.1, z.2.2)) -
        pmfShannonEntropyReal (p.map fun z ↦ z.2.2) := by
  let p₁₂₃ := p.map fun z ↦ ((z.1, z.2.1), z.2.2)
  let p₁₃ := p.map fun z ↦ (z.1, z.2.2)
  have he_inj : Function.Injective (condCopyFourEquiv α₁ α₂ β) :=
    (condCopyFourEquiv α₁ α₂ β).injective
  have hp123_ent : pmfShannonEntropyReal p₁₂₃ = pmfShannonEntropyReal p := by
    let e₀ : (α₁ × α₂ × β) ≃ ((α₁ × α₂) × β) :=
      { toFun := fun z ↦ ((z.1, z.2.1), z.2.2)
        invFun := fun w ↦ (w.1.1, w.1.2, w.2)
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    exact pmfShannonEntropyReal_map_of_injective p e₀.injective
  have hsnd : p₁₂₃.map Prod.snd = p.map fun z ↦ z.2.2 := by
    rw [PMF.map_comp]
    rfl
  rw [condCopyFourPMF, pmfShannonEntropyReal_map_of_injective _ he_inj,
    pmfShannonEntropyReal_joinCondPMF p₁₂₃ p₁₃ (condCopyFour_snd_eq p), hp123_ent, hsnd]

/-- Four-component conditional copy construction: given a joint distribution `p` on
`α₁ × α₂ × β`, there exists `q : PMF (α₁ × α₂ × β × α₁)` whose `(a₁, a₂, b)`-marginal is `p`,
whose `(u, b)`-marginal equals the `(a₁, b)`-marginal of `p`, and whose `(a₁, b, u)` and full
joint entropies satisfy the conditional copy entropy identities. -/
theorem exists_condCopy_four {α₁ α₂ β : Type*} [Fintype α₁] [Fintype α₂] [Fintype β]
    (p : PMF (α₁ × α₂ × β)) :
    ∃ q : PMF (α₁ × α₂ × β × α₁),
      q.map (fun z ↦ (z.1, z.2.1, z.2.2.1)) = p ∧
      q.map (fun z ↦ (z.2.2.2, z.2.2.1)) = p.map (fun z ↦ (z.1, z.2.2)) ∧
      pmfShannonEntropyReal (q.map fun z ↦ (z.1, z.2.2.1, z.2.2.2)) =
        2 * pmfShannonEntropyReal (p.map fun z ↦ (z.1, z.2.2)) -
          pmfShannonEntropyReal (p.map fun z ↦ z.2.2) ∧
      pmfShannonEntropyReal q =
        pmfShannonEntropyReal p + pmfShannonEntropyReal (p.map fun z ↦ (z.1, z.2.2)) -
          pmfShannonEntropyReal (p.map fun z ↦ z.2.2) := by
  refine ⟨condCopyFourPMF p, condCopyFourPMF_map_fst p, condCopyFourPMF_map_thd p, ?_,
    pmfShannonEntropyReal_condCopyFourPMF p⟩
  rw [condCopyFourPMF_map_copy_fst p, pmfShannonEntropyReal_condCopyPMF, PMF.map_comp]
  rfl

end ConditionalCopy

/-! ### The Zhang–Yeung non-Shannon information inequality -/

section ZhangYeungInequality

private lemma subsetEntropyReal_eq_pmfShannonEntropyReal_map {I γ : Type*}
    [Fintype γ] {α : Type*} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (q : PMF (I → α)) (S : Finset I) (φ : (I → α) → γ)
    (hfactor : ∀ ω₁ ω₂ : I → α, (∀ i ∈ S, ω₁ i = ω₂ i) → φ ω₁ = φ ω₂)
    (hinj : ∀ ω₁ ω₂ : I → α, φ ω₁ = φ ω₂ → ∀ i ∈ S, ω₁ i = ω₂ i) :
    subsetEntropyReal q.toMeasure S = pmfShannonEntropyReal (q.map φ) := by
  classical
  obtain ⟨ω₀, _⟩ := q.support_nonempty
  let extend : (∀ _ : S, α) → (I → α) := fun u i ↦ if hi : i ∈ S then u ⟨i, hi⟩ else ω₀ i
  let ψ : (∀ _ : S, α) → γ := fun u ↦ φ (extend u)
  have hcomp : φ = ψ ∘ S.restrict := by
    ext ω
    exact hfactor ω (extend (S.restrict ω)) fun i hi ↦ by simp [extend, hi]
  have hψ_inj : Function.Injective ψ := by
    intro u₁ u₂ heq
    ext ⟨i, hi⟩
    have hval := hinj (extend u₁) (extend u₂) heq i hi
    simpa [extend, hi] using hval
  have hS_meas : Measurable (S.restrict : (I → α) → (∀ _ : S, α)) :=
    measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.val
  rw [subsetEntropyReal_eq_shannonEntropyReal, PMF.toMeasure_map S.restrict q hS_meas,
    shannonEntropyReal_toMeasure, hcomp, ← PMF.map_comp]
  exact (pmfShannonEntropyReal_map_of_injective (q.map S.restrict) hψ_inj).symm

private lemma subsetEntropyReal_map_comp {I J : Type*} [DecidableEq I]
    {α : Type*} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (p : PMF (I → α)) (g : J → I) (S : Finset J) :
    subsetEntropyReal (p.map fun ω j ↦ ω (g j)).toMeasure S =
      subsetEntropyReal p.toMeasure (S.image g) := by
  classical
  let φ : (I → α) → (∀ _ : S, α) := fun ω j ↦ ω (g j.val)
  have h1 : subsetEntropyReal (p.map fun ω j ↦ ω (g j)).toMeasure S =
      pmfShannonEntropyReal (p.map φ) := by
    have hS_meas : Measurable (S.restrict : (J → α) → (∀ _ : S, α)) :=
      measurable_pi_iff.mpr fun j ↦ measurable_pi_apply j.val
    rw [subsetEntropyReal_eq_shannonEntropyReal,
      PMF.toMeasure_map S.restrict (p.map fun ω j ↦ ω (g j)) hS_meas,
      shannonEntropyReal_toMeasure, PMF.map_comp]
    rfl
  have h2 : subsetEntropyReal p.toMeasure (S.image g) = pmfShannonEntropyReal (p.map φ) := by
    refine subsetEntropyReal_eq_pmfShannonEntropyReal_map p (S.image g) φ ?_ ?_
    · intro ω₁ ω₂ h
      ext ⟨j, hj⟩
      exact h (g j) (Finset.mem_image_of_mem g hj)
    · intro ω₁ ω₂ h i hi
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hi
      exact congrFun h ⟨j, hj⟩
  exact h1.trans h2.symm

private lemma IsPolymatroidRank.insert_add_insert_sub_nonneg {I : Type*} [DecidableEq I]
    {f : Finset I → ℝ} (hf : IsPolymatroidRank f) (i j : I) (K : Finset I) :
    0 ≤ f (insert i K) + f (insert j K) - f (insert i (insert j K)) - f K := by
  have hsub := hf.submodular (insert i K) (insert j K)
  have hunion : insert i K ∪ insert j K = insert i (insert j K) := by
    ext x
    simp only [Finset.mem_union, Finset.mem_insert]
    tauto
  have hinter : K ⊆ insert i K ∩ insert j K :=
    Finset.subset_inter (Finset.subset_insert i K) (Finset.subset_insert j K)
  have hmono := hf.mono hinter
  rw [hunion] at hsub
  linarith

private lemma cmi_nonneg_of_eq {f : Finset (Fin 5) → ℝ} (hf : IsPolymatroidRank f)
    {i j : Fin 5} {K A B C : Finset (Fin 5)}
    (hA : insert i K = A) (hB : insert j K = B) (hC : insert i (insert j K) = C) :
    0 ≤ f A + f B - f C - f K := by
  rw [← hA, ← hB, ← hC]
  exact IsPolymatroidRank.insert_add_insert_sub_nonneg hf i j K

/-- **Zhang–Yeung inequality on four finite-alphabet variables**: for any probability mass
function `p : PMF (Fin 4 → Fin n)` with coordinates `(0, 1, 2, 3) = (a, b, x, y)`,
`2 H(x) + 2 H(y) + H(a) + H(a, b) + 4 H(x, y, a) + H(x, y, b) ≤
3 H(x, y) + 3 H(x, a) + 3 H(y, a) + H(x, b) + H(y, b)`. -/
theorem zhangYeung_fin_four {n : ℕ} (p : PMF (Fin 4 → Fin n)) :
    2 * subsetEntropyReal p.toMeasure {2} + 2 * subsetEntropyReal p.toMeasure {3} +
      subsetEntropyReal p.toMeasure {0} + subsetEntropyReal p.toMeasure {0, 1} +
      4 * subsetEntropyReal p.toMeasure {2, 3, 0} +
      subsetEntropyReal p.toMeasure {2, 3, 1} ≤
    3 * subsetEntropyReal p.toMeasure {2, 3} + 3 * subsetEntropyReal p.toMeasure {2, 0} +
      3 * subsetEntropyReal p.toMeasure {3, 0} + subsetEntropyReal p.toMeasure {2, 1} +
      subsetEntropyReal p.toMeasure {3, 1} := by
  let p₃ : PMF (Fin n × Fin n × (Fin n × Fin n)) := p.map fun ω ↦ (ω 0, ω 1, (ω 2, ω 3))
  let q₄ : PMF (Fin n × Fin n × (Fin n × Fin n) × Fin n) := condCopyFourPMF p₃
  let e₅ : (Fin n × Fin n × (Fin n × Fin n) × Fin n) ≃ (Fin 5 → Fin n) :=
    { toFun := fun z ↦ ![z.1, z.2.1, z.2.2.1.1, z.2.2.1.2, z.2.2.2]
      invFun := fun ω ↦ (ω 0, ω 1, (ω 2, ω 3), ω 4)
      left_inv := fun _ ↦ rfl
      right_inv := fun ω ↦ by ext k; fin_cases k <;> rfl }
  let q : PMF (Fin 5 → Fin n) := q₄.map e₅
  let f : Finset (Fin 5) → ℝ := subsetEntropyReal q.toMeasure
  have hf : IsPolymatroidRank f := isPolymatroidRank_subsetEntropyReal q.toMeasure
  have hI1 := cmi_nonneg_of_eq hf (i := 2) (j := 4) (K := {0, 1, 3})
    (A := {0, 1, 2, 3}) (B := {0, 1, 3, 4}) (C := {0, 1, 2, 3, 4})
    (by decide) (by decide) (by decide)
  have hI2 := cmi_nonneg_of_eq hf (i := 1) (j := 4) (K := {3})
    (A := {1, 3}) (B := {3, 4}) (C := {1, 3, 4})
    (by decide) (by decide) (by decide)
  have hI3 := cmi_nonneg_of_eq hf (i := 1) (j := 4) (K := {2})
    (A := {1, 2}) (B := {2, 4}) (C := {1, 2, 4})
    (by decide) (by decide) (by decide)
  have hI4 := cmi_nonneg_of_eq hf (i := 0) (j := 1) (K := {4})
    (A := {0, 4}) (B := {1, 4}) (C := {0, 1, 4})
    (by decide) (by decide) (by decide)
  have hI5 := cmi_nonneg_of_eq hf (i := 2) (j := 3) (K := {1, 4})
    (A := {1, 2, 4}) (B := {1, 3, 4}) (C := {1, 2, 3, 4})
    (by decide) (by decide) (by decide)
  have hI6 := cmi_nonneg_of_eq hf (i := 2) (j := 3) (K := {0, 4})
    (A := {0, 2, 4}) (B := {0, 3, 4}) (C := {0, 2, 3, 4})
    (by decide) (by decide) (by decide)
  have hI7 := cmi_nonneg_of_eq hf (i := 3) (j := 4) (K := {0, 1})
    (A := {0, 1, 3}) (B := {0, 1, 4}) (C := {0, 1, 3, 4})
    (by decide) (by decide) (by decide)
  have hI8 := cmi_nonneg_of_eq hf (i := 0) (j := 4) (K := {2})
    (A := {0, 2}) (B := {2, 4}) (C := {0, 2, 4})
    (by decide) (by decide) (by decide)
  have hI9 := cmi_nonneg_of_eq hf (i := 0) (j := 4) (K := {3})
    (A := {0, 3}) (B := {3, 4}) (C := {0, 3, 4})
    (by decide) (by decide) (by decide)
  have hp_cast : ∀ S : Finset (Fin 4),
      subsetEntropyReal p.toMeasure S = f (S.image Fin.castSucc) := fun S ↦ by
    have hmap_cast : q.map (fun ω : Fin 5 → Fin n ↦ fun k : Fin 4 ↦ ω k.castSucc) = p := by
      let e₄ : (Fin n × Fin n × (Fin n × Fin n)) ≃ (Fin 4 → Fin n) :=
        { toFun := fun z ↦ ![z.1, z.2.1, z.2.2.1, z.2.2.2]
          invFun := fun ω ↦ (ω 0, ω 1, (ω 2, ω 3))
          left_inv := fun _ ↦ rfl
          right_inv := fun ω ↦ by ext k; fin_cases k <;> rfl }
      have hcomp1 : (fun ω : Fin 5 → Fin n ↦ fun k : Fin 4 ↦ ω k.castSucc) ∘ e₅ =
          e₄ ∘ (fun z ↦ (z.1, z.2.1, z.2.2.1)) := by
        ext z k
        fin_cases k <;> rfl
      rw [show q = q₄.map e₅ from rfl, PMF.map_comp, hcomp1, ← PMF.map_comp,
        condCopyFourPMF_map_fst p₃, show p₃ = p.map e₄.symm from rfl, PMF.map_comp]
      have hid : e₄ ∘ e₄.symm = id := funext fun ω ↦ by ext k; fin_cases k <;> rfl
      rw [hid, PMF.map_id]
    calc
      subsetEntropyReal p.toMeasure S
        = subsetEntropyReal (q.map fun ω k ↦ ω k.castSucc).toMeasure S := by rw [hmap_cast]
      _ = f (S.image Fin.castSucc) := subsetEntropyReal_map_comp q Fin.castSucc S
  have hf_all : f {0, 1, 2, 3, 4} = pmfShannonEntropyReal q₄ := by
    have hmap_all : q.map (fun ω : Fin 5 → Fin n ↦ (ω 0, ω 1, (ω 2, ω 3), ω 4)) = q₄ := by
      rw [show q = q₄.map e₅ from rfl, PMF.map_comp]
      exact q₄.map_id
    rw [← hmap_all]
    refine subsetEntropyReal_eq_pmfShannonEntropyReal_map q {0, 1, 2, 3, 4}
        (fun ω ↦ (ω 0, ω 1, (ω 2, ω 3), ω 4)) ?_ ?_
    · intro ω₁ ω₂ h
      rw [h 0 (by decide), h 1 (by decide), h 2 (by decide), h 3 (by decide), h 4 (by decide)]
    · intro ω₁ ω₂ h i _
      simp only [Prod.mk.injEq] at h
      rcases h with ⟨h0, h1, ⟨h2, h3⟩, h4⟩
      fin_cases i <;> assumption
  have hf_0123 : f {0, 1, 2, 3} = pmfShannonEntropyReal p₃ := by
    have h0123 : ({0, 1, 2, 3} : Finset (Fin 4)).image Fin.castSucc = {0, 1, 2, 3} := by decide
    rw [← h0123, ← hp_cast {0, 1, 2, 3}]
    refine subsetEntropyReal_eq_pmfShannonEntropyReal_map p {0, 1, 2, 3}
        (fun ω ↦ (ω 0, ω 1, (ω 2, ω 3))) ?_ ?_
    · intro ω₁ ω₂ h
      rw [h 0 (by decide), h 1 (by decide), h 2 (by decide), h 3 (by decide)]
    · intro ω₁ ω₂ h i _
      simp only [Prod.mk.injEq] at h
      rcases h with ⟨h0, h1, h2, h3⟩
      fin_cases i <;> assumption
  have hf_023 : f {0, 2, 3} = pmfShannonEntropyReal (p₃.map fun z ↦ (z.1, z.2.2)) := by
    rw [show p₃.map (fun z ↦ (z.1, z.2.2)) = p.map (fun ω ↦ (ω 0, (ω 2, ω 3))) by
      rw [PMF.map_comp]; rfl]
    have h023 : ({0, 2, 3} : Finset (Fin 4)).image Fin.castSucc = {0, 2, 3} := by decide
    rw [← h023, ← hp_cast {0, 2, 3}]
    refine subsetEntropyReal_eq_pmfShannonEntropyReal_map p {0, 2, 3}
        (fun ω ↦ (ω 0, (ω 2, ω 3))) ?_ ?_
    · intro ω₁ ω₂ h
      rw [h 0 (by decide), h 2 (by decide), h 3 (by decide)]
    · intro ω₁ ω₂ h i hi
      simp only [Prod.mk.injEq] at h
      rcases h with ⟨h0, h2, h3⟩
      fin_cases i <;> first | exact h0 | exact h2 | exact h3 | exact absurd hi (by decide)
  have hf_123 : f {1, 2, 3} = pmfShannonEntropyReal (p₃.map fun z ↦ (z.2.1, z.2.2)) := by
    rw [show p₃.map (fun z ↦ (z.2.1, z.2.2)) = p.map (fun ω ↦ (ω 1, (ω 2, ω 3))) by
      rw [PMF.map_comp]; rfl]
    have h123 : ({1, 2, 3} : Finset (Fin 4)).image Fin.castSucc = {1, 2, 3} := by decide
    rw [← h123, ← hp_cast {1, 2, 3}]
    refine subsetEntropyReal_eq_pmfShannonEntropyReal_map p {1, 2, 3}
        (fun ω ↦ (ω 1, (ω 2, ω 3))) ?_ ?_
    · intro ω₁ ω₂ h
      rw [h 1 (by decide), h 2 (by decide), h 3 (by decide)]
    · intro ω₁ ω₂ h i hi
      simp only [Prod.mk.injEq] at h
      rcases h with ⟨h1, h2, h3⟩
      fin_cases i <;> first | exact h1 | exact h2 | exact h3 | exact absurd hi (by decide)
  have hf_23 : f {2, 3} = pmfShannonEntropyReal (p₃.map fun z ↦ z.2.2) := by
    rw [show p₃.map (fun z ↦ z.2.2) = p.map (fun ω ↦ (ω 2, ω 3)) by
      rw [PMF.map_comp]; rfl]
    have h23 : ({2, 3} : Finset (Fin 4)).image Fin.castSucc = {2, 3} := by decide
    rw [← h23, ← hp_cast {2, 3}]
    refine subsetEntropyReal_eq_pmfShannonEntropyReal_map p {2, 3}
        (fun ω ↦ (ω 2, ω 3)) ?_ ?_
    · intro ω₁ ω₂ h
      rw [h 2 (by decide), h 3 (by decide)]
    · intro ω₁ ω₂ h i hi
      simp only [Prod.mk.injEq] at h
      rcases h with ⟨h2, h3⟩
      fin_cases i <;> first | exact h2 | exact h3 | exact absurd hi (by decide)
  have hf_0234 : f {0, 2, 3, 4} = 2 * f {0, 2, 3} - f {2, 3} := by
    have hq_sub : q.map (fun ω ↦ (ω 0, (ω 2, ω 3), ω 4)) =
        q₄.map (fun z ↦ (z.1, z.2.2.1, z.2.2.2)) := by
      rw [show q = q₄.map e₅ from rfl, PMF.map_comp]
      rfl
    have h0234 : f {0, 2, 3, 4} =
        pmfShannonEntropyReal (q.map fun ω ↦ (ω 0, (ω 2, ω 3), ω 4)) := by
      refine subsetEntropyReal_eq_pmfShannonEntropyReal_map q {0, 2, 3, 4}
          (fun ω ↦ (ω 0, (ω 2, ω 3), ω 4)) ?_ ?_
      · intro ω₁ ω₂ h
        rw [h 0 (by decide), h 2 (by decide), h 3 (by decide), h 4 (by decide)]
      · intro ω₁ ω₂ h i hi
        simp only [Prod.mk.injEq] at h
        rcases h with ⟨h0, ⟨h2, h3⟩, h4⟩
        fin_cases i <;>
          first | exact h0 | exact h2 | exact h3 | exact h4 | exact absurd hi (by decide)
    have hsnd_p3 : (p₃.map fun z ↦ (z.1, z.2.2)).map Prod.snd = p₃.map fun z ↦ z.2.2 := by
      rw [PMF.map_comp]
      rfl
    rw [h0234, hq_sub, condCopyFourPMF_map_copy_fst p₃, pmfShannonEntropyReal_condCopyPMF,
      hsnd_p3, hf_023, hf_23]
  have hf_1234 : f {1, 2, 3, 4} = f {1, 2, 3} + f {0, 2, 3} - f {2, 3} := by
    have hq_sub : q.map (fun ω ↦ (ω 1, (ω 2, ω 3), ω 4)) =
        q₄.map (fun z ↦ (z.2.1, z.2.2.1, z.2.2.2)) := by
      rw [show q = q₄.map e₅ from rfl, PMF.map_comp]
      rfl
    have h1234 : f {1, 2, 3, 4} =
        pmfShannonEntropyReal (q.map fun ω ↦ (ω 1, (ω 2, ω 3), ω 4)) := by
      refine subsetEntropyReal_eq_pmfShannonEntropyReal_map q {1, 2, 3, 4}
          (fun ω ↦ (ω 1, (ω 2, ω 3), ω 4)) ?_ ?_
      · intro ω₁ ω₂ h
        rw [h 1 (by decide), h 2 (by decide), h 3 (by decide), h 4 (by decide)]
      · intro ω₁ ω₂ h i hi
        simp only [Prod.mk.injEq] at h
        rcases h with ⟨h1, ⟨h2, h3⟩, h4⟩
        fin_cases i <;>
          first | exact h1 | exact h2 | exact h3 | exact h4 | exact absurd hi (by decide)
    rw [h1234, hq_sub, condCopyFourPMF_map_copy_snd p₃, hf_123, hf_023, hf_23]
  have hf_01234 : f {0, 1, 2, 3, 4} = f {0, 1, 2, 3} + f {0, 2, 3} - f {2, 3} := by
    rw [hf_all, pmfShannonEntropyReal_condCopyFourPMF p₃, hf_0123, hf_023, hf_23]
  have hcopy_eq : q.map (fun ω ↦ (ω 4, (ω 2, ω 3))) = p.map (fun ω ↦ (ω 0, (ω 2, ω 3))) := by
    have h1 : q.map (fun ω ↦ (ω 4, (ω 2, ω 3))) = q₄.map (fun z ↦ (z.2.2.2, z.2.2.1)) := by
      rw [show q = q₄.map e₅ from rfl, PMF.map_comp]
      rfl
    have h2 : p₃.map (fun z ↦ (z.1, z.2.2)) = p.map (fun ω ↦ (ω 0, (ω 2, ω 3))) := by
      rw [PMF.map_comp]
      rfl
    rw [h1, condCopyFourPMF_map_thd p₃, h2]
  have hf_4 : f {4} = f {0} := by
    have h0 : ({0} : Finset (Fin 4)).image Fin.castSucc = {0} := by decide
    have hq4 : f {4} = pmfShannonEntropyReal (q.map fun ω ↦ ω 4) := by
      refine subsetEntropyReal_eq_pmfShannonEntropyReal_map q {4} (fun ω ↦ ω 4) ?_ ?_
      · intro ω₁ ω₂ h
        exact h 4 (by decide)
      · intro ω₁ ω₂ h i hi
        fin_cases i <;> first | exact h | exact absurd hi (by decide)
    have hp0 : f {0} = pmfShannonEntropyReal (p.map fun ω ↦ ω 0) := by
      rw [← h0, ← hp_cast {0}]
      refine subsetEntropyReal_eq_pmfShannonEntropyReal_map p {0} (fun ω ↦ ω 0) ?_ ?_
      · intro ω₁ ω₂ h
        exact h 0 (by decide)
      · intro ω₁ ω₂ h i hi
        fin_cases i <;> first | exact h | exact absurd hi (by decide)
    have h1 : (q.map fun ω ↦ (ω 4, (ω 2, ω 3))).map Prod.fst = q.map (fun ω ↦ ω 4) := by
      rw [PMF.map_comp]
      rfl
    have h2 : (p.map fun ω ↦ (ω 0, (ω 2, ω 3))).map Prod.fst = p.map (fun ω ↦ ω 0) := by
      rw [PMF.map_comp]
      rfl
    have hmap4 : q.map (fun ω ↦ ω 4) = p.map (fun ω ↦ ω 0) := by
      rw [← h1, ← h2, hcopy_eq]
    rw [hq4, hp0, hmap4]
  have hf_24 : f {2, 4} = f {0, 2} := by
    have h02 : ({0, 2} : Finset (Fin 4)).image Fin.castSucc = {0, 2} := by decide
    have hq24 : f {2, 4} = pmfShannonEntropyReal (q.map fun ω ↦ (ω 4, ω 2)) := by
      refine subsetEntropyReal_eq_pmfShannonEntropyReal_map q {2, 4} (fun ω ↦ (ω 4, ω 2)) ?_ ?_
      · intro ω₁ ω₂ h
        rw [h 4 (by decide), h 2 (by decide)]
      · intro ω₁ ω₂ h i hi
        simp only [Prod.mk.injEq] at h
        rcases h with ⟨h4, h2⟩
        fin_cases i <;> first | exact h2 | exact h4 | exact absurd hi (by decide)
    have hp02 : f {0, 2} = pmfShannonEntropyReal (p.map fun ω ↦ (ω 0, ω 2)) := by
      rw [← h02, ← hp_cast {0, 2}]
      refine subsetEntropyReal_eq_pmfShannonEntropyReal_map p {0, 2} (fun ω ↦ (ω 0, ω 2)) ?_ ?_
      · intro ω₁ ω₂ h
        rw [h 0 (by decide), h 2 (by decide)]
      · intro ω₁ ω₂ h i hi
        simp only [Prod.mk.injEq] at h
        rcases h with ⟨h0, h2⟩
        fin_cases i <;> first | exact h0 | exact h2 | exact absurd hi (by decide)
    have h1 : (q.map fun ω ↦ (ω 4, (ω 2, ω 3))).map (fun u ↦ (u.1, u.2.1)) =
        q.map (fun ω ↦ (ω 4, ω 2)) := by
      rw [PMF.map_comp]
      rfl
    have h2 : (p.map fun ω ↦ (ω 0, (ω 2, ω 3))).map (fun u ↦ (u.1, u.2.1)) =
        p.map (fun ω ↦ (ω 0, ω 2)) := by
      rw [PMF.map_comp]
      rfl
    have hmap24 : q.map (fun ω ↦ (ω 4, ω 2)) = p.map (fun ω ↦ (ω 0, ω 2)) := by
      rw [← h1, ← h2, hcopy_eq]
    rw [hq24, hp02, hmap24]
  have hf_34 : f {3, 4} = f {0, 3} := by
    have h03 : ({0, 3} : Finset (Fin 4)).image Fin.castSucc = {0, 3} := by decide
    have hq34 : f {3, 4} = pmfShannonEntropyReal (q.map fun ω ↦ (ω 4, ω 3)) := by
      refine subsetEntropyReal_eq_pmfShannonEntropyReal_map q {3, 4} (fun ω ↦ (ω 4, ω 3)) ?_ ?_
      · intro ω₁ ω₂ h
        rw [h 4 (by decide), h 3 (by decide)]
      · intro ω₁ ω₂ h i hi
        simp only [Prod.mk.injEq] at h
        rcases h with ⟨h4, h3⟩
        fin_cases i <;> first | exact h3 | exact h4 | exact absurd hi (by decide)
    have hp03 : f {0, 3} = pmfShannonEntropyReal (p.map fun ω ↦ (ω 0, ω 3)) := by
      rw [← h03, ← hp_cast {0, 3}]
      refine subsetEntropyReal_eq_pmfShannonEntropyReal_map p {0, 3} (fun ω ↦ (ω 0, ω 3)) ?_ ?_
      · intro ω₁ ω₂ h
        rw [h 0 (by decide), h 3 (by decide)]
      · intro ω₁ ω₂ h i hi
        simp only [Prod.mk.injEq] at h
        rcases h with ⟨h0, h3⟩
        fin_cases i <;> first | exact h0 | exact h3 | exact absurd hi (by decide)
    have h1 : (q.map fun ω ↦ (ω 4, (ω 2, ω 3))).map (fun u ↦ (u.1, u.2.2)) =
        q.map (fun ω ↦ (ω 4, ω 3)) := by
      rw [PMF.map_comp]
      rfl
    have h2 : (p.map fun ω ↦ (ω 0, (ω 2, ω 3))).map (fun u ↦ (u.1, u.2.2)) =
        p.map (fun ω ↦ (ω 0, ω 3)) := by
      rw [PMF.map_comp]
      rfl
    have hmap34 : q.map (fun ω ↦ (ω 4, ω 3)) = p.map (fun ω ↦ (ω 0, ω 3)) := by
      rw [← h1, ← h2, hcopy_eq]
    rw [hq34, hp03, hmap34]
  have hineq_f :
      2 * f {2} + 2 * f {3} + f {0} + f {0, 1} + 4 * f {0, 2, 3} + f {1, 2, 3} ≤
      3 * f {2, 3} + 3 * f {0, 2} + 3 * f {0, 3} + f {1, 2} + f {1, 3} := by
    linarith
  have hi2 : ({2} : Finset (Fin 4)).image Fin.castSucc = {2} := by decide
  have hi3 : ({3} : Finset (Fin 4)).image Fin.castSucc = {3} := by decide
  have hi0 : ({0} : Finset (Fin 4)).image Fin.castSucc = {0} := by decide
  have hi01 : ({0, 1} : Finset (Fin 4)).image Fin.castSucc = {0, 1} := by decide
  have hi230 : ({2, 3, 0} : Finset (Fin 4)).image Fin.castSucc = {0, 2, 3} := by decide
  have hi231 : ({2, 3, 1} : Finset (Fin 4)).image Fin.castSucc = {1, 2, 3} := by decide
  have hi23 : ({2, 3} : Finset (Fin 4)).image Fin.castSucc = {2, 3} := by decide
  have hi20 : ({2, 0} : Finset (Fin 4)).image Fin.castSucc = {0, 2} := by decide
  have hi30 : ({3, 0} : Finset (Fin 4)).image Fin.castSucc = {0, 3} := by decide
  have hi21 : ({2, 1} : Finset (Fin 4)).image Fin.castSucc = {1, 2} := by decide
  have hi31 : ({3, 1} : Finset (Fin 4)).image Fin.castSucc = {1, 3} := by decide
  rw [hp_cast {2}, hp_cast {3}, hp_cast {0}, hp_cast {0, 1}, hp_cast {2, 3, 0},
    hp_cast {2, 3, 1}, hp_cast {2, 3}, hp_cast {2, 0}, hp_cast {3, 0}, hp_cast {2, 1},
    hp_cast {3, 1}, hi2, hi3, hi0, hi01, hi230, hi231, hi23, hi20, hi30, hi21, hi31]
  exact hineq_f

/-- **Zhang–Yeung non-Shannon information inequality**: for any entropic polymatroid rank
function `h : Finset I → ℝ` and any four (not necessarily distinct) elements `a, b, x, y : I`,
`2 * h {x} + 2 * h {y} + h {a} + h {a, b} + 4 * h {x, y, a} + h {x, y, b} ≤
3 * h {x, y} + 3 * h {x, a} + 3 * h {y, a} + h {x, b} + h {y, b}`. -/
theorem zhangYeung_ineq {I : Type*} [DecidableEq I] {h : Finset I → ℝ}
    (hh : IsEntropicRank h) (a b x y : I) :
    2 * h {x} + 2 * h {y} + h {a} + h {a, b} + 4 * h {x, y, a} + h {x, y, b} ≤
      3 * h {x, y} + 3 * h {x, a} + 3 * h {y, a} + h {x, b} + h {y, b} := by
  obtain ⟨n, _, p, hp⟩ := isEntropicRank_iff.mp hh
  let g : Fin 4 → I := ![a, b, x, y]
  let p₄ : PMF (Fin 4 → Fin n) := p.map (fun ω k ↦ ω (g k))
  have hzy := zhangYeung_fin_four p₄
  have himg : ∀ S : Finset (Fin 4), subsetEntropyReal p₄.toMeasure S = h (S.image g) := fun S ↦ by
    rw [hp (S.image g)]
    exact subsetEntropyReal_map_comp p g S
  simp_rw [himg, Finset.image_insert, Finset.image_singleton] at hzy
  simpa [g] using hzy

end ZhangYeungInequality

/-! ### Non-entropic polymatroid separation witness on four variables -/

section SeparationWitness

private def baseCardRank (k : ℕ) : ℕ :=
  if k = 0 then 0 else if k = 1 then 2 else if k = 2 then 3 else 4

private def witnessRankNat (S : Finset (Fin 4)) : ℕ :=
  baseCardRank S.card + if S = {0, 1} then 1 else 0

private lemma baseCardRank_mono {a b : ℕ} (hab : a ≤ b) :
    baseCardRank a ≤ baseCardRank b := by
  dsimp only [baseCardRank]
  split_ifs <;> omega

private lemma baseCardRank_submod {u i s t : ℕ} (his : i ≤ s) (hit : i ≤ t)
    (hsu : s ≤ u) (hsum : u + i = s + t) :
    baseCardRank u + baseCardRank i ≤ baseCardRank s + baseCardRank t := by
  dsimp only [baseCardRank]
  split_ifs <;> omega

private lemma baseCardRank_slack_inter {u i s t : ℕ} (hi : i = 2)
    (hsum : u + i = s + t) (hs : 3 ≤ s) (ht : 3 ≤ t) :
    baseCardRank u + baseCardRank i + 1 ≤ baseCardRank s + baseCardRank t := by
  dsimp only [baseCardRank]
  split_ifs <;> omega

private lemma baseCardRank_slack_union {u i s t : ℕ} (hu : u = 2)
    (hsum : u + i = s + t) (hs : s < 2) (ht : t < 2) :
    baseCardRank u + baseCardRank i + 1 ≤ baseCardRank s + baseCardRank t := by
  dsimp only [baseCardRank]
  split_ifs <;> omega

private lemma ite_one_zero_eq_one {P : Prop} [Decidable P] (h : P) :
    (if P then (1 : ℕ) else 0) = 1 :=
  ite_eq_left_iff.mpr fun hn ↦ False.elim (hn h)

private lemma ite_one_zero_eq_zero {P : Prop} [Decidable P] (h : ¬ P) :
    (if P then (1 : ℕ) else 0) = 0 :=
  ite_eq_right_iff.mpr fun hp ↦ False.elim (h hp)

private lemma witnessRankNat_mono : Monotone witnessRankNat := by
  intro A B hAB
  dsimp only [witnessRankNat]
  have hcard : A.card ≤ B.card := Finset.card_le_card hAB
  have hbase := baseCardRank_mono hcard
  by_cases hA : A = {0, 1}
  · have hA_card : A.card = 2 := by rw [hA]; decide
    have h2 : 2 ≤ B.card := hA_card ▸ hcard
    rcases eq_or_lt_of_le h2 with hB2 | hB3
    · have hBeq : B = {0, 1} := by
        have hsub : ({0, 1} : Finset (Fin 4)) ⊆ B := hA ▸ hAB
        exact (Finset.eq_of_subset_of_card_le hsub (by simp [hB2.symm])).symm
      rw [ite_one_zero_eq_one hA, ite_one_zero_eq_one hBeq, hA_card, ← hB2]
    · have hbase_strict : baseCardRank A.card + 1 ≤ baseCardRank B.card := by
        rw [hA_card]
        dsimp only [baseCardRank]
        split_ifs <;> omega
      rw [ite_one_zero_eq_one hA]
      omega
  · rw [ite_one_zero_eq_zero hA, add_zero]
    omega

private lemma witnessRankNat_submod (S T : Finset (Fin 4)) :
    witnessRankNat (S ∪ T) + witnessRankNat (S ∩ T) ≤ witnessRankNat S + witnessRankNat T := by
  dsimp only [witnessRankNat]
  have hsum : (S ∪ T).card + (S ∩ T).card = S.card + T.card :=
    Finset.card_union_add_card_inter S T
  have his : (S ∩ T).card ≤ S.card := Finset.card_le_card Finset.inter_subset_left
  have hit : (S ∩ T).card ≤ T.card := Finset.card_le_card Finset.inter_subset_right
  have hsu : S.card ≤ (S ∪ T).card := Finset.card_le_card Finset.subset_union_left
  have htu : T.card ≤ (S ∪ T).card := Finset.card_le_card Finset.subset_union_right
  have hbase := baseCardRank_submod his hit hsu hsum
  have h01_card : ({0, 1} : Finset (Fin 4)).card = 2 := by decide
  by_cases hST : S = {0, 1} ∧ T = {0, 1}
  · rcases hST with ⟨rfl, rfl⟩
    simp
  · by_cases hInter : S ∩ T = {0, 1}
    · have hi2 : (S ∩ T).card = 2 := hInter ▸ h01_card
      by_cases hS : S = {0, 1}
      · have hTne : T ≠ {0, 1} := fun hT ↦ hST ⟨hS, hT⟩
        have hT_gt : 2 < T.card := lt_of_le_of_ne (hi2 ▸ hit) fun hT2 ↦
          hTne (Finset.eq_of_subset_of_card_le (hInter ▸ Finset.inter_subset_right)
            (by rw [h01_card, ← hT2])).symm
        have hU_gt : 2 < (S ∪ T).card := lt_of_lt_of_le hT_gt htu
        have hUne : S ∪ T ≠ {0, 1} := fun hU ↦ hU_gt.ne' (hU ▸ h01_card)
        rw [ite_one_zero_eq_zero hUne, ite_one_zero_eq_one hInter,
          ite_one_zero_eq_one hS, ite_one_zero_eq_zero hTne]
        omega
      · by_cases hT : T = {0, 1}
        · have hS_gt : 2 < S.card := lt_of_le_of_ne (hi2 ▸ his) fun hS2 ↦
            hS (Finset.eq_of_subset_of_card_le (hInter ▸ Finset.inter_subset_left)
              (by rw [h01_card, ← hS2])).symm
          have hU_gt : 2 < (S ∪ T).card := lt_of_lt_of_le hS_gt hsu
          have hUne : S ∪ T ≠ {0, 1} := fun hU ↦ hU_gt.ne' (hU ▸ h01_card)
          rw [ite_one_zero_eq_zero hUne, ite_one_zero_eq_one hInter,
            ite_one_zero_eq_zero hS, ite_one_zero_eq_one hT]
          omega
        · have hS_ge : 3 ≤ S.card := by
            have hlt : 2 < S.card := lt_of_le_of_ne (hi2 ▸ his) fun hS2 ↦
              hS (Finset.eq_of_subset_of_card_le (hInter ▸ Finset.inter_subset_left)
                (by rw [h01_card, ← hS2])).symm
            omega
          have hT_ge : 3 ≤ T.card := by
            have hlt : 2 < T.card := lt_of_le_of_ne (hi2 ▸ hit) fun hT2 ↦
              hT (Finset.eq_of_subset_of_card_le (hInter ▸ Finset.inter_subset_right)
                (by rw [h01_card, ← hT2])).symm
            omega
          have hU_gt : 2 < (S ∪ T).card := by omega
          have hUne : S ∪ T ≠ {0, 1} := fun hU ↦ hU_gt.ne' (hU ▸ h01_card)
          have hslack := baseCardRank_slack_inter hi2 hsum hS_ge hT_ge
          rw [ite_one_zero_eq_zero hUne, ite_one_zero_eq_one hInter,
            ite_one_zero_eq_zero hS, ite_one_zero_eq_zero hT]
          omega
    · by_cases hUnion : S ∪ T = {0, 1}
      · have hu2 : (S ∪ T).card = 2 := hUnion ▸ h01_card
        by_cases hS : S = {0, 1}
        · rw [ite_one_zero_eq_one hUnion, ite_one_zero_eq_zero hInter, ite_one_zero_eq_one hS]
          omega
        · by_cases hT : T = {0, 1}
          · rw [ite_one_zero_eq_one hUnion, ite_one_zero_eq_zero hInter,
              ite_one_zero_eq_zero hS, ite_one_zero_eq_one hT]
            omega
          · have hS_lt : S.card < 2 := lt_of_le_of_ne (hu2 ▸ hsu) fun hS2 ↦
              hS (Finset.eq_of_subset_of_card_le (Finset.subset_union_left.trans_eq hUnion)
                (by rw [h01_card, ← hS2]))
            have hT_lt : T.card < 2 := lt_of_le_of_ne (hu2 ▸ htu) fun hT2 ↦
              hT (Finset.eq_of_subset_of_card_le (Finset.subset_union_right.trans_eq hUnion)
                (by rw [h01_card, ← hT2]))
            have hslack := baseCardRank_slack_union hu2 hsum hS_lt hT_lt
            rw [ite_one_zero_eq_one hUnion, ite_one_zero_eq_zero hInter,
              ite_one_zero_eq_zero hS, ite_one_zero_eq_zero hT]
            omega
      · rw [ite_one_zero_eq_zero hUnion, ite_one_zero_eq_zero hInter]
        omega

/-- **Non-entropic polymatroid separation witness on `Fin 4`**: the Vamos-type rank function on
`Fin 4` taking values `0` on `∅`, `2` on singletons, `4` on `{0, 1}`, `3` on all other pairs,
and `4` on subsets of size `≥ 3` is a polymatroid rank function that violates the Zhang–Yeung
inequality (`34 ≰ 33`) and is therefore not entropic. -/
theorem exists_fin_four_isPolymatroidRank_not_isEntropicRank :
    ∃ f : Finset (Fin 4) → ℝ, IsPolymatroidRank f ∧ ¬ IsEntropicRank f := by
  let f : Finset (Fin 4) → ℝ := fun S ↦ (witnessRankNat S : ℝ)
  have hf_poly : IsPolymatroidRank f := by
    refine ⟨?_, fun A B hAB ↦ ?_, fun S T ↦ ?_⟩
    · simp [f, show witnessRankNat ∅ = 0 by decide]
    · exact Nat.cast_le.mpr (witnessRankNat_mono hAB)
    · simpa [f] using Nat.cast_le.mpr (witnessRankNat_submod S T)
  refine ⟨f, hf_poly, fun hent ↦ ?_⟩
  have hzy := zhangYeung_ineq hent (0 : Fin 4) 1 2 3
  have h2 : f {2} = 2 := by simp [f, show witnessRankNat {2} = 2 by decide]
  have h3 : f {3} = 2 := by simp [f, show witnessRankNat {3} = 2 by decide]
  have h0 : f {0} = 2 := by simp [f, show witnessRankNat {0} = 2 by decide]
  have h01 : f {0, 1} = 4 := by simp [f, show witnessRankNat {0, 1} = 4 by decide]
  have h230 : f {2, 3, 0} = 4 := by simp [f, show witnessRankNat {2, 3, 0} = 4 by decide]
  have h231 : f {2, 3, 1} = 4 := by simp [f, show witnessRankNat {2, 3, 1} = 4 by decide]
  have h23 : f {2, 3} = 3 := by simp [f, show witnessRankNat {2, 3} = 3 by decide]
  have h20 : f {2, 0} = 3 := by simp [f, show witnessRankNat {2, 0} = 3 by decide]
  have h30 : f {3, 0} = 3 := by simp [f, show witnessRankNat {3, 0} = 3 by decide]
  have h21 : f {2, 1} = 3 := by simp [f, show witnessRankNat {2, 1} = 3 by decide]
  have h31 : f {3, 1} = 3 := by simp [f, show witnessRankNat {3, 1} = 3 by decide]
  rw [h2, h3, h0, h01, h230, h231, h23, h20, h30, h21, h31] at hzy
  norm_num at hzy

end SeparationWitness

end

end

end PaperLib.InformationTheory
