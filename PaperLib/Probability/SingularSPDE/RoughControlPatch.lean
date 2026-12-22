module

public import PaperLib.Probability.SingularSPDE.RoughTensorAlgebra

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.Order.IntermediateValue

/-!
# Subinterval $p$-Variation, Controls, and Chen Multiplicative Patching

Under standard Lean axioms, analytic control and Chen patching machinery for rough paths:

- Subinterval $q$-variation `ePVarOn` / `pVarOn`, superadditivity `(pVarOn q X s u)^q +
  (pVarOn q X u t)^q ≤ (pVarOn q X s t)^q`, and comparison against abstract controls
  `IsControlOn`.
- Greedy control partitions (`exists_greedy_control_partition`) via the intermediate value
  theorem, plus the small-interior-pair lemma `exists_interior_small_control`.
- Chen multiplicative patching for both a single rough path (`pVarOn_chen_patch`) and the
  difference of two rough paths (`pVarOn_sub_chen_patch`).

## Main declarations

- `ProbabilityTheory.ePVarOn`, `ProbabilityTheory.pVarOn`, `ProbabilityTheory.ePVarOn_eq_ePVar`,
  `ProbabilityTheory.ePVarOn_rpow_add_le`, `ProbabilityTheory.IsControlOn`,
  `ProbabilityTheory.isControlOn_pVarOn_rpow`.
- `ProbabilityTheory.exists_interior_small_control`,
  `ProbabilityTheory.exists_greedy_control_partition`.
- `ProbabilityTheory.pVarOn_chen_patch`, `ProbabilityTheory.pVarOn_sub_chen_patch`.
-/

@[expose] public section

open Filter Finset Real
open scoped Topology ENNReal

namespace ProbabilityTheory


section SubintervalPVar
variable {E : Type*} [SeminormedAddCommGroup E]

/-- Extended $q$-variation semi-norm of $X : \mathbb{R}^2 \to E$ on the interval $[s, t]$. -/
noncomputable def ePVarOn (q : ℝ) (X : ℝ → ℝ → E) (s t : ℝ) : ℝ≥0∞ :=
  (⨆ (m : ℕ) (u : Fin (m + 1) → ℝ) (_ : Monotone u) (_ : ∀ i, u i ∈ Set.Icc s t),
    ∑ i : Fin m, (‖X (u i.castSucc) (u i.succ)‖ₑ) ^ q) ^ q⁻¹

lemma ePVarOn_def (q : ℝ) (X : ℝ → ℝ → E) (s t : ℝ) :
    ePVarOn q X s t =
      (⨆ (m : ℕ) (u : Fin (m + 1) → ℝ) (_ : Monotone u) (_ : ∀ i, u i ∈ Set.Icc s t),
        ∑ i : Fin m, (‖X (u i.castSucc) (u i.succ)‖ₑ) ^ q) ^ q⁻¹ := rfl

/-- Real-valued $q$-variation semi-norm of $X : \mathbb{R}^2 \to E$ on $[s, t]$. -/
noncomputable def pVarOn (q : ℝ) (X : ℝ → ℝ → E) (s t : ℝ) : ℝ :=
  (ePVarOn q X s t).toReal

lemma pVarOn_def (q : ℝ) (X : ℝ → ℝ → E) (s t : ℝ) :
    pVarOn q X s t = (ePVarOn q X s t).toReal := rfl

theorem pVarOn_nonneg (q : ℝ) (X : ℝ → ℝ → E) (s t : ℝ) : 0 ≤ pVarOn q X s t :=
  ENNReal.toReal_nonneg

@[simp]
theorem ePVarOn_zero {q : ℝ} (hq : 0 < q) (s t : ℝ) :
    ePVarOn q (fun _ _ : ℝ ↦ (0 : E)) s t = 0 := by
  simp [ePVarOn_def, ENNReal.zero_rpow_of_pos hq, ENNReal.zero_rpow_of_pos (inv_pos.mpr hq)]

@[simp]
theorem pVarOn_zero {q : ℝ} (hq : 0 < q) (s t : ℝ) :
    pVarOn q (fun _ _ : ℝ ↦ (0 : E)) s t = 0 := by
  simp [pVarOn_def, ePVarOn_zero hq]

theorem ePVarOn_neg (q : ℝ) (X : ℝ → ℝ → E) (s t : ℝ) :
    ePVarOn q (fun u v ↦ -X u v) s t = ePVarOn q X s t := by
  simp [ePVarOn_def]

theorem pVarOn_neg (q : ℝ) (X : ℝ → ℝ → E) (s t : ℝ) :
    pVarOn q (fun u v ↦ -X u v) s t = pVarOn q X s t := by
  simp [pVarOn_def, ePVarOn_neg]

@[simp]
theorem ePVarOn_self {q : ℝ} (hq : 0 < q) {X : ℝ → ℝ → E} {s : ℝ} (h0 : X s s = 0) :
    ePVarOn q X s s = 0 := by
  rw [ePVarOn_def]
  have hsup : (⨆ (m : ℕ) (u : Fin (m + 1) → ℝ) (_ : Monotone u) (_ : ∀ i, u i ∈ Set.Icc s s),
      ∑ i : Fin m, (‖X (u i.castSucc) (u i.succ)‖ₑ) ^ q) = 0 := by
    refine le_antisymm (iSup_le fun m ↦ iSup_le fun u ↦ iSup_le fun _ ↦ iSup_le fun hm ↦ ?_)
      bot_le
    refine Finset.sum_eq_zero (fun i _ ↦ ?_) |>.le
    have h1 : u i.castSucc = s := Set.mem_Icc.mp (hm i.castSucc) |>.2.antisymm
      (Set.mem_Icc.mp (hm i.castSucc)).1
    have h2 : u i.succ = s := Set.mem_Icc.mp (hm i.succ) |>.2.antisymm
      (Set.mem_Icc.mp (hm i.succ)).1
    rw [h1, h2, h0, eNorm_zero, ENNReal.zero_rpow_of_pos hq]
  rw [hsup, ENNReal.zero_rpow_of_pos (inv_pos.mpr hq)]

@[simp]
theorem pVarOn_self {q : ℝ} (hq : 0 < q) {X : ℝ → ℝ → E} {s : ℝ} (h0 : X s s = 0) :
    pVarOn q X s s = 0 := by
  simp [pVarOn_def, ePVarOn_self hq h0]

/-- Bridge between subinterval `ePVarOn` on $[a, b]$ and `ePVar` on `Set.Icc a b`. -/
theorem ePVarOn_eq_ePVar (q : ℝ) (X : ℝ → ℝ → E) (a b : ℝ) :
    ePVarOn q X a b = ePVar q (fun s t : Set.Icc a b ↦ X s.val t.val) := by
  rw [ePVarOn_def, ePVar_def]
  congr 1
  refine le_antisymm ?_ ?_
  · refine iSup_le fun m ↦ iSup_le fun u ↦ iSup_le fun hu ↦ iSup_le fun hm ↦ ?_
    let t : Fin (m + 1) → Set.Icc a b := fun i ↦ ⟨u i, hm i⟩
    have ht : Monotone t := fun i j hij ↦ hu hij
    exact le_iSup_of_le m (le_iSup_of_le t (le_iSup_of_le ht le_rfl))
  · refine iSup_le fun m ↦ iSup_le fun t ↦ iSup_le fun ht ↦ ?_
    let u : Fin (m + 1) → ℝ := fun i ↦ (t i).val
    have hu : Monotone u := fun i j hij ↦ ht hij
    have hm : ∀ i, u i ∈ Set.Icc a b := fun i ↦ (t i).property
    exact le_iSup_of_le m (le_iSup_of_le u (le_iSup_of_le hu (le_iSup_of_le hm le_rfl)))

/-- Every ordered increment $\|X_{u, v}\|_E$ ($s \le u \le v \le t$) is bounded by `ePVarOn`. -/
theorem enorm_le_ePVarOn {q : ℝ} (hq : 0 < q) (X : ℝ → ℝ → E) {s u v t : ℝ}
    (hsu : s ≤ u) (huv : u ≤ v) (hvt : v ≤ t) :
    ‖X u v‖ₑ ≤ ePVarOn q X s t := by
  let part : Fin 2 → ℝ := ![u, v]
  have hmono : Monotone part := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp [part, huv] at hij ⊢
  have hmem : ∀ i, part i ∈ Set.Icc s t := fun i ↦ by
    fin_cases i
    · exact ⟨hsu, huv.trans hvt⟩
    · exact ⟨hsu.trans huv, hvt⟩
  have h1 : (‖X u v‖ₑ) ^ q ≤ ∑ i : Fin 1, (‖X (part i.castSucc) (part i.succ)‖ₑ) ^ q := by
    simp [part]
  calc ‖X u v‖ₑ = ((‖X u v‖ₑ) ^ q) ^ q⁻¹ := (ENNReal.rpow_rpow_inv hq.ne' _).symm
    _ ≤ ePVarOn q X s t := ENNReal.rpow_le_rpow
        (h1.trans (le_iSup_of_le 1 (le_iSup_of_le part (le_iSup_of_le hmono
          (le_iSup_of_le hmem le_rfl))))) (inv_nonneg.mpr hq.le)

theorem norm_le_pVarOn {q : ℝ} (hq : 0 < q) {X : ℝ → ℝ → E} {s u v t : ℝ}
    (hfin : ePVarOn q X s t ≠ ⊤) (hsu : s ≤ u) (huv : u ≤ v) (hvt : v ≤ t) :
    ‖X u v‖ ≤ pVarOn q X s t := by
  rw [pVarOn_def, ← ENNReal.toReal_ofReal (norm_nonneg _), ofReal_norm]
  exact ENNReal.toReal_mono hfin (enorm_le_ePVarOn hq X hsu huv hvt)

/-- Monotonicity of `ePVarOn` under interval inclusion $[s_1, t_1] \subseteq [s_2, t_2]$. -/
theorem ePVarOn_mono_Icc {q : ℝ} (hq : 0 < q) (X : ℝ → ℝ → E) {s₁ t₁ s₂ t₂ : ℝ}
    (hs : s₂ ≤ s₁) (ht : t₁ ≤ t₂) :
    ePVarOn q X s₁ t₁ ≤ ePVarOn q X s₂ t₂ := by
  rw [ePVarOn_def, ePVarOn_def]
  refine ENNReal.rpow_le_rpow (iSup_le fun m ↦ iSup_le fun u ↦ iSup_le fun hu ↦
    iSup_le fun hm ↦ ?_) (inv_nonneg.mpr hq.le)
  have hm' : ∀ i, u i ∈ Set.Icc s₂ t₂ := fun i ↦ ⟨hs.trans (hm i).1, (hm i).2.trans ht⟩
  exact le_iSup_of_le m (le_iSup_of_le u (le_iSup_of_le hu (le_iSup_of_le hm' le_rfl)))

theorem pVarOn_mono_Icc {q : ℝ} (hq : 0 < q) {X : ℝ → ℝ → E} {s₁ t₁ s₂ t₂ : ℝ}
    (hfin : ePVarOn q X s₂ t₂ ≠ ⊤) (hs : s₂ ≤ s₁) (ht : t₁ ≤ t₂) :
    pVarOn q X s₁ t₁ ≤ pVarOn q X s₂ t₂ :=
  ENNReal.toReal_mono hfin (ePVarOn_mono_Icc hq X hs ht)

/-- Minkowski triangle inequality for `ePVarOn` when $q \ge 1$. -/
theorem ePVarOn_add_le {q : ℝ} (hq : 1 ≤ q) (X Y : ℝ → ℝ → E) (s t : ℝ) :
    ePVarOn q (fun u v ↦ X u v + Y u v) s t ≤ ePVarOn q X s t + ePVarOn q Y s t := by
  rw [ePVarOn_eq_ePVar, ePVarOn_eq_ePVar, ePVarOn_eq_ePVar]
  exact ePVar_add_le hq _ _

theorem pVarOn_add_le {q : ℝ} (hq : 1 ≤ q) {X Y : ℝ → ℝ → E} {s t : ℝ}
    (hX : ePVarOn q X s t ≠ ⊤) (hY : ePVarOn q Y s t ≠ ⊤) :
    pVarOn q (fun u v ↦ X u v + Y u v) s t ≤ pVarOn q X s t + pVarOn q Y s t := by
  rw [pVarOn_def, pVarOn_def, pVarOn_def, ← ENNReal.toReal_add hX hY]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hX, hY⟩) (ePVarOn_add_le hq X Y s t)

private lemma iSup_prop_add_le {P : Prop} {f : P → ℝ≥0∞} {b c : ℝ≥0∞}
    (hb : b ≤ c) (h : ∀ hp : P, f hp + b ≤ c) : (⨆ hp : P, f hp) + b ≤ c := by
  by_cases hp : P
  · simp only [iSup_pos hp]; exact h hp
  · simp only [iSup_neg hp, bot_eq_zero, zero_add]; exact hb

private lemma add_iSup_prop_le {P : Prop} {a c : ℝ≥0∞} {f : P → ℝ≥0∞}
    (ha : a ≤ c) (h : ∀ hp : P, a + f hp ≤ c) : a + (⨆ hp : P, f hp) ≤ c := by
  rw [add_comm]
  exact iSup_prop_add_le ha fun hp ↦ by rw [add_comm]; exact h hp

/-- **Superadditivity of `ePVarOn^q`**: for $q > 0$ and $s \le r \le t$,
`ePVarOn q X s r ^ q + ePVarOn q X r t ^ q ≤ ePVarOn q X s t ^ q`. -/
theorem ePVarOn_rpow_add_le {q : ℝ} (hq : 0 < q) (X : ℝ → ℝ → E) {s r t : ℝ}
    (hsr : s ≤ r) (hrt : r ≤ t) :
    (ePVarOn q X s r) ^ q + (ePVarOn q X r t) ^ q ≤ (ePVarOn q X s t) ^ q := by
  rw [ePVarOn_def, ePVarOn_def, ePVarOn_def,
    ENNReal.rpow_inv_rpow hq.ne', ENNReal.rpow_inv_rpow hq.ne', ENNReal.rpow_inv_rpow hq.ne']
  set R := ⨆ (m : ℕ) (u : Fin (m + 1) → ℝ) (_ : Monotone u) (_ : ∀ i, u i ∈ Set.Icc s t),
    ∑ i : Fin m, (‖X (u i.castSucc) (u i.succ)‖ₑ) ^ q
  have hL_le : (⨆ (m : ℕ) (u : Fin (m + 1) → ℝ) (_ : Monotone u) (_ : ∀ i, u i ∈ Set.Icc s r),
      ∑ i : Fin m, (‖X (u i.castSucc) (u i.succ)‖ₑ) ^ q) ≤ R :=
    iSup_le fun m ↦ iSup_le fun u ↦ iSup_le fun hu ↦ iSup_le fun hm ↦
      le_iSup_of_le m (le_iSup_of_le u (le_iSup_of_le hu
        (le_iSup_of_le (fun i ↦ ⟨(hm i).1, (hm i).2.trans hrt⟩) le_rfl)))
  have hR_le : (⨆ (m : ℕ) (u : Fin (m + 1) → ℝ) (_ : Monotone u) (_ : ∀ i, u i ∈ Set.Icc r t),
      ∑ i : Fin m, (‖X (u i.castSucc) (u i.succ)‖ₑ) ^ q) ≤ R :=
    iSup_le fun m ↦ iSup_le fun u ↦ iSup_le fun hu ↦ iSup_le fun hm ↦
      le_iSup_of_le m (le_iSup_of_le u (le_iSup_of_le hu
        (le_iSup_of_le (fun i ↦ ⟨hsr.trans (hm i).1, (hm i).2⟩) le_rfl)))
  rw [ENNReal.iSup_add]
  refine iSup_le fun m₁ ↦ ?_
  rw [ENNReal.iSup_add]
  refine iSup_le fun u₁ ↦ iSup_prop_add_le hR_le fun hu₁ ↦ iSup_prop_add_le hR_le fun hm₁ ↦ ?_
  have hS1_le : (∑ i : Fin m₁, (‖X (u₁ i.castSucc) (u₁ i.succ)‖ₑ) ^ q) ≤ R := by
    refine le_trans ?_ hL_le
    exact le_iSup_of_le m₁ (le_iSup_of_le u₁ (le_iSup_of_le hu₁ (le_iSup_of_le hm₁ le_rfl)))
  rw [ENNReal.add_iSup]
  refine iSup_le fun m₂ ↦ ?_
  rw [ENNReal.add_iSup]
  refine iSup_le fun u₂ ↦ add_iSup_prop_le hS1_le fun hu₂ ↦ add_iSup_prop_le hS1_le fun hm₂ ↦ ?_
  let w : Fin (m₁ + m₂ + 2) → ℝ := fun i ↦
    if h : i.val ≤ m₁ then u₁ ⟨i.val, by omega⟩ else u₂ ⟨i.val - (m₁ + 1), by omega⟩
  have hw_mono : Monotone w := fun i j hij ↦ by
    dsimp only [w]
    split_ifs with hi hj hj
    · exact hu₁ (Fin.mk_le_mk.mpr hij)
    · exact (hm₁ _).2.trans (hm₂ _).1
    · omega
    · exact hu₂ (Fin.mk_le_mk.mpr (by omega))
  have hw_mem : ∀ i, w i ∈ Set.Icc s t := fun i ↦ by
    dsimp only [w]
    split_ifs with hi
    · exact ⟨(hm₁ _).1, (hm₁ _).2.trans hrt⟩
    · exact ⟨hsr.trans (hm₂ _).1, (hm₂ _).2⟩
  have hsum_le : (∑ i : Fin m₁, (‖X (u₁ i.castSucc) (u₁ i.succ)‖ₑ) ^ q) +
      (∑ j : Fin m₂, (‖X (u₂ j.castSucc) (u₂ j.succ)‖ₑ) ^ q) ≤
      ∑ i : Fin (m₁ + m₂ + 1), (‖X (w i.castSucc) (w i.succ)‖ₑ) ^ q := by
    let f : Fin (m₁ + m₂ + 1) → ℝ≥0∞ := fun i ↦ (‖X (w i.castSucc) (w i.succ)‖ₑ) ^ q
    let S1 : Finset (Fin (m₁ + m₂ + 1)) :=
      Finset.univ.image (fun i : Fin m₁ ↦ ⟨i.val, by omega⟩)
    let S2 : Finset (Fin (m₁ + m₂ + 1)) :=
      Finset.univ.image (fun j : Fin m₂ ↦ ⟨m₁ + 1 + j.val, by omega⟩)
    have hdisj : Disjoint S1 S2 := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      rcases Finset.mem_image.mp hx1 with ⟨i, _, rfl⟩
      rcases Finset.mem_image.mp hx2 with ⟨j, _, hj⟩
      have := congrArg Fin.val hj
      dsimp at this; omega
    have hsum1 : ∑ i ∈ S1, f i = ∑ i : Fin m₁, (‖X (u₁ i.castSucc) (u₁ i.succ)‖ₑ) ^ q := by
      rw [Finset.sum_image (fun a _ b _ hab ↦ Fin.ext (by
        have := congrArg Fin.val hab; dsimp at this; exact this))]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [f, w, Fin.val_castSucc, Fin.val_succ, show i.val ≤ m₁ by omega,
        show i.val + 1 ≤ m₁ by omega, ↓reduceDIte]
      rfl
    have hsum2 : ∑ j ∈ S2, f j = ∑ j : Fin m₂, (‖X (u₂ j.castSucc) (u₂ j.succ)‖ₑ) ^ q := by
      rw [Finset.sum_image (fun a _ b _ hab ↦ Fin.ext (by
        have := congrArg Fin.val hab; dsimp at this; omega))]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [f, w, Fin.val_castSucc, Fin.val_succ,
        show ¬ (m₁ + 1 + j.val) ≤ m₁ by omega, show ¬ (m₁ + 1 + j.val + 1) ≤
            m₁ by omega, ↓reduceDIte]
      have h1 : m₁ + 1 + j.val - (m₁ + 1) = j.val := by omega
      have h2 : m₁ + 1 + j.val + 1 - (m₁ + 1) = j.val + 1 := by omega
      congr 3
      · exact congrArg u₂ (Fin.ext h1)
      · exact congrArg u₂ (Fin.ext h2)
    rw [← hsum1, ← hsum2, ← Finset.sum_union hdisj]
    exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  exact hsum_le.trans (le_iSup_of_le (m₁ + m₂ + 1)
    (le_iSup_of_le w (le_iSup_of_le hw_mono (le_iSup_of_le hw_mem le_rfl))))

/-- Real-valued superadditivity of `(pVarOn q X s t)^q`. -/
theorem pVarOn_rpow_add_le {q : ℝ} (hq : 0 < q) {X : ℝ → ℝ → E} {s r t : ℝ}
    (hfin : ePVarOn q X s t ≠ ⊤) (hsr : s ≤ r) (hrt : r ≤ t) :
    (pVarOn q X s r) ^ q + (pVarOn q X r t) ^ q ≤ (pVarOn q X s t) ^ q := by
  have h1 : ePVarOn q X s r ≠ ⊤ :=
    ne_top_of_le_ne_top hfin (ePVarOn_mono_Icc hq X le_rfl hrt)
  have h2 : ePVarOn q X r t ≠ ⊤ :=
    ne_top_of_le_ne_top hfin (ePVarOn_mono_Icc hq X hsr le_rfl)
  have h1p : (ePVarOn q X s r) ^ q ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg hq.le h1
  have h2p : (ePVarOn q X r t) ^ q ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg hq.le h2
  have htp : (ePVarOn q X s t) ^ q ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg hq.le hfin
  simp only [pVarOn_def, ENNReal.toReal_rpow]
  rw [← ENNReal.toReal_add h1p h2p]
  exact ENNReal.toReal_mono htp (ePVarOn_rpow_add_le hq X hsr hrt)

end SubintervalPVar

/-! ### Abstract controls, interior small spans, and greedy partitions -/

section Controls

/-- A control function $\omega : \mathbb{R}^2 \to \mathbb{R}$ on $[a, b]$: vanishing on the
diagonal, nonnegative, and superadditive on ordered triples in $[a, b]$. -/
def IsControlOn (ω : ℝ → ℝ → ℝ) (a b : ℝ) : Prop :=
  (∀ s, a ≤ s → s ≤ b → ω s s = 0) ∧
  (∀ s t, a ≤ s → s ≤ t → t ≤ b → 0 ≤ ω s t) ∧
  (∀ s u t, a ≤ s → s ≤ u → u ≤ t → t ≤ b → ω s u + ω u t ≤ ω s t)

lemma isControlOn_def (ω : ℝ → ℝ → ℝ) (a b : ℝ) :
    IsControlOn ω a b =
      ((∀ s, a ≤ s → s ≤ b → ω s s = 0) ∧
       (∀ s t, a ≤ s → s ≤ t → t ≤ b → 0 ≤ ω s t) ∧
       (∀ s u t, a ≤ s → s ≤ u → u ≤ t → t ≤ b → ω s u + ω u t ≤ ω s t)) := rfl

theorem IsControlOn.diag {ω : ℝ → ℝ → ℝ} {a b : ℝ} (h : IsControlOn ω a b)
    {s : ℝ} (hs1 : a ≤ s) (hs2 : s ≤ b) : ω s s = 0 := h.1 s hs1 hs2

theorem IsControlOn.nonneg {ω : ℝ → ℝ → ℝ} {a b : ℝ} (h : IsControlOn ω a b)
    {s t : ℝ} (hs : a ≤ s) (hst : s ≤ t) (ht : t ≤ b) : 0 ≤ ω s t := h.2.1 s t hs hst ht

theorem IsControlOn.superadd {ω : ℝ → ℝ → ℝ} {a b : ℝ} (h : IsControlOn ω a b)
    {s u t : ℝ} (hs : a ≤ s) (hsu : s ≤ u) (hut : u ≤ t) (ht : t ≤ b) :
    ω s u + ω u t ≤ ω s t := h.2.2 s u t hs hsu hut ht

theorem IsControlOn.mono_Icc {ω : ℝ → ℝ → ℝ} {a b : ℝ} (h : IsControlOn ω a b)
    {s₁ t₁ s₂ t₂ : ℝ} (ha : a ≤ s₂) (hs : s₂ ≤ s₁) (hst : s₁ ≤ t₁) (ht : t₁ ≤ t₂) (hb : t₂ ≤ b) :
    ω s₁ t₁ ≤ ω s₂ t₂ := by
  have h1 := h.superadd ha hs hst (ht.trans hb)
  have h2 := h.superadd ha (hs.trans hst) ht hb
  have h3 := h.nonneg ha hs (hst.trans (ht.trans hb))
  have h4 := h.nonneg (ha.trans (hs.trans hst)) ht hb
  linarith

theorem IsControlOn.restrict {ω : ℝ → ℝ → ℝ} {a b s t : ℝ} (h : IsControlOn ω a b)
    (has : a ≤ s) (htb : t ≤ b) : IsControlOn ω s t :=
  ⟨fun _ hr1 hr2 ↦ h.diag (has.trans hr1) (hr2.trans htb),
   fun _ _ hu huv hv ↦ h.nonneg (has.trans hu) huv (hv.trans htb),
   fun _ _ _ hu hur hrv hv ↦ h.superadd (has.trans hu) hur hrv (hv.trans htb)⟩

theorem IsControlOn.add {ω₁ ω₂ : ℝ → ℝ → ℝ} {a b : ℝ}
    (h₁ : IsControlOn ω₁ a b) (h₂ : IsControlOn ω₂ a b) :
    IsControlOn (fun s t ↦ ω₁ s t + ω₂ s t) a b :=
  ⟨fun _ hs1 hs2 ↦ by dsimp only; rw [h₁.diag hs1 hs2, h₂.diag hs1 hs2, add_zero],
   fun _ _ hs hst ht ↦ add_nonneg (h₁.nonneg hs hst ht) (h₂.nonneg hs hst ht),
   fun _ _ _ hs hsu hut ht ↦ by
     dsimp only
     have := h₁.superadd hs hsu hut ht
     have := h₂.superadd hs hsu hut ht
     linarith⟩

theorem IsControlOn.smul {ω : ℝ → ℝ → ℝ} {a b c : ℝ} (hc : 0 ≤ c) (h : IsControlOn ω a b) :
    IsControlOn (fun s t ↦ c * ω s t) a b :=
  ⟨fun _ hs1 hs2 ↦ by dsimp only; rw [h.diag hs1 hs2, mul_zero],
   fun _ _ hs hst ht ↦ mul_nonneg hc (h.nonneg hs hst ht),
   fun _ _ _ hs hsu hut ht ↦ by
     dsimp only
     have := h.superadd hs hsu hut ht
     nlinarith⟩

/-- `(pVarOn q X s t)^q` is a control on $[a, b]$ whenever $X_{r, r} = 0$ and
`ePVarOn q X a b < ⊤`. -/
theorem isControlOn_pVarOn_rpow {E : Type*} [SeminormedAddCommGroup E] {q : ℝ} (hq : 0 < q)
    {X : ℝ → ℝ → E} {a b : ℝ} (hdiag : ∀ r ∈ Set.Icc a b, X r r = 0)
    (hfin : ePVarOn q X a b ≠ ⊤) :
    IsControlOn (fun s t ↦ (pVarOn q X s t) ^ q) a b := by
  refine ⟨fun s hs1 hs2 ↦ ?_, fun _ _ _ _ _ ↦ Real.rpow_nonneg (pVarOn_nonneg ..) _,
    fun _ _ _ hs hsu hut ht ↦ ?_⟩
  · dsimp only; rw [pVarOn_self hq (hdiag s ⟨hs1, hs2⟩), Real.zero_rpow hq.ne']
  · exact pVarOn_rpow_add_le hq
      (ne_top_of_le_ne_top hfin (ePVarOn_mono_Icc hq X hs ht)) hsu hut

/-- Sum of `ω (u i) (u (i + 1))` along a monotone partition is bounded by `ω s t`. -/
theorem IsControlOn.sum_le {ω : ℝ → ℝ → ℝ} {a b : ℝ} (hω : IsControlOn ω a b)
    {s t : ℝ} (has : a ≤ s) (htb : t ≤ b) :
    ∀ {m : ℕ} (u : Fin (m + 1) → ℝ), Monotone u → (∀ i, u i ∈ Set.Icc s t) →
      ∑ i : Fin m, ω (u i.castSucc) (u i.succ) ≤ ω s t
  | 0, u, _, hm => by
      simp only [Finset.univ_eq_empty, Finset.sum_empty]
      exact hω.nonneg has ((hm 0).1.trans (hm 0).2) htb
  | m + 1, u, hu, hm => by
      rw [Fin.sum_univ_castSucc]
      have hih := hω.sum_le has ((hm (Fin.last m).castSucc).2.trans htb)
        (fun i : Fin (m + 1) ↦ u i.castSucc)
        (fun i j hij ↦ hu (Fin.castSucc_le_castSucc_iff.mpr hij))
        (fun i ↦ ⟨(hm i.castSucc).1, hu (Fin.castSucc_le_castSucc_iff.mpr (Fin.le_last i))⟩)
      have hsup := hω.superadd has (hm (Fin.last m).castSucc).1
        (hu (Fin.castSucc_le_succ (Fin.last m))) ((hm (Fin.last (m + 1))).2.trans htb)
      have hmono := hω.mono_Icc has le_rfl (hm (Fin.last (m + 1))).1 (hm (Fin.last (m + 1))).2 htb
      simp only [Fin.succ_castSucc, Fin.succ_last] at hih hsup ⊢
      linarith

/-- Control bound for `ePVarOn` and `pVarOn`. -/
theorem ePVarOn_le_of_control {E : Type*} [SeminormedAddCommGroup E] {q C : ℝ}
    (hq : 0 < q) (hC : 0 ≤ C) {ω : ℝ → ℝ → ℝ} {a b s t : ℝ}
    (hω : IsControlOn ω a b) (has : a ≤ s) (hst : s ≤ t) (htb : t ≤ b)
    {X : ℝ → ℝ → E}
    (hX : ∀ u v, s ≤ u → u ≤ v → v ≤ t → ‖X u v‖ ≤ C * (ω u v) ^ q⁻¹) :
    ePVarOn q X s t ≤ ENNReal.ofReal (C * (ω s t) ^ q⁻¹) := by
  have hωst : 0 ≤ ω s t := hω.nonneg has hst htb
  rw [ePVarOn_def, ENNReal.rpow_inv_le_iff hq]
  refine iSup_le fun m ↦ iSup_le fun u ↦ iSup_le fun hu ↦ iSup_le fun hm ↦ ?_
  rw [ENNReal.ofReal_rpow_of_nonneg (mul_nonneg hC (Real.rpow_nonneg hωst _)) hq.le,
    Real.mul_rpow hC (Real.rpow_nonneg hωst _), Real.rpow_inv_rpow hωst hq.ne']
  have hterm : ∀ i : Fin m, (‖X (u i.castSucc) (u i.succ)‖ₑ) ^ q ≤
      ENNReal.ofReal (C ^ q * ω (u i.castSucc) (u i.succ)) := fun i ↦ by
    have hle := hu (Fin.castSucc_le_succ i)
    have hωi := hω.nonneg (has.trans (hm i.castSucc).1) hle ((hm i.succ).2.trans htb)
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq.le]
    refine ENNReal.ofReal_le_ofReal ?_
    calc ‖X (u i.castSucc) (u i.succ)‖ ^ q
        ≤ (C * (ω (u i.castSucc) (u i.succ)) ^ q⁻¹) ^ q :=
          Real.rpow_le_rpow (norm_nonneg _) (hX _ _ (hm i.castSucc).1 hle (hm i.succ).2) hq.le
      _ = C ^ q * ω (u i.castSucc) (u i.succ) := by
          rw [Real.mul_rpow hC (Real.rpow_nonneg hωi _), Real.rpow_inv_rpow hωi hq.ne']
  calc ∑ i : Fin m, (‖X (u i.castSucc) (u i.succ)‖ₑ) ^ q
      ≤ ∑ i : Fin m, ENNReal.ofReal (C ^ q * ω (u i.castSucc) (u i.succ)) :=
        Finset.sum_le_sum fun i _ ↦ hterm i
    _ = ENNReal.ofReal (∑ i : Fin m, C ^ q * ω (u i.castSucc) (u i.succ)) :=
        (ENNReal.ofReal_sum_of_nonneg fun i _ ↦ mul_nonneg (Real.rpow_nonneg hC _)
          (hω.nonneg (has.trans (hm i.castSucc).1) (hu (Fin.castSucc_le_succ i))
            ((hm i.succ).2.trans htb))).symm
    _ = ENNReal.ofReal (C ^ q * ∑ i : Fin m, ω (u i.castSucc) (u i.succ)) := by
        rw [Finset.mul_sum]
    _ ≤ ENNReal.ofReal (C ^ q * ω s t) := ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_left (hω.sum_le has htb u hu hm) (Real.rpow_nonneg hC _))

theorem pVarOn_le_of_control {E : Type*} [SeminormedAddCommGroup E] {q C : ℝ}
    (hq : 0 < q) (hC : 0 ≤ C) {ω : ℝ → ℝ → ℝ} {a b s t : ℝ}
    (hω : IsControlOn ω a b) (has : a ≤ s) (hst : s ≤ t) (htb : t ≤ b)
    {X : ℝ → ℝ → E}
    (hX : ∀ u v, s ≤ u → u ≤ v → v ≤ t → ‖X u v‖ ≤ C * (ω u v) ^ q⁻¹) :
    pVarOn q X s t ≤ C * (ω s t) ^ q⁻¹ := by
  have hωst : 0 ≤ ω s t := hω.nonneg has hst htb
  rw [pVarOn_def]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top
    (ePVarOn_le_of_control hq hC hω has hst htb hX)).trans_eq
    (ENNReal.toReal_ofReal (mul_nonneg hC (Real.rpow_nonneg hωst _)))

private lemma sum_range_control_two_step {ω : ℝ → ℝ → ℝ} {a b : ℝ} (hω : IsControlOn ω a b) :
    ∀ (m : ℕ) (y : ℕ → ℝ), MonotoneOn y (Set.Iic (m + 2)) → (∀ i ≤ m + 2, y i ∈ Set.Icc a b) →
      ∑ j ∈ Finset.range (m + 1), ω (y j) (y (j + 2)) ≤
        ω (y 0) (y (m + 1)) + ω (y 0) (y (m + 2))
  | 0, y, hy, hmem => by
      simp only [zero_add, Finset.sum_range_one]
      have h01 := hω.nonneg (hmem 0 (by omega)).1
        (hy (Set.mem_Iic.mpr (by omega)) (Set.mem_Iic.mpr (by omega)) (by omega))
        (hmem 1 (by omega)).2
      linarith
  | m + 1, y, hy, hmem => by
      rw [Finset.sum_range_succ]
      have hih := sum_range_control_two_step hω m y
        (fun i hi j hj hij ↦ hy (Set.mem_Iic.mpr (by have := Set.mem_Iic.mp hi; omega))
          (Set.mem_Iic.mpr (by have := Set.mem_Iic.mp hj; omega)) hij)
        (fun i hi ↦ hmem i (by omega))
      have hsup := hω.superadd (s := y 0) (u := y (m + 1)) (t := y (m + 3))
        (hmem 0 (by omega)).1
        (hy (Set.mem_Iic.mpr (by omega)) (Set.mem_Iic.mpr (by omega)) (by omega))
        (hy (Set.mem_Iic.mpr (by omega)) (Set.mem_Iic.mpr (by omega)) (by omega))
        (hmem (m + 3) (by omega)).2
      linarith

/-- **Small interior span for a control**: any monotone sequence $y_0 \le \dots \le y_{m+2}$ in
$[a, b]$ admits $j \le m$ with $\omega(y_j, y_{j+2}) \le \frac{2}{m+1}\,\omega(y_0, y_{m+2})$. -/
theorem exists_interior_small_control {ω : ℝ → ℝ → ℝ} {a b : ℝ} (hω : IsControlOn ω a b)
    {m : ℕ} (y : ℕ → ℝ) (hy : MonotoneOn y (Set.Iic (m + 2)))
    (hmem : ∀ i ≤ m + 2, y i ∈ Set.Icc a b) :
    ∃ j ≤ m, ω (y j) (y (j + 2)) ≤ 2 / ((m + 1 : ℕ) : ℝ) * ω (y 0) (y (m + 2)) := by
  have h2 := sum_range_control_two_step hω m y hy hmem
  have hmono : ω (y 0) (y (m + 1)) ≤ ω (y 0) (y (m + 2)) :=
    hω.mono_Icc (hmem 0 (by omega)).1 le_rfl
      (hy (Set.mem_Iic.mpr (by omega)) (Set.mem_Iic.mpr (by omega)) (by omega))
      (hy (Set.mem_Iic.mpr (by omega)) (Set.mem_Iic.mpr (by omega)) (by omega))
      (hmem (m + 2) (by omega)).2
  have hsum_le : ∑ j ∈ Finset.range (m + 1), ω (y j) (y (j + 2)) ≤
      ∑ _j ∈ Finset.range (m + 1), (2 / ((m + 1 : ℕ) : ℝ) * ω (y 0) (y (m + 2))) := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hm_ne : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
    have hrhs : ((m + 1 : ℕ) : ℝ) * (2 / ((m + 1 : ℕ) : ℝ) * ω (y 0) (y (m + 2))) =
        2 * ω (y 0) (y (m + 2)) := by field_simp [hm_ne]
    linarith
  obtain ⟨j, hj_mem, hj_le⟩ :=
    Finset.exists_le_of_sum_le ⟨0, Finset.mem_range.mpr (by omega)⟩ hsum_le
  exact ⟨j, Nat.lt_succ_iff.mp (Finset.mem_range.mp hj_mem), hj_le⟩

private lemma exists_greedy_control_partition_aux {ω : ℝ → ℝ → ℝ} {a b δ : ℝ}
    (hω : IsControlOn ω a b) (hcont : ∀ s ∈ Set.Icc a b, ContinuousOn (fun t ↦ ω s t) (Set.Icc s b))
    (hδ : 0 < δ) :
    ∀ (n : ℕ) (s : ℝ), a ≤ s → s ≤ b → ω s b ≤ ((n + 1 : ℕ) : ℝ) * δ →
      ∃ (K : ℕ) (t : Fin (K + 1) → ℝ),
        K ≤ n + 1 ∧ t 0 = s ∧ t (Fin.last K) = b ∧ Monotone t ∧
        ∀ i : Fin K, ω (t i.castSucc) (t i.succ) ≤ δ
  | 0, s, has, hsb, hle => by
      refine ⟨1, ![s, b], le_rfl, rfl, rfl, ?_, fun i ↦ ?_⟩
      · intro i j hij; fin_cases i <;> fin_cases j <;> simp [hsb] at hij ⊢
      · fin_cases i; simpa using hle
  | n + 1, s, has, hsb, hle => by
      by_cases hsmall : ω s b ≤ δ
      · refine ⟨1, ![s, b], by omega, rfl, rfl, ?_, fun i ↦ ?_⟩
        · intro i j hij; fin_cases i <;> fin_cases j <;> simp [hsb] at hij ⊢
        · fin_cases i; simpa using hsmall
      · push Not at hsmall
        have hmem_ivt : δ ∈ Set.Icc (ω s s) (ω s b) := by
          rw [hω.diag has hsb]; exact ⟨hδ.le, hsmall.le⟩
        obtain ⟨u, hu_mem, hu_eq⟩ := intermediate_value_Icc hsb (hcont s ⟨has, hsb⟩) hmem_ivt
        dsimp only at hu_eq
        have hrem : ω u b ≤ ((n + 1 : ℕ) : ℝ) * δ := by
          have hsup := hω.superadd has hu_mem.1 hu_mem.2 le_rfl
          rw [hu_eq] at hsup
          push_cast at hle ⊢
          linarith
        obtain ⟨K, t, hK, ht0, htlast, htmono, htsmall⟩ :=
          exists_greedy_control_partition_aux hω hcont hδ n u (has.trans hu_mem.1) hu_mem.2 hrem
        refine ⟨K + 1, Fin.cons s t, by omega, rfl, ?_, ?_, fun i ↦ ?_⟩
        · rw [← Fin.succ_last, Fin.cons_succ, htlast]
        · intro i j hij
          revert hij
          refine Fin.cases ?_ (fun i' ↦ ?_) i
          · refine Fin.cases (fun _ ↦ le_rfl) (fun j' _ ↦ ?_) j
            simp only [Fin.cons_zero, Fin.cons_succ]
            exact hu_mem.1.trans (ht0 ▸ htmono (Fin.zero_le j'))
          · refine Fin.cases (fun hij ↦ absurd hij (Fin.not_le.mpr (Fin.succ_pos i')))
              (fun j' hij ↦ ?_) j
            simp only [Fin.cons_succ]
            exact htmono (Fin.succ_le_succ_iff.mp hij)
        · refine Fin.cases ?_ (fun i' ↦ ?_) i
          · simp only [Fin.castSucc_zero, Fin.cons_zero, Fin.cons_succ, ht0]
            exact hu_eq.le
          · simp only [Fin.castSucc_succ, Fin.cons_succ]
            exact htsmall i'

/-- **Greedy control partition**: for a right-continuous control $\omega$ on $[a, b]$ and any
$\delta > 0$, there exists a partition of $[a, b]$ into $K \le \lfloor \omega(a, b) / \delta \rfloor
+ 1$ subintervals each having $\omega(t_i, t_{i+1}) \le \delta$. -/
theorem exists_greedy_control_partition {ω : ℝ → ℝ → ℝ} {a b δ : ℝ}
    (hω : IsControlOn ω a b) (hab : a ≤ b)
    (hcont : ∀ s ∈ Set.Icc a b, ContinuousOn (fun t ↦ ω s t) (Set.Icc s b)) (hδ : 0 < δ) :
    ∃ (K : ℕ) (t : Fin (K + 1) → ℝ),
      K ≤ ⌊ω a b / δ⌋₊ + 1 ∧ t 0 = a ∧ t (Fin.last K) = b ∧ Monotone t ∧
      ∀ i : Fin K, ω (t i.castSucc) (t i.succ) ≤ δ := by
  have hle : ω a b ≤ ((⌊ω a b / δ⌋₊ + 1 : ℕ) : ℝ) * δ := by
    have hlt := Nat.lt_floor_add_one (ω a b / δ)
    have h1 := (div_lt_iff₀ hδ).mp hlt
    push_cast; linarith
  exact exists_greedy_control_partition_aux hω hcont hδ ⌊ω a b / δ⌋₊ a le_rfl hab hle

end Controls

/-! ### Chen multiplicative patching and smooth-signature $p$-variation continuity -/

section ChenPatching
variable {d N : ℕ}

private lemma norm_tensor_congr (X : TruncatedTensor d N) {j₁ j₂ : Fin (N + 1)} (h : j₁ = j₂) :
    ‖X j₁‖ = ‖X j₂‖ := by subst h; rfl

private lemma exists_unique_straddle {m : ℕ} {u : Fin (m + 1) → ℝ} (hu : Monotone u) (r : ℝ)
    {i j : Fin m} (hi : u i.castSucc < r ∧ r < u i.succ) (hj : u j.castSucc < r ∧ r < u j.succ) :
    i = j := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have h1 : i.succ ≤ j.castSucc := Fin.mk_le_mk.mpr (by exact hlt)
    linarith [hi.2, hj.1, hu h1]
  · have h1 : j.succ ≤ i.castSucc := Fin.mk_le_mk.mpr (by exact hgt)
    linarith [hj.2, hi.1, hu h1]

private lemma sum_rpow_le_of_at_most_one {m : ℕ} {q : ℝ} (hq : 0 < q) {c : Fin m → ℝ≥0∞}
    {B : ℝ≥0∞} (hB : ∀ i, c i ≤ B)
    (huniq : ∀ i j, c i ≠ 0 → c j ≠ 0 → i = j) :
    (∑ i : Fin m, (c i) ^ q) ^ q⁻¹ ≤ B := by
  by_cases hex : ∃ i₀ : Fin m, c i₀ ≠ 0
  · obtain ⟨i₀, hi₀⟩ := hex
    have hsum : ∑ i : Fin m, (c i) ^ q = (c i₀) ^ q := by
      refine Finset.sum_eq_single i₀ (fun j _ hj ↦ ?_) (fun h ↦ absurd (Finset.mem_univ _) h)
      have hc0 : c j = 0 := by_contra fun hne ↦ hj (huniq j i₀ hne hi₀)
      rw [hc0, ENNReal.zero_rpow_of_pos hq]
    rw [hsum, ENNReal.rpow_rpow_inv hq.ne']
    exact hB i₀
  · push Not at hex
    have hsum : ∑ i : Fin m, (c i) ^ q = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by rw [hex i, ENNReal.zero_rpow_of_pos hq]
    rw [hsum, ENNReal.zero_rpow_of_pos (inv_pos.mpr hq)]
    exact zero_le

/-- **Chen multiplicative patching (single path)**: for a Chen-multiplicative map $X$ on $[a, b]$
and $a \le s \le r \le t \le b$, the $(p/k)$-variation on $[s, t]$ is bounded by the sum of the
variations on $[s, r]$ and $[r, t]$ plus the cross-level Chen products. -/
theorem ePVarOn_chen_patch {p : ℝ} (hp : 1 ≤ p) {a b s r t : ℝ}
    {X : ℝ → ℝ → TruncatedTensor d N}
    (hX0 : ∀ u v, a ≤ u → u ≤ b → a ≤ v → v ≤ b → X u v 0 = fun _ ↦ 1)
    (hchen : ∀ u v w, a ≤ u → u ≤ b → a ≤ v → v ≤ b → a ≤ w → w ≤ b →
      tensorMul (X u v) (X v w) = X u w)
    (has : a ≤ s) (hsr : s ≤ r) (hrt : r ≤ t) (htb : t ≤ b)
    {k : Fin (N + 1)} (hk : 1 ≤ k.val) (hkp : (k.val : ℝ) ≤ p) :
    ePVarOn (p / (k.val : ℝ)) (fun u v ↦ X u v k) s t ≤
      ePVarOn (p / (k.val : ℝ)) (fun u v ↦ X u v k) s r +
      ePVarOn (p / (k.val : ℝ)) (fun u v ↦ X u v k) r t +
      ∑ j ∈ Finset.univ.filter (fun j : Fin (k.val + 1) ↦ 1 ≤ j.val ∧ j.val < k.val),
        ePVarOn (p / (j.val : ℝ)) (fun u v ↦ X u v ⟨j.val, by omega⟩) s r *
        ePVarOn (p / ((k.val - j.val : ℕ) : ℝ)) (fun u v ↦ X u v ⟨k.val -
            j.val, by omega⟩) r t := by
  have hk_pos : (0 : ℝ) < (k.val : ℝ) := Nat.cast_pos.mpr (by omega)
  have hq : 1 ≤ p / (k.val : ℝ) := (one_le_div hk_pos).mpr hkp
  have hq_pos : 0 < p / (k.val : ℝ) := zero_lt_one.trans_le hq
  rw [ePVarOn_def, ENNReal.rpow_inv_le_iff hq_pos]
  refine iSup_le fun m ↦ iSup_le fun u ↦ iSup_le fun hu ↦ iSup_le fun hm ↦ ?_
  rw [← ENNReal.rpow_inv_le_iff hq_pos]
  let uL : Fin (m + 1) → ℝ := fun i ↦ min (u i) r
  let uR : Fin (m + 1) → ℝ := fun i ↦ max (u i) r
  have huL_mono : Monotone uL := fun i j hij ↦ min_le_min_right r (hu hij)
  have huR_mono : Monotone uR := fun i j hij ↦ max_le_max_right r (hu hij)
  have huL_mem : ∀ i, uL i ∈ Set.Icc s r := fun i ↦ ⟨le_min (hm i).1 hsr, min_le_right _ _⟩
  have huR_mem : ∀ i, uR i ∈ Set.Icc r t := fun i ↦ ⟨le_max_right _ _, max_le (hm i).2 hrt⟩
  let aF : Fin m → ℝ≥0∞ := fun i ↦ ‖X (uL i.castSucc) (uL i.succ) k‖ₑ
  let bF : Fin m → ℝ≥0∞ := fun i ↦ ‖X (uR i.castSucc) (uR i.succ) k‖ₑ
  let crossB : ℝ≥0∞ :=
      ∑ j ∈ Finset.univ.filter (fun j : Fin (k.val + 1) ↦ 1 ≤ j.val ∧ j.val < k.val),
    ePVarOn (p / (j.val : ℝ)) (fun x y ↦ X x y ⟨j.val, by omega⟩) s r *
    ePVarOn (p / ((k.val - j.val : ℕ) : ℝ)) (fun x y ↦ X x y ⟨k.val - j.val, by omega⟩) r t
  let cF : Fin m → ℝ≥0∞ := fun i ↦
    if u i.castSucc < r ∧ r < u i.succ then crossB else 0
  have hpt : ∀ i : Fin m, ‖X (u i.castSucc) (u i.succ) k‖ₑ ≤ aF i + (bF i + cF i) := fun i ↦ by
    set x := u i.castSucc; set y := u i.succ
    have hxy : x ≤ y := hu (Fin.castSucc_le_succ i)
    have hxI : a ≤ x ∧ x ≤ b := ⟨has.trans (hm i.castSucc).1, (hm i.castSucc).2.trans htb⟩
    have hyI : a ≤ y ∧ y ≤ b := ⟨has.trans (hm i.succ).1, (hm i.succ).2.trans htb⟩
    have hrI : a ≤ r ∧ r ≤ b := ⟨has.trans hsr, hrt.trans htb⟩
    by_cases hyr : y ≤ r
    · have h1 : uL i.castSucc = x := min_eq_left (hxy.trans hyr)
      have h2 : uL i.succ = y := min_eq_left hyr
      have : ‖X x y k‖ₑ = aF i := by simp only [aF, h1, h2]
      rw [this]; exact le_self_add
    · push Not at hyr
      by_cases hrx : r ≤ x
      · have h1 : uR i.castSucc = x := max_eq_left hrx
        have h2 : uR i.succ = y := max_eq_left (hrx.trans hxy)
        have : ‖X x y k‖ₑ = bF i := by simp only [bF, h1, h2]
        rw [this]; exact le_self_add.trans le_add_self
      · push Not at hrx
        have hL1 : uL i.castSucc = x := min_eq_left hrx.le
        have hL2 : uL i.succ = r := min_eq_right hyr.le
        have hR1 : uR i.castSucc = r := max_eq_right hrx.le
        have hR2 : uR i.succ = y := max_eq_left hyr.le
        have hch := congrFun (hchen x r y hxI.1 hxI.2 hrI.1 hrI.2 hyI.1 hyI.2) k
        have hnorm : ‖X x y k‖ ≤ ‖X x r k‖ + ‖X r y k‖ +
            ∑ j ∈ Finset.univ.filter (fun j : Fin (k.val + 1) ↦ 1 ≤ j.val ∧ j.val < k.val),
              ‖X x r ⟨j.val, by omega⟩‖ * ‖X r y ⟨k.val - j.val, by omega⟩‖ := by
          rw [← hch]
          refine (norm_tensorMul_apply_le (X x r) (X r y) k).trans ?_
          have h0_norm : ‖X x r 0‖ = 1 := by
            rw [hX0 x r hxI.1 hxI.2 hrI.1 hrI.2]
            refine le_antisymm ((pi_norm_le_iff_of_nonneg zero_le_one).mpr fun _ ↦ by simp) ?_
            have := norm_le_pi_norm (fun _ : Fin (0 : Fin (N + 1)).val → Fin d ↦ (1 : ℝ))
              (fun i ↦ False.elim (by have := i.isLt; simp at this))
            simpa using this
          have h0_norm' : ‖X r y 0‖ = 1 := by
            rw [hX0 r y hrI.1 hrI.2 hyI.1 hyI.2]
            refine le_antisymm ((pi_norm_le_iff_of_nonneg zero_le_one).mpr fun _ ↦ by simp) ?_
            have := norm_le_pi_norm (fun _ : Fin (0 : Fin (N + 1)).val → Fin d ↦ (1 : ℝ))
              (fun i ↦ False.elim (by have := i.isLt; simp at this))
            simpa using this
          let g : Fin (k.val + 1) → ℝ := fun j ↦
            ‖X x r ⟨j.val, by omega⟩‖ * ‖X r y ⟨k.val - j.val, by omega⟩‖
          have hsplit : ∑ j : Fin (k.val + 1), g j =
              g 0 + g (Fin.last k.val) +
              ∑ j ∈ Finset.univ.filter (fun j : Fin (k.val + 1) ↦ 1 ≤ j.val ∧
                  j.val < k.val), g j := by
            have hne : (0 : Fin (k.val + 1)) ≠ Fin.last k.val := fun h ↦ by
              have := congrArg Fin.val h; simp at this; omega
            have hunion : (Finset.univ : Finset (Fin (k.val + 1))) =
                {0, Fin.last k.val} ∪
                  Finset.univ.filter (fun j : Fin (k.val + 1) ↦ 1 ≤ j.val ∧ j.val < k.val) := by
              ext j; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_insert,
                Finset.mem_singleton, Finset.mem_filter, true_and, true_iff]
              by_cases h0j : j.val = 0
              · left; left; exact Fin.ext h0j
              · by_cases hkj : j.val = k.val
                · left; right; exact Fin.ext hkj
                · right; omega
            have hdisj : Disjoint ({0, Fin.last k.val} : Finset (Fin (k.val + 1)))
                (Finset.univ.filter (fun j : Fin (k.val + 1) ↦ 1 ≤ j.val ∧ j.val < k.val)) := by
              rw [Finset.disjoint_left]
              intro j hj1 hj2
              simp only [Finset.mem_insert, Finset.mem_singleton] at hj1
              have hj2' := (Finset.mem_filter.mp hj2).2
              rcases hj1 with rfl | rfl <;> simp at hj2'
            conv_lhs => rw [hunion]
            rw [Finset.sum_union hdisj, Finset.sum_pair hne]
          rw [hsplit]
          have hg0 : g 0 = ‖X r y k‖ := by
            dsimp only [g]
            rw [norm_tensor_congr (X x r) (Fin.ext rfl :
                (⟨(0 : Fin (k.val + 1)).val, _⟩ : Fin (N + 1)) = 0),
              norm_tensor_congr (X r y) (Fin.ext (by simp) :
                (⟨k.val - (0 : Fin (k.val + 1)).val, _⟩ : Fin (N + 1)) = k),
              h0_norm, one_mul]
          have hgl : g (Fin.last k.val) = ‖X x r k‖ := by
            dsimp only [g]
            rw [norm_tensor_congr (X x r) (Fin.ext rfl :
                (⟨(Fin.last k.val).val, _⟩ : Fin (N + 1)) = k),
              norm_tensor_congr (X r y) (Fin.ext (by simp) :
                (⟨k.val - (Fin.last k.val).val, _⟩ : Fin (N + 1)) = 0),
              h0_norm', mul_one]
          rw [hg0, hgl]; linarith
        have hcross_le : ENNReal.ofReal (∑ j ∈ Finset.univ.filter
            (fun j : Fin (k.val + 1) ↦ 1 ≤ j.val ∧ j.val < k.val),
            ‖X x r ⟨j.val, by omega⟩‖ * ‖X r y ⟨k.val - j.val, by omega⟩‖) ≤ crossB := by
          rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _)]
          refine Finset.sum_le_sum fun j hj ↦ ?_
          have hj' := (Finset.mem_filter.mp hj).2
          rw [ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm, ofReal_norm]
          have hqj : 0 < p / (j.val : ℝ) := div_pos (zero_lt_one.trans_le hp)
            (Nat.cast_pos.mpr (by omega))
          have hqkj : 0 < p / ((k.val - j.val : ℕ) : ℝ) := div_pos (zero_lt_one.trans_le hp)
            (Nat.cast_pos.mpr (by omega))
          exact mul_le_mul'
            (enorm_le_ePVarOn hqj (fun u v ↦ X u v ⟨j.val, by omega⟩)
                (hm i.castSucc).1 hrx.le le_rfl)
            (enorm_le_ePVarOn hqkj (fun u v ↦ X u v ⟨k.val - j.val, by omega⟩)
              le_rfl hyr.le (hm i.succ).2)
        have hcF_eq : cF i = crossB := by
          dsimp only [cF]; split_ifs with h
          · rfl
          · exact absurd ⟨hrx, hyr⟩ h
        rw [← ofReal_norm]
        refine (ENNReal.ofReal_le_ofReal hnorm).trans ?_
        rw [ENNReal.ofReal_add (add_nonneg (norm_nonneg _) (norm_nonneg _))
          (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _)),
          ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _), ofReal_norm, ofReal_norm,
          show ‖X x r k‖ₑ = aF i by simp only [aF, hL1, hL2],
          show ‖X r y k‖ₑ = bF i by simp only [bF, hR1, hR2], hcF_eq, add_assoc]
        exact add_le_add_right (add_le_add_right hcross_le _) _
  have h1 : (∑ i : Fin m, (‖X (u i.castSucc) (u i.succ) k‖ₑ) ^ (p / (k.val : ℝ))) ^
        (p / (k.val : ℝ))⁻¹ ≤
      (∑ i : Fin m, (aF i + (bF i + cF i)) ^ (p / (k.val : ℝ))) ^ (p / (k.val : ℝ))⁻¹ :=
    ENNReal.rpow_le_rpow
      (Finset.sum_le_sum fun i _ ↦ ENNReal.rpow_le_rpow (hpt i) hq_pos.le)
      (inv_nonneg.mpr hq_pos.le)
  have hm1 := ENNReal.Lp_add_le Finset.univ aF (fun i ↦ bF i + cF i) hq
  have hm2 := ENNReal.Lp_add_le Finset.univ bF cF hq
  rw [one_div] at hm1 hm2
  have ha_le : (∑ i : Fin m, (aF i) ^ (p / (k.val : ℝ))) ^ (p / (k.val : ℝ))⁻¹ ≤
      ePVarOn (p / (k.val : ℝ)) (fun x y ↦ X x y k) s r :=
    ENNReal.rpow_le_rpow (le_iSup_of_le m (le_iSup_of_le uL (le_iSup_of_le huL_mono
      (le_iSup_of_le huL_mem le_rfl)))) (inv_nonneg.mpr hq_pos.le)
  have hb_le : (∑ i : Fin m, (bF i) ^ (p / (k.val : ℝ))) ^ (p / (k.val : ℝ))⁻¹ ≤
      ePVarOn (p / (k.val : ℝ)) (fun x y ↦ X x y k) r t :=
    ENNReal.rpow_le_rpow (le_iSup_of_le m (le_iSup_of_le uR (le_iSup_of_le huR_mono
      (le_iSup_of_le huR_mem le_rfl)))) (inv_nonneg.mpr hq_pos.le)
  have hc_le : (∑ i : Fin m, (cF i) ^ (p / (k.val : ℝ))) ^ (p / (k.val : ℝ))⁻¹ ≤ crossB :=
    sum_rpow_le_of_at_most_one hq_pos
      (fun i ↦ by dsimp only [cF]; split_ifs <;> simp)
      (fun i j hi hj ↦ by
        dsimp only [cF] at hi hj
        have hi' : u i.castSucc < r ∧ r < u i.succ := by
          by_contra h; exact hi (by simp [h])
        have hj' : u j.castSucc < r ∧ r < u j.succ := by
          by_contra h; exact hj (by simp [h])
        exact exists_unique_straddle hu r hi' hj')
  have hsum_all := h1.trans (hm1.trans (add_le_add ha_le (hm2.trans (add_le_add hb_le hc_le))))
  simpa only [add_assoc] using hsum_all

/-- **Chen multiplicative patching (difference of two paths)** in `ℝ≥0∞`. -/
theorem ePVarOn_sub_chen_patch {p : ℝ} (hp : 1 ≤ p) {a b s r t : ℝ}
    {X Y : ℝ → ℝ → TruncatedTensor d N}
    (hX0 : ∀ u v, a ≤ u → u ≤ b → a ≤ v → v ≤ b → X u v 0 = fun _ ↦ 1)
    (hY0 : ∀ u v, a ≤ u → u ≤ b → a ≤ v → v ≤ b → Y u v 0 = fun _ ↦ 1)
    (hchenX : ∀ u v w, a ≤ u → u ≤ b → a ≤ v → v ≤ b → a ≤ w → w ≤ b →
      tensorMul (X u v) (X v w) = X u w)
    (hchenY : ∀ u v w, a ≤ u → u ≤ b → a ≤ v → v ≤ b → a ≤ w → w ≤ b →
      tensorMul (Y u v) (Y v w) = Y u w)
    (has : a ≤ s) (hsr : s ≤ r) (hrt : r ≤ t) (htb : t ≤ b)
    {k : Fin (N + 1)} (hk : 1 ≤ k.val) (hkp : (k.val : ℝ) ≤ p) :
    ePVarOn (p / (k.val : ℝ)) (fun u v ↦ X u v k - Y u v k) s t ≤
      ePVarOn (p / (k.val : ℝ)) (fun u v ↦ X u v k - Y u v k) s r +
      ePVarOn (p / (k.val : ℝ)) (fun u v ↦ X u v k - Y u v k) r t +
      ∑ j ∈ Finset.univ.filter (fun j : Fin (k.val + 1) ↦ 1 ≤ j.val ∧ j.val < k.val),
        (ePVarOn (p / (j.val : ℝ)) (fun u v ↦ X u v ⟨j.val, by omega⟩ -
            Y u v ⟨j.val, by omega⟩) s r *
         ePVarOn (p / ((k.val - j.val : ℕ) : ℝ)) (fun u v ↦ X u v ⟨k.val - j.val, by omega⟩) r t +
         ePVarOn (p / (j.val : ℝ)) (fun u v ↦ Y u v ⟨j.val, by omega⟩) s r *
         ePVarOn (p / ((k.val - j.val : ℕ) : ℝ))
           (fun u v ↦ X u v ⟨k.val - j.val, by omega⟩ - Y u v ⟨k.val - j.val, by omega⟩) r t) := by
  have hk_pos : (0 : ℝ) < (k.val : ℝ) := Nat.cast_pos.mpr (by omega)
  have hq : 1 ≤ p / (k.val : ℝ) := (one_le_div hk_pos).mpr hkp
  have hq_pos : 0 < p / (k.val : ℝ) := zero_lt_one.trans_le hq
  rw [ePVarOn_def, ENNReal.rpow_inv_le_iff hq_pos]
  refine iSup_le fun m ↦ iSup_le fun u ↦ iSup_le fun hu ↦ iSup_le fun hm ↦ ?_
  rw [← ENNReal.rpow_inv_le_iff hq_pos]
  let uL : Fin (m + 1) → ℝ := fun i ↦ min (u i) r
  let uR : Fin (m + 1) → ℝ := fun i ↦ max (u i) r
  have huL_mono : Monotone uL := fun i j hij ↦ min_le_min_right r (hu hij)
  have huR_mono : Monotone uR := fun i j hij ↦ max_le_max_right r (hu hij)
  have huL_mem : ∀ i, uL i ∈ Set.Icc s r := fun i ↦ ⟨le_min (hm i).1 hsr, min_le_right _ _⟩
  have huR_mem : ∀ i, uR i ∈ Set.Icc r t := fun i ↦ ⟨le_max_right _ _, max_le (hm i).2 hrt⟩
  let aF : Fin m → ℝ≥0∞ :=
    fun i ↦ ‖X (uL i.castSucc) (uL i.succ) k - Y (uL i.castSucc) (uL i.succ) k‖ₑ
  let bF : Fin m → ℝ≥0∞ :=
    fun i ↦ ‖X (uR i.castSucc) (uR i.succ) k - Y (uR i.castSucc) (uR i.succ) k‖ₑ
  let crossB : ℝ≥0∞ :=
    ∑ j ∈ Finset.univ.filter (fun j : Fin (k.val + 1) ↦ 1 ≤ j.val ∧ j.val < k.val),
      (ePVarOn (p / (j.val : ℝ)) (fun x y ↦ X x y ⟨j.val, Nat.lt_of_lt_of_le j.isLt k.isLt⟩ -
          Y x y ⟨j.val, Nat.lt_of_lt_of_le j.isLt k.isLt⟩) s r *
       ePVarOn (p / ((k.val - j.val : ℕ) : ℝ))
         (fun x y ↦ X x y ⟨k.val - j.val, Nat.lt_of_le_of_lt (Nat.sub_le _ _) k.isLt⟩) r t +
       ePVarOn (p / (j.val : ℝ))
         (fun x y ↦ Y x y ⟨j.val, Nat.lt_of_lt_of_le j.isLt k.isLt⟩) s r *
       ePVarOn (p / ((k.val - j.val : ℕ) : ℝ))
         (fun x y ↦ X x y ⟨k.val - j.val, Nat.lt_of_le_of_lt (Nat.sub_le _ _) k.isLt⟩ -
           Y x y ⟨k.val - j.val, Nat.lt_of_le_of_lt (Nat.sub_le _ _) k.isLt⟩) r t)
  let cF : Fin m → ℝ≥0∞ := fun i ↦ if u i.castSucc < r ∧ r < u i.succ then crossB else 0
  have hpt : ∀ i : Fin m, ‖X (u i.castSucc) (u i.succ) k - Y (u i.castSucc) (u i.succ) k‖ₑ ≤
      aF i + (bF i + cF i) := fun i ↦ by
    set x := u i.castSucc; set y := u i.succ
    have hxy : x ≤ y := hu (Fin.castSucc_le_succ i)
    have hxI : a ≤ x ∧ x ≤ b := ⟨has.trans (hm i.castSucc).1, (hm i.castSucc).2.trans htb⟩
    have hyI : a ≤ y ∧ y ≤ b := ⟨has.trans (hm i.succ).1, (hm i.succ).2.trans htb⟩
    have hrI : a ≤ r ∧ r ≤ b := ⟨has.trans hsr, hrt.trans htb⟩
    by_cases hyr : y ≤ r
    · have h1 : uL i.castSucc = x := min_eq_left (hxy.trans hyr)
      have h2 : uL i.succ = y := min_eq_left hyr
      have : ‖X x y k - Y x y k‖ₑ = aF i := by simp only [aF, h1, h2]
      rw [this]; exact le_self_add
    · push Not at hyr
      by_cases hrx : r ≤ x
      · have h1 : uR i.castSucc = x := max_eq_left hrx
        have h2 : uR i.succ = y := max_eq_left (hrx.trans hxy)
        have : ‖X x y k - Y x y k‖ₑ = bF i := by simp only [bF, h1, h2]
        rw [this]; exact le_self_add.trans le_add_self
      · push Not at hrx
        have hL1 : uL i.castSucc = x := min_eq_left hrx.le
        have hL2 : uL i.succ = r := min_eq_right hyr.le
        have hR1 : uR i.castSucc = r := max_eq_right hrx.le
        have hR2 : uR i.succ = y := max_eq_left hyr.le
        have hdiff : X x y - Y x y =
            tensorMul (X x r - Y x r) (X r y) + tensorMul (Y x r) (X r y - Y r y) := by
          rw [tensorMul_sub_left, tensorMul_sub_right,
            hchenX x r y hxI.1 hxI.2 hrI.1 hrI.2 hyI.1 hyI.2,
            hchenY x r y hxI.1 hxI.2 hrI.1 hrI.2 hyI.1 hyI.2]
          abel
        have h0_eq : (X x r - Y x r) 0 = 0 := by
          change X x r 0 - Y x r 0 = 0
          rw [hX0 x r hxI.1 hxI.2 hrI.1 hrI.2, hY0 x r hxI.1 hxI.2 hrI.1 hrI.2, sub_self]
        have h0_eq' : (X r y - Y r y) 0 = 0 := by
          change X r y 0 - Y r y 0 = 0
          rw [hX0 r y hrI.1 hrI.2 hyI.1 hyI.2, hY0 r y hrI.1 hrI.2 hyI.1 hyI.2, sub_self]
        have hnorm1 : ‖X r y 0‖ = 1 := by
          rw [hX0 r y hrI.1 hrI.2 hyI.1 hyI.2]
          refine le_antisymm ((pi_norm_le_iff_of_nonneg zero_le_one).mpr fun _ ↦ by simp) ?_
          have := norm_le_pi_norm (fun _ : Fin (0 : Fin (N + 1)).val → Fin d ↦ (1 : ℝ))
            (fun i ↦ False.elim (by have := i.isLt; simp at this))
          simpa using this
        have hnorm2 : ‖Y x r 0‖ = 1 := by
          rw [hY0 x r hxI.1 hxI.2 hrI.1 hrI.2]
          refine le_antisymm ((pi_norm_le_iff_of_nonneg zero_le_one).mpr fun _ ↦ by simp) ?_
          have := norm_le_pi_norm (fun _ : Fin (0 : Fin (N + 1)).val → Fin d ↦ (1 : ℝ))
            (fun i ↦ False.elim (by have := i.isLt; simp at this))
          simpa using this
        have hnorm_tot : ‖X x y k - Y x y k‖ ≤ ‖X x r k - Y x r k‖ + ‖X r y k - Y r y k‖ +
            ∑ j ∈ Finset.univ.filter (fun j : Fin (k.val + 1) ↦ 1 ≤ j.val ∧ j.val < k.val),
              (‖X x r ⟨j.val, Nat.lt_of_lt_of_le j.isLt k.isLt⟩ -
                  Y x r ⟨j.val, Nat.lt_of_lt_of_le j.isLt k.isLt⟩‖ *
                ‖X r y ⟨k.val - j.val, Nat.lt_of_le_of_lt (Nat.sub_le _ _) k.isLt⟩‖ +
               ‖Y x r ⟨j.val, Nat.lt_of_lt_of_le j.isLt k.isLt⟩‖ *
                ‖X r y ⟨k.val - j.val, Nat.lt_of_le_of_lt (Nat.sub_le _ _) k.isLt⟩ -
                  Y r y ⟨k.val - j.val, Nat.lt_of_le_of_lt (Nat.sub_le _ _) k.isLt⟩‖) := by
          have hk_eq : X x y k - Y x y k =
              tensorMul (X x r - Y x r) (X r y) k + tensorMul (Y x r) (X r y - Y r y) k :=
            congrFun hdiff k
          rw [hk_eq]
          refine (norm_add_le _ _).trans ?_
          have hA := norm_tensorMul_apply_le (X x r - Y x r) (X r y) k
          have hB := norm_tensorMul_apply_le (Y x r) (X r y - Y r y) k
          have hsplit : ∀ g : Fin (k.val + 1) → ℝ,
              ∑ j : Fin (k.val + 1), g j = g 0 + g (Fin.last k.val) +
                ∑ j ∈ Finset.univ.filter (fun j : Fin (k.val + 1) ↦ 1 ≤ j.val ∧
                    j.val < k.val), g j := by
            intro g
            have hne : (0 : Fin (k.val + 1)) ≠ Fin.last k.val := fun h ↦ by
              have := congrArg Fin.val h; simp at this; omega
            have hunion : (Finset.univ : Finset (Fin (k.val + 1))) =
                {0, Fin.last k.val} ∪
                  Finset.univ.filter (fun j : Fin (k.val + 1) ↦ 1 ≤ j.val ∧ j.val < k.val) := by
              ext j; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_insert,
                Finset.mem_singleton, Finset.mem_filter, true_and, true_iff]
              by_cases h0j : j.val = 0
              · left; left; exact Fin.ext h0j
              · by_cases hkj : j.val = k.val
                · left; right; exact Fin.ext hkj
                · right; omega
            have hdisj : Disjoint ({0, Fin.last k.val} : Finset (Fin (k.val + 1)))
                (Finset.univ.filter (fun j : Fin (k.val + 1) ↦ 1 ≤ j.val ∧ j.val < k.val)) := by
              rw [Finset.disjoint_left]
              intro j hj1 hj2
              simp only [Finset.mem_insert, Finset.mem_singleton] at hj1
              have hj2' := (Finset.mem_filter.mp hj2).2
              rcases hj1 with rfl | rfl <;> simp at hj2'
            conv_lhs => rw [hunion]
            rw [Finset.sum_union hdisj, Finset.sum_pair hne]
          let gA : Fin (k.val + 1) → ℝ := fun j ↦
            ‖(X x r - Y x r) ⟨j.val, Nat.lt_of_lt_of_le j.isLt k.isLt⟩‖ *
              ‖X r y ⟨k.val - j.val, Nat.lt_of_le_of_lt (Nat.sub_le _ _) k.isLt⟩‖
          let gB : Fin (k.val + 1) → ℝ := fun j ↦
            ‖Y x r ⟨j.val, Nat.lt_of_lt_of_le j.isLt k.isLt⟩‖ *
              ‖(X r y - Y r y) ⟨k.val - j.val, Nat.lt_of_le_of_lt (Nat.sub_le _ _) k.isLt⟩‖
          have hA' : ‖tensorMul (X x r - Y x r) (X r y) k‖ ≤ ∑ j : Fin (k.val + 1), gA j := hA
          have hB' : ‖tensorMul (Y x r) (X r y - Y r y) k‖ ≤ ∑ j : Fin (k.val + 1), gB j := hB
          rw [hsplit gA] at hA'
          rw [hsplit gB] at hB'
          have hA0 : gA 0 = 0 := by
            dsimp only [gA]
            rw [norm_tensor_congr (X x r - Y x r) (Fin.ext rfl :
                (⟨(0 : Fin (k.val + 1)).val, _⟩ : Fin (N + 1)) = 0), h0_eq, norm_zero, zero_mul]
          have hAl : gA (Fin.last k.val) = ‖X x r k - Y x r k‖ := by
            dsimp only [gA]
            rw [norm_tensor_congr (X x r - Y x r) (Fin.ext rfl :
                (⟨(Fin.last k.val).val, _⟩ : Fin (N + 1)) = k),
              norm_tensor_congr (X r y) (Fin.ext (by simp) :
                (⟨k.val - (Fin.last k.val).val, _⟩ : Fin (N + 1)) = 0),
              hnorm1, mul_one]; rfl
          have hB0 : gB 0 = ‖X r y k - Y r y k‖ := by
            dsimp only [gB]
            rw [norm_tensor_congr (Y x r) (Fin.ext rfl :
                (⟨(0 : Fin (k.val + 1)).val, _⟩ : Fin (N + 1)) = 0),
              norm_tensor_congr (X r y - Y r y) (Fin.ext (by simp) :
                (⟨k.val - (0 : Fin (k.val + 1)).val, _⟩ : Fin (N + 1)) = k),
              hnorm2, one_mul]; rfl
          have hBl : gB (Fin.last k.val) = 0 := by
            dsimp only [gB]
            rw [norm_tensor_congr (X r y - Y r y) (Fin.ext (by simp) :
                (⟨k.val - (Fin.last k.val).val, _⟩ : Fin (N + 1)) = 0),
              h0_eq', norm_zero, mul_zero]
          rw [hA0, hAl, zero_add] at hA'
          rw [hB0, hBl, add_zero] at hB'
          dsimp only [gA, gB, Pi.sub_apply] at hA' hB'
          rw [Finset.sum_add_distrib]
          linarith
        have hcross_le : ENNReal.ofReal (∑ j ∈ Finset.univ.filter
            (fun j : Fin (k.val + 1) ↦ 1 ≤ j.val ∧ j.val < k.val),
            (‖X x r ⟨j.val, Nat.lt_of_lt_of_le j.isLt k.isLt⟩ -
                Y x r ⟨j.val, Nat.lt_of_lt_of_le j.isLt k.isLt⟩‖ *
              ‖X r y ⟨k.val - j.val, Nat.lt_of_le_of_lt (Nat.sub_le _ _) k.isLt⟩‖ +
             ‖Y x r ⟨j.val, Nat.lt_of_lt_of_le j.isLt k.isLt⟩‖ *
              ‖X r y ⟨k.val - j.val, Nat.lt_of_le_of_lt (Nat.sub_le _ _) k.isLt⟩ -
                Y r y ⟨k.val - j.val, Nat.lt_of_le_of_lt (Nat.sub_le _ _) k.isLt⟩‖)) ≤ crossB := by
          rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ by positivity]
          refine Finset.sum_le_sum fun j hj ↦ ?_
          have hj' := (Finset.mem_filter.mp hj).2
          have hqj : 0 < p / (j.val : ℝ) := div_pos (zero_lt_one.trans_le hp)
            (Nat.cast_pos.mpr (by omega))
          have hqkj : 0 < p / ((k.val - j.val : ℕ) : ℝ) := div_pos (zero_lt_one.trans_le hp)
            (Nat.cast_pos.mpr (by omega))
          rw [ENNReal.ofReal_add (by positivity) (by positivity),
            ENNReal.ofReal_mul (norm_nonneg _), ENNReal.ofReal_mul (norm_nonneg _),
            ofReal_norm, ofReal_norm, ofReal_norm, ofReal_norm]
          exact add_le_add
            (mul_le_mul'
              (enorm_le_ePVarOn hqj (fun u v ↦ X u v ⟨j.val, Nat.lt_of_lt_of_le j.isLt k.isLt⟩ -
                Y u v ⟨j.val, Nat.lt_of_lt_of_le j.isLt k.isLt⟩) (hm i.castSucc).1 hrx.le le_rfl)
              (enorm_le_ePVarOn hqkj
                (fun u v ↦ X u v ⟨k.val - j.val, Nat.lt_of_le_of_lt (Nat.sub_le _ _) k.isLt⟩)
                le_rfl hyr.le (hm i.succ).2))
            (mul_le_mul'
              (enorm_le_ePVarOn hqj (fun u v ↦ Y u v ⟨j.val, Nat.lt_of_lt_of_le j.isLt k.isLt⟩)
                (hm i.castSucc).1 hrx.le le_rfl)
              (enorm_le_ePVarOn hqkj
                (fun u v ↦ X u v ⟨k.val - j.val, Nat.lt_of_le_of_lt (Nat.sub_le _ _) k.isLt⟩ -
                  Y u v ⟨k.val - j.val, Nat.lt_of_le_of_lt (Nat.sub_le _ _) k.isLt⟩)
                le_rfl hyr.le (hm i.succ).2))
        have hcF_eq : cF i = crossB := by
          dsimp only [cF]; split_ifs with h
          · rfl
          · exact absurd ⟨hrx, hyr⟩ h
        rw [← ofReal_norm]
        refine (ENNReal.ofReal_le_ofReal hnorm_tot).trans ?_
        rw [ENNReal.ofReal_add (add_nonneg (norm_nonneg _) (norm_nonneg _))
          (Finset.sum_nonneg fun _ _ ↦ by positivity),
          ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _), ofReal_norm, ofReal_norm,
          show ‖X x r k - Y x r k‖ₑ = aF i by simp only [aF, hL1, hL2],
          show ‖X r y k - Y r y k‖ₑ = bF i by simp only [bF, hR1, hR2], hcF_eq, add_assoc]
        exact add_le_add_right (add_le_add_right hcross_le _) _
  have h1 : (∑ i : Fin m, (‖X (u i.castSucc) (u i.succ) k - Y (u i.castSucc) (u i.succ) k‖ₑ) ^
        (p / (k.val : ℝ))) ^ (p / (k.val : ℝ))⁻¹ ≤
      (∑ i : Fin m, (aF i + (bF i + cF i)) ^ (p / (k.val : ℝ))) ^ (p / (k.val : ℝ))⁻¹ :=
    ENNReal.rpow_le_rpow
      (Finset.sum_le_sum fun i _ ↦ ENNReal.rpow_le_rpow (hpt i) hq_pos.le)
      (inv_nonneg.mpr hq_pos.le)
  have hm1 := ENNReal.Lp_add_le Finset.univ aF (fun i ↦ bF i + cF i) hq
  have hm2 := ENNReal.Lp_add_le Finset.univ bF cF hq
  rw [one_div] at hm1 hm2
  have ha_le : (∑ i : Fin m, (aF i) ^ (p / (k.val : ℝ))) ^ (p / (k.val : ℝ))⁻¹ ≤
      ePVarOn (p / (k.val : ℝ)) (fun x y ↦ X x y k - Y x y k) s r :=
    ENNReal.rpow_le_rpow (le_iSup_of_le m (le_iSup_of_le uL (le_iSup_of_le huL_mono
      (le_iSup_of_le huL_mem le_rfl)))) (inv_nonneg.mpr hq_pos.le)
  have hb_le : (∑ i : Fin m, (bF i) ^ (p / (k.val : ℝ))) ^ (p / (k.val : ℝ))⁻¹ ≤
      ePVarOn (p / (k.val : ℝ)) (fun x y ↦ X x y k - Y x y k) r t :=
    ENNReal.rpow_le_rpow (le_iSup_of_le m (le_iSup_of_le uR (le_iSup_of_le huR_mono
      (le_iSup_of_le huR_mem le_rfl)))) (inv_nonneg.mpr hq_pos.le)
  have hc_le : (∑ i : Fin m, (cF i) ^ (p / (k.val : ℝ))) ^ (p / (k.val : ℝ))⁻¹ ≤ crossB :=
    sum_rpow_le_of_at_most_one hq_pos
      (fun i ↦ by dsimp only [cF]; split_ifs <;> simp)
      (fun i j hi hj ↦ by
        dsimp only [cF] at hi hj
        have hi' : u i.castSucc < r ∧ r < u i.succ := by by_contra h; exact hi (by simp [h])
        have hj' : u j.castSucc < r ∧ r < u j.succ := by by_contra h; exact hj (by simp [h])
        exact exists_unique_straddle hu r hi' hj')
  have hsum_all := h1.trans (hm1.trans (add_le_add ha_le (hm2.trans (add_le_add hb_le hc_le))))
  simpa only [add_assoc] using hsum_all

/-- Real-valued Chen patching for a single path. -/
theorem pVarOn_chen_patch {p : ℝ} (hp : 1 ≤ p) {a b s r t : ℝ}
    {X : ℝ → ℝ → TruncatedTensor d N}
    (hX0 : ∀ u v, a ≤ u → u ≤ b → a ≤ v → v ≤ b → X u v 0 = fun _ ↦ 1)
    (hchen : ∀ u v w, a ≤ u → u ≤ b → a ≤ v → v ≤ b → a ≤ w → w ≤ b →
      tensorMul (X u v) (X v w) = X u w)
    (hfin : ∀ j : Fin (N + 1), 1 ≤ j.val → ePVarOn (p / (j.val : ℝ)) (fun u v ↦ X u v j) a b ≠ ⊤)
    (has : a ≤ s) (hsr : s ≤ r) (hrt : r ≤ t) (htb : t ≤ b)
    {k : Fin (N + 1)} (hk : 1 ≤ k.val) (hkp : (k.val : ℝ) ≤ p) :
    pVarOn (p / (k.val : ℝ)) (fun u v ↦ X u v k) s t ≤
      pVarOn (p / (k.val : ℝ)) (fun u v ↦ X u v k) s r +
      pVarOn (p / (k.val : ℝ)) (fun u v ↦ X u v k) r t +
      ∑ j ∈ Finset.univ.filter (fun j : Fin (k.val + 1) ↦ 1 ≤ j.val ∧ j.val < k.val),
        pVarOn (p / (j.val : ℝ)) (fun u v ↦ X u v ⟨j.val, by omega⟩) s r *
        pVarOn (p / ((k.val - j.val : ℕ) : ℝ)) (fun u v ↦ X u v ⟨k.val - j.val, by omega⟩) r t := by
  have he := ePVarOn_chen_patch hp hX0 hchen has hsr hrt htb hk hkp
  have hfin_sub : ∀ (j : Fin (N + 1)) (hj : 1 ≤ j.val) {u v : ℝ}, a ≤ u → v ≤ b →
      ePVarOn (p / (j.val : ℝ)) (fun x y ↦ X x y j) u v ≠ ⊤ := fun j hj _ _ hu hv ↦
    ne_top_of_le_ne_top (hfin j hj)
      (ePVarOn_mono_Icc (div_pos (zero_lt_one.trans_le hp) (Nat.cast_pos.mpr (by omega))) _ hu hv)
  have hterm_ne : ∀ j ∈ Finset.univ.filter (fun j : Fin (k.val + 1) ↦ 1 ≤ j.val ∧ j.val < k.val),
      ePVarOn (p / (j.val : ℝ)) (fun u v ↦ X u v ⟨j.val, by omega⟩) s r *
      ePVarOn (p / ((k.val - j.val : ℕ) : ℝ)) (fun u v ↦ X u v ⟨k.val -
          j.val, by omega⟩) r t ≠ ⊤ := by
    intro j hj
    have hj' := (Finset.mem_filter.mp hj).2
    exact ENNReal.mul_ne_top (hfin_sub ⟨j.val, Nat.lt_of_lt_of_le j.isLt k.isLt⟩ hj'.1 has
        (hrt.trans htb))
      (hfin_sub ⟨k.val -
          j.val, Nat.lt_of_le_of_lt (Nat.sub_le _ _) k.isLt⟩ (Nat.sub_pos_of_lt hj'.2)
        (has.trans hsr) htb)
  have hsum_ne : (∑ j ∈ Finset.univ.filter (fun j : Fin (k.val + 1) ↦ 1 ≤ j.val ∧ j.val < k.val),
      ePVarOn (p / (j.val : ℝ)) (fun u v ↦ X u v ⟨j.val, by omega⟩) s r *
      ePVarOn (p / ((k.val - j.val : ℕ) : ℝ)) (fun u v ↦ X u v ⟨k.val -
          j.val, by omega⟩) r t) ≠ ⊤ :=
    ENNReal.sum_ne_top.mpr hterm_ne
  have hsr_ne := hfin_sub k hk has (hrt.trans htb)
  have hrt_ne := hfin_sub k hk (has.trans hsr) htb
  rw [pVarOn_def]
  refine (ENNReal.toReal_mono
    (ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨hsr_ne, hrt_ne⟩, hsum_ne⟩) he).trans_eq ?_
  rw [ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨hsr_ne, hrt_ne⟩) hsum_ne,
    ENNReal.toReal_add hsr_ne hrt_ne, ENNReal.toReal_sum hterm_ne]
  congr 1
  exact Finset.sum_congr rfl fun j _ ↦ ENNReal.toReal_mul

/-- Real-valued Chen patching for the difference of two paths. -/
theorem pVarOn_sub_chen_patch {p : ℝ} (hp : 1 ≤ p) {a b s r t : ℝ}
    {X Y : ℝ → ℝ → TruncatedTensor d N}
    (hX0 : ∀ u v, a ≤ u → u ≤ b → a ≤ v → v ≤ b → X u v 0 = fun _ ↦ 1)
    (hY0 : ∀ u v, a ≤ u → u ≤ b → a ≤ v → v ≤ b → Y u v 0 = fun _ ↦ 1)
    (hchenX : ∀ u v w, a ≤ u → u ≤ b → a ≤ v → v ≤ b → a ≤ w → w ≤ b →
      tensorMul (X u v) (X v w) = X u w)
    (hchenY : ∀ u v w, a ≤ u → u ≤ b → a ≤ v → v ≤ b → a ≤ w → w ≤ b →
      tensorMul (Y u v) (Y v w) = Y u w)
    (hfinX : ∀ j : Fin (N + 1), 1 ≤ j.val → ePVarOn (p / (j.val : ℝ)) (fun u v ↦ X u v j) a b ≠ ⊤)
    (hfinY : ∀ j : Fin (N + 1), 1 ≤ j.val → ePVarOn (p / (j.val : ℝ)) (fun u v ↦ Y u v j) a b ≠ ⊤)
    (has : a ≤ s) (hsr : s ≤ r) (hrt : r ≤ t) (htb : t ≤ b)
    {k : Fin (N + 1)} (hk : 1 ≤ k.val) (hkp : (k.val : ℝ) ≤ p) :
    pVarOn (p / (k.val : ℝ)) (fun u v ↦ X u v k - Y u v k) s t ≤
      pVarOn (p / (k.val : ℝ)) (fun u v ↦ X u v k - Y u v k) s r +
      pVarOn (p / (k.val : ℝ)) (fun u v ↦ X u v k - Y u v k) r t +
      ∑ j ∈ Finset.univ.filter (fun j : Fin (k.val + 1) ↦ 1 ≤ j.val ∧ j.val < k.val),
        (pVarOn (p / (j.val : ℝ)) (fun u v ↦ X u v ⟨j.val, by omega⟩ -
            Y u v ⟨j.val, by omega⟩) s r *
         pVarOn (p / ((k.val - j.val : ℕ) : ℝ)) (fun u v ↦ X u v ⟨k.val - j.val, by omega⟩) r t +
         pVarOn (p / (j.val : ℝ)) (fun u v ↦ Y u v ⟨j.val, by omega⟩) s r *
         pVarOn (p / ((k.val - j.val : ℕ) : ℝ))
           (fun u v ↦ X u v ⟨k.val - j.val, by omega⟩ - Y u v ⟨k.val - j.val, by omega⟩) r t) := by
  have he := ePVarOn_sub_chen_patch hp hX0 hY0 hchenX hchenY has hsr hrt htb hk hkp
  have hfinX_sub : ∀ (j : Fin (N + 1)) (hj : 1 ≤ j.val) {u v : ℝ}, a ≤ u → v ≤ b →
      ePVarOn (p / (j.val : ℝ)) (fun x y ↦ X x y j) u v ≠ ⊤ := fun j hj _ _ hu hv ↦
    ne_top_of_le_ne_top (hfinX j hj)
      (ePVarOn_mono_Icc (div_pos (zero_lt_one.trans_le hp) (Nat.cast_pos.mpr (by omega))) _ hu hv)
  have hfinY_sub : ∀ (j : Fin (N + 1)) (hj : 1 ≤ j.val) {u v : ℝ}, a ≤ u → v ≤ b →
      ePVarOn (p / (j.val : ℝ)) (fun x y ↦ Y x y j) u v ≠ ⊤ := fun j hj _ _ hu hv ↦
    ne_top_of_le_ne_top (hfinY j hj)
      (ePVarOn_mono_Icc (div_pos (zero_lt_one.trans_le hp) (Nat.cast_pos.mpr (by omega))) _ hu hv)
  have hfinD_sub : ∀ (j : Fin (N + 1)) (hj : 1 ≤ j.val) (hjp : (j.val : ℝ) ≤ p) {u v : ℝ},
      a ≤ u → v ≤ b → ePVarOn (p / (j.val : ℝ)) (fun x y ↦ X x y j - Y x y j) u v ≠ ⊤ :=
    fun j hj hjp u v hu hv ↦ by
      have hqj : 1 ≤ p / (j.val : ℝ) := (one_le_div (Nat.cast_pos.mpr (by omega))).mpr hjp
      have hle : ePVarOn (p / (j.val : ℝ)) (fun x y ↦ X x y j - Y x y j) u v ≤
          ePVarOn (p / (j.val : ℝ)) (fun x y ↦ X x y j) u v +
          ePVarOn (p / (j.val : ℝ)) (fun x y ↦ Y x y j) u v := by
        rw [show (fun x y ↦ X x y j - Y x y j) = fun x y ↦ X x y j + -Y x y j from
          funext fun _ ↦ funext fun _ ↦ sub_eq_add_neg _ _]
        exact (ePVarOn_add_le hqj _ _ u v).trans_eq (by rw [ePVarOn_neg])
      exact ne_top_of_le_ne_top
        (ENNReal.add_ne_top.mpr ⟨hfinX_sub j hj hu hv, hfinY_sub j hj hu hv⟩) hle
  have hterm_ne : ∀ j ∈ Finset.univ.filter (fun j : Fin (k.val + 1) ↦ 1 ≤ j.val ∧ j.val < k.val),
      (ePVarOn (p / (j.val : ℝ)) (fun u v ↦ X u v ⟨j.val, Nat.lt_of_lt_of_le j.isLt k.isLt⟩ -
          Y u v ⟨j.val, Nat.lt_of_lt_of_le j.isLt k.isLt⟩) s r *
       ePVarOn (p / ((k.val - j.val : ℕ) : ℝ))
         (fun u v ↦ X u v ⟨k.val - j.val, Nat.lt_of_le_of_lt (Nat.sub_le _ _) k.isLt⟩) r t +
       ePVarOn (p / (j.val : ℝ)) (fun u v ↦ Y u v ⟨j.val, Nat.lt_of_lt_of_le j.isLt k.isLt⟩) s r *
       ePVarOn (p / ((k.val - j.val : ℕ) : ℝ))
         (fun u v ↦ X u v ⟨k.val - j.val, Nat.lt_of_le_of_lt (Nat.sub_le _ _) k.isLt⟩ -
           Y u v ⟨k.val - j.val, Nat.lt_of_le_of_lt (Nat.sub_le _ _) k.isLt⟩) r t) ≠ ⊤ := by
    intro j hj
    have hj' := (Finset.mem_filter.mp hj).2
    have hjp : (j.val : ℝ) ≤ p := (Nat.cast_le.mpr hj'.2.le).trans hkp
    have hkjp : ((k.val - j.val : ℕ) : ℝ) ≤ p := (Nat.cast_le.mpr (Nat.sub_le _ _)).trans hkp
    exact ENNReal.add_ne_top.mpr
      ⟨ENNReal.mul_ne_top
        (hfinD_sub ⟨j.val, Nat.lt_of_lt_of_le j.isLt k.isLt⟩ hj'.1 hjp has (hrt.trans htb))
        (hfinX_sub ⟨k.val -
            j.val, Nat.lt_of_le_of_lt (Nat.sub_le _ _) k.isLt⟩ (Nat.sub_pos_of_lt hj'.2)
          (has.trans hsr) htb),
       ENNReal.mul_ne_top (hfinY_sub ⟨j.val, Nat.lt_of_lt_of_le j.isLt k.isLt⟩ hj'.1 has
           (hrt.trans htb))
        (hfinD_sub ⟨k.val -
            j.val, Nat.lt_of_le_of_lt (Nat.sub_le _ _) k.isLt⟩ (Nat.sub_pos_of_lt hj'.2)
          hkjp (has.trans hsr) htb)⟩
  have hsum_ne := ENNReal.sum_ne_top.mpr hterm_ne
  have hsr_ne := hfinD_sub k hk hkp has (hrt.trans htb)
  have hrt_ne := hfinD_sub k hk hkp (has.trans hsr) htb
  rw [pVarOn_def]
  refine (ENNReal.toReal_mono
    (ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨hsr_ne, hrt_ne⟩, hsum_ne⟩) he).trans_eq ?_
  rw [ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨hsr_ne, hrt_ne⟩) hsum_ne,
    ENNReal.toReal_add hsr_ne hrt_ne, ENNReal.toReal_sum hterm_ne]
  congr 1
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj' := (Finset.mem_filter.mp hj).2
  have hjp : (j.val : ℝ) ≤ p := (Nat.cast_le.mpr hj'.2.le).trans hkp
  have hkjp : ((k.val - j.val : ℕ) : ℝ) ≤ p := (Nat.cast_le.mpr (Nat.sub_le _ _)).trans hkp
  rw [ENNReal.toReal_add
    (ENNReal.mul_ne_top (hfinD_sub ⟨j.val, Nat.lt_of_lt_of_le j.isLt k.isLt⟩ hj'.1 hjp has
        (hrt.trans htb))
      (hfinX_sub ⟨k.val -
          j.val, Nat.lt_of_le_of_lt (Nat.sub_le _ _) k.isLt⟩ (Nat.sub_pos_of_lt hj'.2)
        (has.trans hsr) htb))
    (ENNReal.mul_ne_top (hfinY_sub ⟨j.val, Nat.lt_of_lt_of_le j.isLt k.isLt⟩ hj'.1 has
        (hrt.trans htb))
      (hfinD_sub ⟨k.val -
          j.val, Nat.lt_of_le_of_lt (Nat.sub_le _ _) k.isLt⟩ (Nat.sub_pos_of_lt hj'.2)
        hkjp (has.trans hsr) htb)),
    ENNReal.toReal_mul, ENNReal.toReal_mul]
  rfl


end ChenPatching

end ProbabilityTheory
