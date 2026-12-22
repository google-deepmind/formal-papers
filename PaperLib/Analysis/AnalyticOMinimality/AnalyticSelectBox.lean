module

public import PaperLib.Analysis.AnalyticOMinimality.AnalyticOMinimal

import PaperLib.Analysis.AnalyticOMinimality.AnalyticGerm
import PaperLib.Analysis.AnalyticOMinimality.AnalyticRoots
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Analytic.Uniqueness
import TauCeti.Analysis.Analytic.Complexification.Weierstrass
import TauCeti.Analysis.Analytic.SingularDirection
import TauCeti.Geometry.RealAlgebraic.CAD.Existence
import TauCeti.Geometry.RealAlgebraic.Semialgebraic.QuantifierElimination

/-!
# Compact-Box Analytic Witness Selection Helpers

Provides finite `L^*`-term tuple merging, the inductive compact-box selection predicate
`FirstOrder.Language.SelectHyp`, the Weierstrass selection step, and the local Noetherian
factorization selection step (`FirstOrder.Language.exists_local_noetherian_select`).
-/

@[expose] public section

open Filter Topology

namespace FirstOrder.Language

/-! ### 1. Finite Tuple Merging, Box, Linear, and Semialgebraic Helpers -/

theorem exists_fin_termMap_concat {F : Real.FunctionFamily} {k m : ℕ}
    {P₁ P₂ : (Fin k → ℝ) → Prop} {Q : (Fin k → ℝ) → (Fin m → ℝ) → Prop}
    (h₁ : ∃ (R₁ : ℕ) (τ₁ : Fin R₁ → (Fin k → ℝ) → (Fin m → ℝ)),
      (∀ r j, IsTermFun F (fun x ↦ τ₁ r x j)) ∧ ∀ x, P₁ x → ∃ r, Q x (τ₁ r x))
    (h₂ : ∃ (R₂ : ℕ) (τ₂ : Fin R₂ → (Fin k → ℝ) → (Fin m → ℝ)),
      (∀ r j, IsTermFun F (fun x ↦ τ₂ r x j)) ∧ ∀ x, P₂ x → ∃ r, Q x (τ₂ r x)) :
    ∃ (R : ℕ) (τ : Fin R → (Fin k → ℝ) → (Fin m → ℝ)),
      (∀ r j, IsTermFun F (fun x ↦ τ r x j)) ∧ ∀ x, P₁ x ∨ P₂ x → ∃ r, Q x (τ r x) := by
  rcases h₁ with ⟨R₁, τ₁, hτ₁, hc₁⟩
  rcases h₂ with ⟨R₂, τ₂, hτ₂, hc₂⟩
  refine ⟨R₁ + R₂, Fin.addCases τ₁ τ₂, fun r j ↦ ?_, fun x hx ↦ ?_⟩
  · refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) r
    · simpa using hτ₁ a j
    · simpa using hτ₂ b j
  · rcases hx with h | h
    · obtain ⟨a, ha⟩ := hc₁ x h
      exact ⟨Fin.castAdd R₂ a, by simpa using ha⟩
    · obtain ⟨b, hb⟩ := hc₂ x h
      exact ⟨Fin.natAdd R₁ b, by simpa using hb⟩

theorem exists_fin_termMap_biUnion {F : Real.FunctionFamily} {ι : Type*} {k m : ℕ}
    (s : Finset ι) {P : ι → (Fin k → ℝ) → Prop} {Q : (Fin k → ℝ) → (Fin m → ℝ) → Prop}
    (h : ∀ i ∈ s, ∃ (R : ℕ) (τ : Fin R → (Fin k → ℝ) → (Fin m → ℝ)),
      (∀ r j, IsTermFun F (fun x ↦ τ r x j)) ∧ ∀ x, P i x → ∃ r, Q x (τ r x)) :
    ∃ (R : ℕ) (τ : Fin R → (Fin k → ℝ) → (Fin m → ℝ)),
      (∀ r j, IsTermFun F (fun x ↦ τ r x j)) ∧ ∀ x, (∃ i ∈ s, P i x) → ∃ r, Q x (τ r x) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, Fin.elim0, fun r ↦ Fin.elim0 r, fun _ ⟨_, hi, _⟩ ↦ by simp at hi⟩
  | insert a s ha ih =>
    have h1 := h a (Finset.mem_insert_self a s)
    have h2 := ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi)
    rcases exists_fin_termMap_concat h1 h2 with ⟨R, τ, hτ, hc⟩
    refine ⟨R, τ, hτ, fun x ⟨i, hi, hP⟩ ↦ hc x ?_⟩
    rcases Finset.mem_insert.mp hi with rfl | his
    · exact Or.inl hP
    · exact Or.inr ⟨i, his, hP⟩

theorem exists_fin_termMap_iUnion {F : Real.FunctionFamily} {ι : Type*} [Finite ι]
    {k m : ℕ} {P : ι → (Fin k → ℝ) → Prop} {Q : (Fin k → ℝ) → (Fin m → ℝ) → Prop}
    (h : ∀ i : ι, ∃ (R : ℕ) (τ : Fin R → (Fin k → ℝ) → (Fin m → ℝ)),
      (∀ r j, IsTermFun F (fun x ↦ τ r x j)) ∧ ∀ x, P i x → ∃ r, Q x (τ r x)) :
    ∃ (R : ℕ) (τ : Fin R → (Fin k → ℝ) → (Fin m → ℝ)),
      (∀ r j, IsTermFun F (fun x ↦ τ r x j)) ∧ ∀ x, (∃ i, P i x) → ∃ r, Q x (τ r x) := by
  classical
  let ft := Fintype.ofFinite ι
  rcases exists_fin_termMap_biUnion ft.elems (P := P) (Q := Q) (fun i _ ↦ h i) with
    ⟨R, τ, hτ, hc⟩
  exact ⟨R, τ, hτ, fun x ⟨i, hi⟩ ↦ hc x ⟨i, ft.complete i, hi⟩⟩

private lemma compactBox_inter {m : ℕ} (a₁ b₁ a₂ b₂ : Fin m → ℝ) :
    Real.compactBox a₁ b₁ ∩ Real.compactBox a₂ b₂ =
      Real.compactBox (fun i ↦ max (a₁ i) (a₂ i)) (fun i ↦ min (b₁ i) (b₂ i)) := by
  ext x
  simp only [Set.mem_inter_iff, Real.mem_compactBox_iff, max_le_iff, le_min_iff, ← forall_and]
  exact forall_congr' fun _ ↦ by tauto

lemma isCompact_compactBox {m : ℕ} (a b : Fin m → ℝ) :
    IsCompact (Real.compactBox a b) := by
  rw [Real.compactBox_def]; exact isCompact_univ_pi fun _ ↦ isCompact_Icc

lemma isOpen_wOpenBox {m : ℕ} (a b : Fin m → ℝ) :
    IsOpen (Set.pi Set.univ fun i : Fin m ↦ Set.Ioo (a i) (b i)) :=
  isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioo

private lemma exists_pos_compactBox_subset_nhds {m : ℕ} {x₀ : Fin m → ℝ}
    {s : Set (Fin m → ℝ)} (hs : s ∈ 𝓝 x₀) :
    ∃ r : ℝ, 0 < r ∧ Real.compactBox (fun i ↦ x₀ i - r) (fun i ↦ x₀ i + r) ⊆ s := by
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hs
  refine ⟨ε / 2, half_pos hε, fun x hx ↦ hball ?_⟩
  rw [Metric.mem_ball, dist_pi_lt_iff hε]
  intro i
  have hxi := (Real.mem_compactBox_iff.mp hx) i
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

lemma openBox_subset_compactBox {m : ℕ} (a b : Fin m → ℝ) :
    Set.pi Set.univ (fun i : Fin m ↦ Set.Ioo (a i) (b i)) ⊆ Real.compactBox a b := by
  intro x hx
  rw [Real.mem_compactBox_iff]
  intro i
  exact ⟨(hx i (Set.mem_univ i)).1.le, (hx i (Set.mem_univ i)).2.le⟩

private lemma mem_openBox_radius {m : ℕ} (x₀ : Fin m → ℝ) {r : ℝ} (hr : 0 < r) :
    x₀ ∈ Set.pi Set.univ (fun i : Fin m ↦ Set.Ioo (x₀ i - r) (x₀ i + r)) :=
  fun i _ ↦ ⟨by linarith, by linarith⟩

private lemma analyticAt_eval_mvPolynomial {E σ : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {x₀ : E} {φ : σ → E → ℝ} (hφ : ∀ i, AnalyticAt ℝ (φ i) x₀)
    (P : MvPolynomial σ ℝ) :
    AnalyticAt ℝ (fun x ↦ MvPolynomial.eval (fun i ↦ φ i x) P) x₀ := by
  induction P using MvPolynomial.induction_on with
  | C r => simpa only [MvPolynomial.eval_C] using analyticAt_const
  | add p q ihp ihq =>
    convert ihp.add ihq using 1
    ext x; simp
  | mul_X p i ihp =>
    convert ihp.mul (hφ i) using 1
    ext x; simp

private noncomputable def splitLastCLE (m : ℕ) :
    (Fin (m + 1) → ℝ) ≃L[ℝ] (Fin m → ℝ) × ℝ :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun y ↦ (Fin.init y, y (Fin.last m))
      invFun := fun p ↦ Fin.snoc p.1 p.2
      left_inv := fun y ↦ Fin.snoc_init_self y
      right_inv := fun ⟨u, t⟩ ↦ Prod.ext (by simp) (by simp)
      map_add' := fun _ _ ↦ Prod.ext (by ext i; simp [Fin.init]) rfl
      map_smul' := fun _ _ ↦ Prod.ext (by ext i; simp [Fin.init]) rfl }

private noncomputable def splitAppendCLE (k m : ℕ) :
    (Fin (k + m) → ℝ) ≃L[ℝ] (Fin k → ℝ) × (Fin m → ℝ) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun z ↦ (z ∘ Fin.castAdd m, z ∘ Fin.natAdd k)
      invFun := fun p ↦ Fin.append p.1 p.2
      left_inv := fun z ↦ by
        ext i; refine Fin.addCases (fun _ ↦ ?_) (fun _ ↦ ?_) i <;> simp
      right_inv := fun ⟨x, u⟩ ↦ Prod.ext (funext (Fin.append_left x u))
        (funext (Fin.append_right x u))
      map_add' := fun _ _ ↦ Prod.ext rfl rfl
      map_smul' := fun _ _ ↦ Prod.ext rfl rfl }

/-- Applying a linear map `M : (Fin m → ℝ) × ℝ →L[ℝ] (Fin (m + 1) → ℝ)` to a pair of term maps
produces a term map. -/
private lemma isTermFun_linear_pair {F : Real.FunctionFamily} {k m : ℕ}
    (M : ((Fin m → ℝ) × ℝ) →L[ℝ] (Fin (m + 1) → ℝ))
    {u : (Fin k → ℝ) → (Fin m → ℝ)} {t : (Fin k → ℝ) → ℝ}
    (hu : ∀ j, IsTermFun F (fun x ↦ u x j)) (ht : IsTermFun F t) (ν : Fin (m + 1)) :
    IsTermFun F (fun x ↦ M (u x, t x) ν) := by
  have heq : (fun x ↦ M (u x, t x) ν) = fun x ↦
      (∑ j : Fin m, u x j * M (Pi.single j (1 : ℝ), 0) ν) + t x * M (0, 1) ν := by
    ext x
    have hvec : (u x, t x) =
        (∑ j : Fin m, u x j • (Pi.single j (1 : ℝ), (0 : ℝ))) + t x • ((0 : Fin m → ℝ), 1) := by
      ext i
      · simp only [Prod.fst_add, Prod.fst_sum, Prod.smul_fst, Finset.sum_apply, Pi.add_apply,
          Pi.smul_apply, Pi.zero_apply, smul_eq_mul, mul_zero, add_zero]
        rw [Finset.sum_eq_single i]
        · simp
        · intro j _ hji; simp [Pi.single_eq_of_ne hji.symm]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · simp [Prod.snd_sum]
    conv_lhs => rw [hvec]
    rw [map_add, map_sum, map_smul]
    simp only [map_smul, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [heq]
  exact (IsTermFun.sum Finset.univ _ fun j _ ↦
    (hu j).mul (IsTermFun.const _)).add (ht.mul (IsTermFun.const _))

private abbrev SelectParamIdx (d p q r : ℕ) : Type :=
  Fin d ⊕ (Fin p × Fin d) ⊕ (Fin q × Fin d) ⊕ Fin r

private lemma isSemialgebraic_exists_select_root {d p q r : ℕ} (δ : ℝ)
    (aY bY ℓ₁ : Fin r → ℝ) :
    TauCeti.IsSemialgebraic
      {z : SelectParamIdx d p q r → ℝ |
        ∃ s : ℝ, -δ ≤ s ∧ s ≤ δ ∧
          s ^ d + ∑ α : Fin d, z (Sum.inl α) * s ^ (α : ℕ) = 0 ∧
          (∀ i : Fin p, ∑ α : Fin d, z (Sum.inr (Sum.inl (i, α))) * s ^ (α : ℕ) = 0) ∧
          (∀ j : Fin q,
            0 < ∑ α : Fin d, z (Sum.inr (Sum.inr (Sum.inl (j, α)))) * s ^ (α : ℕ)) ∧
          (∀ ν : Fin r,
            aY ν ≤ z (Sum.inr (Sum.inr (Sum.inr ν))) + s * ℓ₁ ν ∧
            z (Sum.inr (Sum.inr (Sum.inr ν))) + s * ℓ₁ ν ≤ bY ν)} := by
  let σ := SelectParamIdx d p q r
  let X_s : MvPolynomial (Option σ) ℝ := MvPolynomial.X none
  let P_monic : MvPolynomial (Option σ) ℝ :=
    X_s ^ d + ∑ α : Fin d, MvPolynomial.X (some (Sum.inl α)) * X_s ^ (α : ℕ)
  let P_f : Fin p → MvPolynomial (Option σ) ℝ := fun i ↦
    ∑ α : Fin d, MvPolynomial.X (some (Sum.inr (Sum.inl (i, α)))) * X_s ^ (α : ℕ)
  let P_g : Fin q → MvPolynomial (Option σ) ℝ := fun j ↦
    ∑ α : Fin d, MvPolynomial.X (some (Sum.inr (Sum.inr (Sum.inl (j, α))))) * X_s ^ (α : ℕ)
  let P_lin : Fin r → MvPolynomial (Option σ) ℝ := fun ν ↦
    MvPolynomial.X (some (Sum.inr (Sum.inr (Sum.inr ν)))) + X_s * MvPolynomial.C (ℓ₁ ν)
  let S : Set (Option σ → ℝ) :=
    {w | MvPolynomial.eval w (MvPolynomial.C (-δ)) ≤ MvPolynomial.eval w X_s} ∩
    {w | MvPolynomial.eval w X_s ≤ MvPolynomial.eval w (MvPolynomial.C δ)} ∩
    {w | MvPolynomial.eval w P_monic = 0} ∩
    (⋂ i : Fin p, {w | MvPolynomial.eval w (P_f i) = 0}) ∩
    (⋂ j : Fin q, {w | 0 < MvPolynomial.eval w (P_g j)}) ∩
    (⋂ ν : Fin r,
      {w | MvPolynomial.eval w (MvPolynomial.C (aY ν)) ≤ MvPolynomial.eval w (P_lin ν)} ∩
      {w | MvPolynomial.eval w (P_lin ν) ≤ MvPolynomial.eval w (MvPolynomial.C (bY ν))})
  have hS : TauCeti.IsSemialgebraic S := by
    refine (((((TauCeti.isSemialgebraic_eval_le _ _).inter
      (TauCeti.isSemialgebraic_eval_le _ _)).inter
      (TauCeti.isSemialgebraic_eval_eq_zero P_monic)).inter
      (TauCeti.IsSemialgebraic.iInter fun i ↦
        TauCeti.isSemialgebraic_eval_eq_zero (P_f i))).inter
      (TauCeti.IsSemialgebraic.iInter fun j ↦
        TauCeti.isSemialgebraic_eval_pos (P_g j))).inter
      (TauCeti.IsSemialgebraic.iInter fun ν ↦
        (TauCeti.isSemialgebraic_eval_le _ _).inter (TauCeti.isSemialgebraic_eval_le _ _))
  convert hS.image_comp_some using 1
  ext z
  simp only [Set.mem_ofPred_eq, Set.mem_image]
  constructor
  · rintro ⟨s, hs1, hs2, hmon, hf, hg, hbox⟩
    refine ⟨fun o ↦ o.elim s z, ?_, rfl⟩
    simp only [S, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq,
      P_monic, P_f, P_g, P_lin, X_s, map_add, map_sum, map_mul, map_pow,
      MvPolynomial.eval_X, MvPolynomial.eval_C, Option.elim_none, Option.elim_some]
    exact ⟨⟨⟨⟨⟨hs1, hs2⟩, hmon⟩, hf⟩, hg⟩, hbox⟩
  · rintro ⟨w, hw, rfl⟩
    simp only [S, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq,
      P_monic, P_f, P_g, P_lin, X_s, map_add, map_sum, map_mul, map_pow,
      MvPolynomial.eval_X, MvPolynomial.eval_C] at hw
    exact ⟨w none, hw.1.1.1.1.1, hw.1.1.1.1.2, hw.1.1.1.2, hw.1.1.2, hw.1.2, hw.2⟩

/-! ### 2. Analytic Witness Selection Induction Over Compact Boxes -/

/-- Inductive hypothesis for compact-box analytic witness selection in fiber dimension `m`. -/
def SelectHyp (m : ℕ) : Prop :=
  ∀ (k p q : ℕ) (aX bX : Fin k → ℝ) (aY bY : Fin m → ℝ)
    (f : Fin p → (Fin k → ℝ) × (Fin m → ℝ) → ℝ)
    (g : Fin q → (Fin k → ℝ) × (Fin m → ℝ) → ℝ),
    (∀ i, AnalyticOnNhd ℝ (f i) (Real.compactBox aX bX ×ˢ Real.compactBox aY bY)) →
    (∀ j, AnalyticOnNhd ℝ (g j) (Real.compactBox aX bX ×ˢ Real.compactBox aY bY)) →
    ∃ (R : ℕ) (τ : Fin R → (Fin k → ℝ) → (Fin m → ℝ)),
      (∀ r j, IsTermFun Real.anDivRootFamily (fun x ↦ τ r x j)) ∧
      ∀ x ∈ Real.compactBox aX bX,
        (∃ y ∈ Real.compactBox aY bY, (∀ i, f i (x, y) = 0) ∧ (∀ j, 0 < g j (x, y))) →
        ∃ r : Fin R, τ r x ∈ Real.compactBox aY bY ∧
          (∀ i, f i (x, τ r x) = 0) ∧ (∀ j, 0 < g j (x, τ r x))

theorem selectHyp_zero : SelectHyp 0 := by
  intro k p q aX bX aY bY f g _ _
  refine ⟨1, fun _ _ ↦ (0 : Fin 0 → ℝ), fun _ j ↦ Fin.elim0 j, ?_⟩
  rintro x _ ⟨y, hy, hfy, hgy⟩
  have hy0 : y = 0 := Subsingleton.elim y 0
  subst hy0
  exact ⟨0, hy, hfy, hgy⟩

private lemma selectHyp_of_sign_pattern {m k N : ℕ}
    (ih : SelectHyp m)
    {aX bX : Fin k → ℝ} {aW bW : Fin m → ℝ}
    {h : Fin N → (Fin k → ℝ) × (Fin m → ℝ) → ℝ}
    (hh : ∀ ν, AnalyticOnNhd ℝ (h ν) (Real.compactBox aX bX ×ˢ Real.compactBox aW bW))
    (ε : Fin N → SignType) :
    ∃ (R : ℕ) (τ : Fin R → (Fin k → ℝ) → (Fin m → ℝ)),
      (∀ r j, IsTermFun Real.anDivRootFamily (fun x ↦ τ r x j)) ∧
      ∀ x ∈ Real.compactBox aX bX,
        (∃ u ∈ Real.compactBox aW bW, ∀ ν : Fin N, SignType.sign (h ν (x, u)) = ε ν) →
        ∃ r : Fin R, τ r x ∈ Real.compactBox aW bW ∧
          ∀ ν : Fin N, SignType.sign (h ν (x, τ r x)) = ε ν := by
  let S0 : Finset (Fin N) := Finset.univ.filter fun ν ↦ ε ν = 0
  let Sp : Finset (Fin N) := Finset.univ.filter fun ν ↦ ε ν ≠ 0
  let e0 : Fin S0.card ≃ {ν // ν ∈ S0} := S0.equivFin.symm
  let ep : Fin Sp.card ≃ {ν // ν ∈ Sp} := Sp.equivFin.symm
  let f : Fin S0.card → (Fin k → ℝ) × (Fin m → ℝ) → ℝ := fun i p ↦ h (e0 i).val p
  let g : Fin Sp.card → (Fin k → ℝ) × (Fin m → ℝ) → ℝ := fun j p ↦
    if ε (ep j).val = 1 then h (ep j).val p else -h (ep j).val p
  have hf : ∀ i, AnalyticOnNhd ℝ (f i) (Real.compactBox aX bX ×ˢ Real.compactBox aW bW) :=
    fun i ↦ hh (e0 i).val
  have hg : ∀ j, AnalyticOnNhd ℝ (g j) (Real.compactBox aX bX ×ˢ Real.compactBox aW bW) := by
    intro j
    by_cases h1 : ε (ep j).val = 1
    · simpa [g, h1] using hh (ep j).val
    · convert (hh (ep j).val).neg using 1
      ext p; simp [g, h1]
  obtain ⟨R, τ, hτ_term, hτ_sel⟩ := ih k S0.card Sp.card aX bX aW bW f g hf hg
  refine ⟨R, τ, hτ_term, fun x hx ⟨u, hu, hsign⟩ ↦ ?_⟩
  have hfg : (∀ i, f i (x, u) = 0) ∧ (∀ j, 0 < g j (x, u)) := by
    refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
    · have h0 : ε (e0 i).val = 0 := (Finset.mem_filter.mp (e0 i).property).2
      exact sign_eq_zero_iff.mp ((hsign (e0 i).val).trans h0)
    · have hne0 : ε (ep j).val ≠ 0 := (Finset.mem_filter.mp (ep j).property).2
      dsimp only [g]
      cases hε : ε (ep j).val with
      | zero => exact (hne0 hε).elim
      | pos =>
        simp only [SignType.pos_eq_one, ↓reduceIte]
        exact sign_eq_one_iff.mp ((hsign (ep j).val).trans hε)
      | neg =>
        have hne1 : (SignType.neg : SignType) ≠ 1 := by decide
        simp only [hne1, ↓reduceIte, neg_pos]
        exact sign_eq_neg_one_iff.mp ((hsign (ep j).val).trans hε)
  obtain ⟨r, hrW, hrf, hrg⟩ := hτ_sel x hx ⟨u, hu, hfg.1, hfg.2⟩
  refine ⟨r, hrW, fun ν ↦ ?_⟩
  cases hε : ε ν with
  | zero =>
    have hmem : ν ∈ S0 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hε⟩
    have hv := hrf (e0.symm ⟨ν, hmem⟩)
    have hev : (e0 (e0.symm ⟨ν, hmem⟩)).val = ν := by simp
    simp only [f, hev] at hv
    exact sign_eq_zero_iff.mpr hv
  | pos =>
    have hmem : ν ∈ Sp := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hε]⟩
    have hv := hrg (ep.symm ⟨ν, hmem⟩)
    have hev : (ep (ep.symm ⟨ν, hmem⟩)).val = ν := by simp
    simp only [g, hev, hε, SignType.pos_eq_one, ↓reduceIte] at hv
    exact sign_eq_one_iff.mpr hv
  | neg =>
    have hmem : ν ∈ Sp := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hε]⟩
    have hv := hrg (ep.symm ⟨ν, hmem⟩)
    have hev : (ep (ep.symm ⟨ν, hmem⟩)).val = ν := by simp
    have hne1 : (SignType.neg : SignType) ≠ 1 := by decide
    simp only [g, hev, hε, hne1, ↓reduceIte, neg_pos] at hv
    exact sign_eq_neg_one_iff.mpr hv

/-- **Helper A (Weierstrass Selection Step)**: assuming `SelectHyp m`, if `F(x, ·)` is nowhere
eventually zero on `X ×ˢ Y` (`dim Y = m + 1`), then there is a finite family of `L^*`-term maps
selecting a witness `y ∈ Y` solving `F = 0 ∧ f = 0 ∧ g > 0`. -/
private lemma selectHyp_of_fiber_not_eventuallyEq_zero {m k p q : ℕ}
    (ih : SelectHyp m)
    {aX bX : Fin k → ℝ} {aY bY : Fin (m + 1) → ℝ}
    {F : (Fin k → ℝ) × (Fin (m + 1) → ℝ) → ℝ}
    {f : Fin p → (Fin k → ℝ) × (Fin (m + 1) → ℝ) → ℝ}
    {g : Fin q → (Fin k → ℝ) × (Fin (m + 1) → ℝ) → ℝ}
    (hF : AnalyticOnNhd ℝ F (Real.compactBox aX bX ×ˢ Real.compactBox aY bY))
    (hf : ∀ i, AnalyticOnNhd ℝ (f i) (Real.compactBox aX bX ×ˢ Real.compactBox aY bY))
    (hg : ∀ j, AnalyticOnNhd ℝ (g j) (Real.compactBox aX bX ×ˢ Real.compactBox aY bY))
    (hF_nz : ∀ x ∈ Real.compactBox aX bX, ∀ y ∈ Real.compactBox aY bY,
      ¬ (fun y' ↦ F (x, y')) =ᶠ[𝓝 y] 0) :
    ∃ (R : ℕ) (τ : Fin R → (Fin k → ℝ) → (Fin (m + 1) → ℝ)),
      (∀ r j, IsTermFun Real.anDivRootFamily (fun x ↦ τ r x j)) ∧
      ∀ x ∈ Real.compactBox aX bX,
        (∃ y ∈ Real.compactBox aY bY,
          F (x, y) = 0 ∧ (∀ i, f i (x, y) = 0) ∧ (∀ j, 0 < g j (x, y))) →
        ∃ r : Fin R, τ r x ∈ Real.compactBox aY bY ∧
          F (x, τ r x) = 0 ∧ (∀ i, f i (x, τ r x) = 0) ∧ (∀ j, 0 < g j (x, τ r x)) := by
  classical
  let X := Real.compactBox aX bX
  let Y := Real.compactBox aY bY
  have hlocal : ∀ pt : (Fin k → ℝ) × (Fin (m + 1) → ℝ), pt ∈ X ×ˢ Y →
      ∃ (U : Set ((Fin k → ℝ) × (Fin (m + 1) → ℝ)))
        (B : Set ((Fin k → ℝ) × (Fin (m + 1) → ℝ)))
        (Rloc : ℕ) (τloc : Fin Rloc → (Fin k → ℝ) → (Fin (m + 1) → ℝ)),
        IsOpen U ∧ pt ∈ U ∧ U ⊆ B ∧
        (∀ r j, IsTermFun Real.anDivRootFamily (fun x ↦ τloc r x j)) ∧
        ∀ x ∈ X, (∃ y ∈ Y, (x, y) ∈ B ∧
            F (x, y) = 0 ∧ (∀ i, f i (x, y) = 0) ∧ (∀ j, 0 < g j (x, y))) →
          ∃ r : Fin Rloc, τloc r x ∈ Y ∧
            F (x, τloc r x) = 0 ∧ (∀ i, f i (x, τloc r x) = 0) ∧ (∀ j, 0 < g j (x, τloc r x)) := by
    rintro ⟨x₀, y₀⟩ ⟨hx₀, hy₀⟩
    let eY := splitLastCLE m
    let eXU := splitAppendCLE k m
    have hFslice_an :
        AnalyticAt ℝ (fun w : (Fin m → ℝ) × ℝ ↦ F (x₀, eY.symm w)) (eY y₀) :=
      (hF (x₀, y₀) ⟨hx₀, hy₀⟩).comp_of_eq
        (analyticAt_const.prod (eY.symm.analyticAt (eY y₀))) (by simp)
    have hFslice_nz :
        ¬ (fun w : (Fin m → ℝ) × ℝ ↦ F (x₀, eY.symm w)) =ᶠ[𝓝 (eY y₀)] 0 := by
      intro hev
      refine hF_nz x₀ hx₀ y₀ hy₀ ?_
      have htend : Tendsto eY (𝓝 y₀) (𝓝 (eY y₀)) := eY.continuous.continuousAt
      filter_upwards [htend.eventually hev] with y hy
      simpa using hy
    obtain ⟨L, ⟨u₀, t₀⟩, hLu₀, hord⟩ :=
      hFslice_an.exists_continuousLinearEquiv_analyticOrderAt_ne_top hFslice_nz
    let M : ((Fin m → ℝ) × ℝ) ≃L[ℝ] (Fin (m + 1) → ℝ) := L.trans eY.symm
    have hMu₀ : M (u₀, t₀) = y₀ := by
      change eY.symm (L (u₀, t₀)) = y₀
      rw [hLu₀]; exact eY.symm_apply_apply y₀
    let d : ℕ := WithTop.untop (analyticOrderAt (fun t ↦ F (x₀, M (u₀, t))) t₀) hord
    have hd : analyticOrderAt (fun t ↦ F (x₀, M (u₀, t))) t₀ = d :=
      (WithTop.coe_untop _ hord).symm
    let z₀ : Fin (k + m) → ℝ := Fin.append x₀ u₀
    have heXU_z₀ : eXU z₀ = (x₀, u₀) := eXU.apply_symm_apply (x₀, u₀)
    let F' : (Fin (k + m) → ℝ) × ℝ → ℝ := fun q ↦ F ((eXU q.1).1, M ((eXU q.1).2, q.2))
    have harg1 : AnalyticAt ℝ
        (fun q : (Fin (k + m) → ℝ) × ℝ ↦ (eXU q.1).1) (z₀, t₀) :=
      ((ContinuousLinearMap.fst ℝ _ _).comp
        (eXU.toContinuousLinearMap.comp (ContinuousLinearMap.fst ℝ _ _))).analyticAt (z₀, t₀)
    have harg2 : AnalyticAt ℝ
        (fun q : (Fin (k + m) → ℝ) × ℝ ↦ ((eXU q.1).2, q.2)) (z₀, t₀) :=
      (((ContinuousLinearMap.snd ℝ _ _).comp
        (eXU.toContinuousLinearMap.comp (ContinuousLinearMap.fst ℝ _ _))).analyticAt
        (z₀, t₀)).prod analyticAt_snd
    have harg_an : AnalyticAt ℝ
        (fun q : (Fin (k + m) → ℝ) × ℝ ↦ ((eXU q.1).1, M ((eXU q.1).2, q.2)))
        (z₀, t₀) :=
      harg1.prod ((M.analyticAt (u₀, t₀)).comp_of_eq harg2 (by dsimp; rw [heXU_z₀]))
    have hF'_an : AnalyticAt ℝ F' (z₀, t₀) :=
      (hF (x₀, y₀) ⟨hx₀, hy₀⟩).comp_of_eq harg_an (by simp [heXU_z₀, hMu₀])
    have hd' : analyticOrderAt (fun t ↦ F' (z₀, t)) t₀ = d := by
      simpa [F', heXU_z₀] using hd
    obtain ⟨c, Ufun, hc_an, hc0, hU_an, hU0, hFfac⟩ :=
      hF'_an.exists_weierstrassPreparation_real hd'
    let f' : Fin p → (Fin (k + m) → ℝ) × ℝ → ℝ :=
      fun i q ↦ f i ((eXU q.1).1, M ((eXU q.1).2, q.2))
    let g' : Fin q → (Fin (k + m) → ℝ) × ℝ → ℝ :=
      fun j q ↦ g j ((eXU q.1).1, M ((eXU q.1).2, q.2))
    have hf'_an : ∀ i, AnalyticAt ℝ (f' i) (z₀, t₀) := fun i ↦
      (hf i (x₀, y₀) ⟨hx₀, hy₀⟩).comp_of_eq harg_an (by simp [heXU_z₀, hMu₀])
    have hg'_an : ∀ j, AnalyticAt ℝ (g' j) (z₀, t₀) := fun j ↦
      (hg j (x₀, y₀) ⟨hx₀, hy₀⟩).comp_of_eq harg_an (by simp [heXU_z₀, hMu₀])
    choose qf rf _ hrf_an hf_div using fun i ↦
      (hf'_an i).exists_weierstrassDivision_monicOfCoeff_real hc_an hc0
    choose qg rg _ hrg_an hg_div using fun j ↦
      (hg'_an j).exists_weierstrassDivision_monicOfCoeff_real hc_an hc0
    have hnhds_z : ∀ᶠ z in 𝓝 z₀,
        (∀ α : Fin d, AnalyticAt ℝ (c α) z) ∧
        (∀ i : Fin p, ∀ α : Fin d, AnalyticAt ℝ (rf i α) z) ∧
        (∀ j : Fin q, ∀ α : Fin d, AnalyticAt ℝ (rg j α) z) := by
      refine (eventually_all.mpr fun α ↦ (hc_an α).eventually_analyticAt).and
        ((eventually_all.mpr fun i ↦ eventually_all.mpr fun α ↦
            (hrf_an i α).eventually_analyticAt).and
          (eventually_all.mpr fun j ↦ eventually_all.mpr fun α ↦
            (hrg_an j α).eventually_analyticAt))
    have hnhds_zt : ∀ᶠ zt in 𝓝 (z₀, t₀),
        Ufun zt ≠ 0 ∧
        F' zt =
          (TauCeti.Polynomial.monicOfCoeff fun α ↦ c α zt.1).eval (zt.2 - t₀) * Ufun zt ∧
        (∀ i : Fin p, f' i zt =
          (TauCeti.Polynomial.monicOfCoeff fun α ↦ c α zt.1).eval (zt.2 - t₀) * qf i zt +
            ∑ α : Fin d, rf i α zt.1 * (zt.2 - t₀) ^ (α : ℕ)) ∧
        (∀ j : Fin q, g' j zt =
          (TauCeti.Polynomial.monicOfCoeff fun α ↦ c α zt.1).eval (zt.2 - t₀) * qg j zt +
            ∑ α : Fin d, rg j α zt.1 * (zt.2 - t₀) ^ (α : ℕ)) :=
      (hU_an.continuousAt.eventually_ne hU0).and (hFfac.and
        ((eventually_all.mpr hf_div).and (eventually_all.mpr hg_div)))
    have hnhds_prod :
        Tendsto (fun w : ((Fin k → ℝ) × (Fin m → ℝ)) × ℝ ↦
            (Fin.append w.1.1 w.1.2, w.2))
          (𝓝 ((x₀, u₀), t₀)) (𝓝 (z₀, t₀)) := by
      change Tendsto (Prod.map eXU.symm id)
        (𝓝 ((x₀, u₀), t₀)) (𝓝 (eXU.symm (x₀, u₀), t₀))
      exact (eXU.symm.continuous.prodMap continuous_id).continuousAt
    have hnhds_xut :
        ∀ᶠ w : ((Fin k → ℝ) × (Fin m → ℝ)) × ℝ in 𝓝 ((x₀, u₀), t₀),
        ((∀ α : Fin d, AnalyticAt ℝ (c α) (Fin.append w.1.1 w.1.2)) ∧
          (∀ i : Fin p, ∀ α : Fin d, AnalyticAt ℝ (rf i α) (Fin.append w.1.1 w.1.2)) ∧
          (∀ j : Fin q, ∀ α : Fin d, AnalyticAt ℝ (rg j α) (Fin.append w.1.1 w.1.2))) ∧
        (Ufun (Fin.append w.1.1 w.1.2, w.2) ≠ 0 ∧
          F' (Fin.append w.1.1 w.1.2, w.2) =
            (TauCeti.Polynomial.monicOfCoeff fun α ↦ c α (Fin.append w.1.1 w.1.2)).eval
              (w.2 - t₀) * Ufun (Fin.append w.1.1 w.1.2, w.2) ∧
          (∀ i : Fin p, f' i (Fin.append w.1.1 w.1.2, w.2) =
            (TauCeti.Polynomial.monicOfCoeff fun α ↦ c α (Fin.append w.1.1 w.1.2)).eval
              (w.2 - t₀) * qf i (Fin.append w.1.1 w.1.2, w.2) +
              ∑ α : Fin d, rf i α (Fin.append w.1.1 w.1.2) * (w.2 - t₀) ^ (α : ℕ)) ∧
          (∀ j : Fin q, g' j (Fin.append w.1.1 w.1.2, w.2) =
            (TauCeti.Polynomial.monicOfCoeff fun α ↦ c α (Fin.append w.1.1 w.1.2)).eval
              (w.2 - t₀) * qg j (Fin.append w.1.1 w.1.2, w.2) +
              ∑ α : Fin d, rg j α (Fin.append w.1.1 w.1.2) * (w.2 - t₀) ^ (α : ℕ))) := by
      have h1 : ∀ᶠ w : ((Fin k → ℝ) × (Fin m → ℝ)) × ℝ in 𝓝 ((x₀, u₀), t₀),
          (∀ α : Fin d, AnalyticAt ℝ (c α) (Fin.append w.1.1 w.1.2)) ∧
          (∀ i : Fin p, ∀ α : Fin d, AnalyticAt ℝ (rf i α) (Fin.append w.1.1 w.1.2)) ∧
          (∀ j : Fin q, ∀ α : Fin d, AnalyticAt ℝ (rg j α) (Fin.append w.1.1 w.1.2)) := by
        have ht :
            Tendsto (fun w : ((Fin k → ℝ) × (Fin m → ℝ)) × ℝ ↦ Fin.append w.1.1 w.1.2)
              (𝓝 ((x₀, u₀), t₀)) (𝓝 z₀) := by
          change Tendsto (eXU.symm ∘ Prod.fst)
            (𝓝 ((x₀, u₀), t₀)) (𝓝 (eXU.symm (x₀, u₀)))
          exact (eXU.symm.continuous.comp continuous_fst).continuousAt
        exact ht.eventually hnhds_z
      exact h1.and (hnhds_prod.eventually hnhds_zt)
    rw [nhds_prod_eq, nhds_prod_eq, Filter.eventually_prod_iff] at hnhds_xut
    rcases hnhds_xut with ⟨P1, hP1, P2, hP2, hP12⟩
    rw [Filter.eventually_prod_iff] at hP1
    rcases hP1 with ⟨Px, hPx, Pu, hPu, hPxu⟩
    obtain ⟨rX, hrX, hWx_sub⟩ := exists_pos_compactBox_subset_nhds hPx
    obtain ⟨rU, hrU, hWu_sub⟩ := exists_pos_compactBox_subset_nhds hPu
    obtain ⟨δ, hδ, hI_sub⟩ := Metric.mem_nhds_iff.mp hP2
    let δ' : ℝ := δ / 2
    have hδ' : 0 < δ' := half_pos hδ
    have hIcc_sub : Set.Icc (t₀ - δ') (t₀ + δ') ⊆ {t | P2 t} := fun t ht ↦ by
      refine hI_sub ?_
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      dsimp only [δ'] at ht
      constructor <;> linarith [ht.1, ht.2]
    let aWx : Fin k → ℝ := fun i ↦ x₀ i - rX
    let bWx : Fin k → ℝ := fun i ↦ x₀ i + rX
    let aWu : Fin m → ℝ := fun i ↦ u₀ i - rU
    let bWu : Fin m → ℝ := fun i ↦ u₀ i + rU
    let Wx := Real.compactBox aWx bWx
    let Wu := Real.compactBox aWu bWu
    let Uopen_x := Set.pi Set.univ fun i : Fin k ↦ Set.Ioo (aWx i) (bWx i)
    let Uopen_u := Set.pi Set.univ fun i : Fin m ↦ Set.Ioo (aWu i) (bWu i)
    let Uopen_y := M '' (Uopen_u ×ˢ Set.Ioo (t₀ - δ') (t₀ + δ'))
    let Bset : Set ((Fin k → ℝ) × (Fin (m + 1) → ℝ)) :=
      Wx ×ˢ (M '' (Wu ×ˢ Set.Icc (t₀ - δ') (t₀ + δ')))
    let aX' : Fin k → ℝ := fun i ↦ max (aX i) (aWx i)
    let bX' : Fin k → ℝ := fun i ↦ min (bX i) (bWx i)
    have hX'_eq : X ∩ Wx = Real.compactBox aX' bX' := compactBox_inter aX bX aWx bWx
    let ℓ₁ : Fin (m + 1) → ℝ := fun ν ↦ M (0, 1) ν
    let S_alg :=
      {z : SelectParamIdx d p q (m + 1) → ℝ |
        ∃ s : ℝ, -δ' ≤ s ∧ s ≤ δ' ∧
          s ^ d + ∑ α : Fin d, z (Sum.inl α) * s ^ (α : ℕ) = 0 ∧
          (∀ i : Fin p, ∑ α : Fin d, z (Sum.inr (Sum.inl (i, α))) * s ^ (α : ℕ) = 0) ∧
          (∀ j : Fin q, 0 < ∑ α : Fin d,
            z (Sum.inr (Sum.inr (Sum.inl (j, α)))) * s ^ (α : ℕ)) ∧
          (∀ ν : Fin (m + 1),
            aY ν ≤ z (Sum.inr (Sum.inr (Sum.inr ν))) + s * ℓ₁ ν ∧
            z (Sum.inr (Sum.inr (Sum.inr ν))) + s * ℓ₁ ν ≤ bY ν)}
    have hSalg : TauCeti.IsSemialgebraic S_alg :=
      isSemialgebraic_exists_select_root δ' aY bY ℓ₁
    obtain ⟨N, Q, Φ, hSalg_eq⟩ := hSalg.exists_eq_setOf_sign_eval
    let φ : SelectParamIdx d p q (m + 1) → (Fin k → ℝ) × (Fin m → ℝ) → ℝ
      | Sum.inl α, xu => c α (Fin.append xu.1 xu.2)
      | Sum.inr (Sum.inl (i, α)), xu => rf i α (Fin.append xu.1 xu.2)
      | Sum.inr (Sum.inr (Sum.inl (j, α))), xu => rg j α (Fin.append xu.1 xu.2)
      | Sum.inr (Sum.inr (Sum.inr ν)), xu => M (xu.2, t₀) ν
    have hφ_an : ∀ idx, AnalyticOnNhd ℝ (φ idx) (Real.compactBox aX' bX' ×ˢ Wu) := by
      intro idx ⟨x, u⟩ ⟨hx', hu⟩
      have hxWx : x ∈ Wx := (hX'_eq.symm.subset hx').2
      have hprop := (hP12 (hPxu (hWx_sub hxWx) (hWu_sub hu))
        (hIcc_sub (show t₀ ∈ Set.Icc (t₀ - δ') (t₀ + δ') from
          ⟨by linarith [hδ'], by linarith [hδ']⟩))).1
      have happ_an : AnalyticAt ℝ
          (fun w : (Fin k → ℝ) × (Fin m → ℝ) ↦ Fin.append w.1 w.2) (x, u) :=
        eXU.symm.analyticAt (x, u)
      rcases idx with α | (⟨i, α⟩ | (⟨j, α⟩ | ν))
      · exact (hprop.1 α).comp
          (f := fun w : (Fin k → ℝ) × (Fin m → ℝ) ↦ Fin.append w.1 w.2) happ_an
      · exact (hprop.2.1 i α).comp
          (f := fun w : (Fin k → ℝ) × (Fin m → ℝ) ↦ Fin.append w.1 w.2) happ_an
      · exact (hprop.2.2 j α).comp
          (f := fun w : (Fin k → ℝ) × (Fin m → ℝ) ↦ Fin.append w.1 w.2) happ_an
      · let Lν : ((Fin k → ℝ) × (Fin m → ℝ)) →L[ℝ] ℝ :=
          ((ContinuousLinearMap.proj (R := ℝ) ν).comp M.toContinuousLinearMap).comp
            ((ContinuousLinearMap.inl ℝ (Fin m → ℝ) ℝ).comp
              (ContinuousLinearMap.snd ℝ (Fin k → ℝ) (Fin m → ℝ)))
        convert (Lν.analyticAt (x, u)).add (analyticAt_const (v := M (0, t₀) ν)) using 1
        ext xu
        have hsum : (xu.2, t₀) = (xu.2, 0) + (0, t₀) := by ext <;> simp
        change M (xu.2, t₀) ν = M (xu.2, 0) ν + M (0, t₀) ν
        rw [hsum, map_add]; rfl
    let hpoly : Fin N → (Fin k → ℝ) × (Fin m → ℝ) → ℝ :=
      fun ν xu ↦ MvPolynomial.eval (fun idx ↦ φ idx xu) (Q ν)
    have hhpoly_an : ∀ ν, AnalyticOnNhd ℝ (hpoly ν) (Real.compactBox aX' bX' ×ˢ Wu) :=
      fun ν xu hxu ↦ analyticAt_eval_mvPolynomial (fun idx ↦ hφ_an idx xu hxu) (Q ν)
    -- Term functions agreeing with the Weierstrass coefficients `c α` on `X' × Wu`.
    let aXU : Fin (k + m) → ℝ := Fin.append aX' aWu
    let bXU : Fin (k + m) → ℝ := Fin.append bX' bWu
    have hc_box : ∀ α : Fin d, AnalyticOnNhd ℝ (c α) (Real.compactBox aXU bXU) := by
      intro α z hz
      have hzx : z ∘ Fin.castAdd m ∈ Real.compactBox aX' bX' :=
        Real.mem_compactBox_iff.mpr fun i ↦ by
          simpa [aXU, bXU] using (Real.mem_compactBox_iff.mp hz) (Fin.castAdd m i)
      have hzu : z ∘ Fin.natAdd k ∈ Wu :=
        Real.mem_compactBox_iff.mpr fun j ↦ by
          simpa [aXU, bXU] using (Real.mem_compactBox_iff.mp hz) (Fin.natAdd k j)
      have hz_eq : Fin.append (z ∘ Fin.castAdd m) (z ∘ Fin.natAdd k) = z := by
        ext idx; refine Fin.addCases (fun _ ↦ ?_) (fun _ ↦ ?_) idx <;> simp
      have hprop := (hP12 (hPxu (hWx_sub (hX'_eq.symm.subset hzx).2) (hWu_sub hzu))
        (hIcc_sub (show t₀ ∈ Set.Icc (t₀ - δ') (t₀ + δ') from
          ⟨by linarith [hδ'], by linarith [hδ']⟩))).1
      simpa [hz_eq] using hprop.1 α
    choose Tc hTc_term hTc_eq using fun α ↦
      IsTermFun.exists_eqOn_compactBox_of_analyticOnNhd (hc_box α)
    obtain ⟨Rs, ρs, hρs_term, hρs_cov⟩ := exists_fin_termFun_monic_roots d
    have hM_shift : ∀ (u : Fin m → ℝ) (s : ℝ) (ν : Fin (m + 1)),
        M (u, t₀ + s) ν = M (u, t₀) ν + s * ℓ₁ ν := by
      intro u s ν
      have h1 : (u, t₀ + s) = (u, t₀) + s • ((0 : Fin m → ℝ), (1 : ℝ)) := by
        ext <;> simp
      rw [h1, map_add, map_smul]; simp [ℓ₁]
    let validEps : Finset (Fin N → SignType) := Finset.filter Φ Finset.univ
    -- For each valid sign pattern `ε`, select `u` via `ih`, then lift roots `s` via `ρs`.
    have hEpsSel : ∀ ε ∈ validEps,
        ∃ (Re : ℕ) (τe : Fin Re → (Fin k → ℝ) → (Fin (m + 1) → ℝ)),
          (∀ r j, IsTermFun Real.anDivRootFamily (fun x ↦ τe r x j)) ∧
          ∀ x, (x ∈ Real.compactBox aX' bX' ∧
              ∃ u ∈ Wu, ∀ ν : Fin N, SignType.sign (hpoly ν (x, u)) = ε ν) →
            ∃ r : Fin Re, τe r x ∈ Y ∧
              F (x, τe r x) = 0 ∧ (∀ i, f i (x, τe r x) = 0) ∧ (∀ j, 0 < g j (x, τe r x)) := by
      intro ε hε_mem
      have hΦε : Φ ε := (Finset.mem_filter.mp hε_mem).2
      obtain ⟨Ru, uSel, huSel_term, huSel_cov⟩ := selectHyp_of_sign_pattern ih hhpoly_an ε
      let ePair : Fin (Ru * Rs) ≃ Fin Ru × Fin Rs := finProdFinEquiv.symm
      let sCand : Fin Ru → Fin Rs → (Fin k → ℝ) → ℝ := fun a b x ↦
        ρs b (fun α ↦ Tc α (Fin.append x (uSel a x)))
      have hsCand_term : ∀ a b, IsTermFun Real.anDivRootFamily (sCand a b) := fun a b ↦ by
        refine (hρs_term b).comp (fun α x ↦ Tc α (Fin.append x (uSel a x))) fun α ↦ ?_
        refine ((hTc_term α).mono Real.restrictedAnalyticFamily_subset_anDivRootFamily).comp
          (fun idx x ↦ Fin.append x (uSel a x) idx) fun idx ↦ ?_
        refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) idx
        · simpa using IsTermFun.proj i
        · simpa using huSel_term a j
      let τe : Fin (Ru * Rs) → (Fin k → ℝ) → (Fin (m + 1) → ℝ) := fun idx x ↦
        M (uSel (ePair idx).1 x, t₀ + sCand (ePair idx).1 (ePair idx).2 x)
      refine ⟨Ru * Rs, τe, fun idx ν ↦
          isTermFun_linear_pair M.toContinuousLinearMap (huSel_term (ePair idx).1)
            ((IsTermFun.const t₀).add (hsCand_term (ePair idx).1 (ePair idx).2)) ν, ?_⟩
      rintro x ⟨hx', hu_ex⟩
      obtain ⟨a, huaWu, hsign⟩ := huSel_cov x hx' hu_ex
      set u := uSel a x
      have hxXW : x ∈ X ∧ x ∈ Wx := hX'_eq.symm.subset hx'
      have hmem_alg : (fun idx ↦ φ idx (x, u)) ∈ S_alg := by
        rw [hSalg_eq]
        change Φ fun ν ↦ SignType.sign (hpoly ν (x, u))
        simpa [funext hsign] using hΦε
      rcases hmem_alg with ⟨s, hs1, hs2, hmon, hfrem, hgrem, hbox⟩
      have hxu_box : Fin.append x u ∈ Real.compactBox aXU bXU := by
        rw [Real.mem_compactBox_iff]
        intro idx
        refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) idx
        · simpa [aXU, bXU] using (Real.mem_compactBox_iff.mp hx') i
        · simpa [aXU, bXU] using (Real.mem_compactBox_iff.mp huaWu) j
      have hmon_Tc : s ^ d + ∑ α : Fin d, Tc α (Fin.append x u) * s ^ (α : ℕ) = 0 := by
        simpa only [fun α ↦ hTc_eq α hxu_box, φ] using hmon
      obtain ⟨b, hb⟩ := hρs_cov (fun α ↦ Tc α (Fin.append x u)) s hmon_Tc
      let t := t₀ + s
      have htIcc : t ∈ Set.Icc (t₀ - δ') (t₀ + δ') := ⟨by linarith, by linarith⟩
      have hprop := (hP12 (hPxu (hWx_sub hxXW.2) (hWu_sub huaWu)) (hIcc_sub htIcc)).2
      have heXU : eXU (Fin.append x u) = (x, u) := eXU.apply_symm_apply (x, u)
      have hF'_eq : F' (Fin.append x u, t) = F (x, M (u, t)) := by
        dsimp only [F']; rw [heXU]
      have hf'_eq : ∀ i, f' i (Fin.append x u, t) = f i (x, M (u, t)) := fun i ↦ by
        dsimp only [f']; rw [heXU]
      have hg'_eq : ∀ j, g' j (Fin.append x u, t) = g j (x, M (u, t)) := fun j ↦ by
        dsimp only [g']; rw [heXU]
      have hts : t - t₀ = s := by dsimp only [t]; ring
      have hPval :
          (TauCeti.Polynomial.monicOfCoeff
            fun α ↦ c α (Fin.append x u)).eval (t - t₀) = 0 := by
        rw [hts, TauCeti.Polynomial.eval_monicOfCoeff]
        simpa [φ] using hmon
      refine ⟨ePair.symm (a, b), ?_⟩
      have hτ_eq : τe (ePair.symm (a, b)) x = M (u, t) := by
        dsimp only [τe, sCand, t]
        rw [ePair.apply_symm_apply]
        exact congrArg (fun r ↦ M (u, t₀ + r)) hb
      rw [hτ_eq]
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [Real.mem_compactBox_iff]
        intro ν
        rw [show t = t₀ + s from rfl, hM_shift u s ν]
        exact hbox ν
      · rw [← hF'_eq, hprop.2.1, hPval, zero_mul]
      · intro i
        rw [← hf'_eq i, hprop.2.2.1 i, hPval, zero_mul, zero_add, hts]
        simpa [φ] using hfrem i
      · intro j
        rw [← hg'_eq j, hprop.2.2.2 j, hPval, zero_mul, zero_add, hts]
        simpa [φ] using hgrem j
    obtain ⟨Rloc, τloc, hτloc_term, hτloc_cov⟩ :=
      exists_fin_termMap_biUnion validEps
        (Q := fun x y ↦ y ∈ Y ∧ F (x, y) = 0 ∧ (∀ i, f i (x, y) = 0) ∧ (∀ j, 0 < g j (x, y)))
        hEpsSel
    refine ⟨Uopen_x ×ˢ Uopen_y, Bset, Rloc, τloc, ?_, ?_, ?_, hτloc_term, ?_⟩
    · exact (isOpen_wOpenBox aWx bWx).prod
        (M.toHomeomorph.isOpenMap _ ((isOpen_wOpenBox aWu bWu).prod isOpen_Ioo))
    · refine ⟨mem_openBox_radius x₀ hrX, ⟨(u₀, t₀), ⟨mem_openBox_radius u₀ hrU,
        by constructor <;> linarith⟩, hMu₀⟩⟩
    · rintro ⟨x, y⟩ ⟨hxU, ⟨⟨u, t⟩, ⟨huU, htU⟩, rfl⟩⟩
      exact ⟨openBox_subset_compactBox aWx bWx hxU,
        ⟨(u, t), ⟨openBox_subset_compactBox aWu bWu huU, ⟨htU.1.le, htU.2.le⟩⟩, rfl⟩⟩
    · rintro x hxX ⟨y, hyY, ⟨hxWx, ⟨⟨u, t⟩, ⟨huWu, htIcc⟩, rfl⟩⟩, hF0, hf0, hg0⟩
      have hx' : x ∈ Real.compactBox aX' bX' := hX'_eq.subset ⟨hxX, hxWx⟩
      have hprop := (hP12 (hPxu (hWx_sub hxWx) (hWu_sub huWu)) (hIcc_sub htIcc)).2
      have heXU : eXU (Fin.append x u) = (x, u) := eXU.apply_symm_apply (x, u)
      have hF'_eq : F' (Fin.append x u, t) = F (x, M (u, t)) := by
        dsimp only [F']; rw [heXU]
      have hf'_eq : ∀ i, f' i (Fin.append x u, t) = f i (x, M (u, t)) := fun i ↦ by
        dsimp only [f']; rw [heXU]
      have hg'_eq : ∀ j, g' j (Fin.append x u, t) = g j (x, M (u, t)) := fun j ↦ by
        dsimp only [g']; rw [heXU]
      have hPval :
          (TauCeti.Polynomial.monicOfCoeff
            fun α ↦ c α (Fin.append x u)).eval (t - t₀) = 0 := by
        have hmul :
            (TauCeti.Polynomial.monicOfCoeff fun α ↦ c α (Fin.append x u)).eval (t - t₀) *
              Ufun (Fin.append x u, t) = 0 := by
          rw [← hprop.2.1, hF'_eq, hF0]
        exact (mul_eq_zero.mp hmul).resolve_right hprop.1
      have hmem_alg : (fun idx ↦ φ idx (x, u)) ∈ S_alg := by
        refine ⟨t - t₀, by linarith [htIcc.1], by linarith [htIcc.2], ?_, ?_, ?_, ?_⟩
        · simpa [TauCeti.Polynomial.eval_monicOfCoeff, φ] using hPval
        · intro i
          have hi := hprop.2.2.1 i
          rw [hf'_eq i, hf0 i, hPval, zero_mul, zero_add] at hi
          simpa [φ] using hi.symm
        · intro j
          have hj := hprop.2.2.2 j
          rw [hg'_eq j, hPval, zero_mul, zero_add] at hj
          rw [← hj]; exact hg0 j
        · intro ν
          have hν := (Real.mem_compactBox_iff.mp hyY) ν
          have ht' : t₀ + (t - t₀) = t := by ring
          have hshift := hM_shift u (t - t₀) ν
          rw [ht'] at hshift
          simpa [φ, ← hshift] using hν
      rw [hSalg_eq] at hmem_alg
      exact hτloc_cov x ⟨fun ν ↦ SignType.sign (hpoly ν (x, u)),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem_alg⟩, hx', u, huWu, fun _ ↦ rfl⟩
  -- Finite subcover of compact `X ×ˢ Y`.
  have hcomp : IsCompact (X ×ˢ Y) :=
    (isCompact_compactBox aX bX).prod (isCompact_compactBox aY bY)
  choose U B Rloc τloc hUopen hptU hUB hτterm hτcov using fun pt : X ×ˢ Y ↦ hlocal pt.val
      pt.property
  obtain ⟨Sfin, hSfin⟩ := hcomp.elim_finite_subcover U hUopen
    (fun p hp ↦ Set.mem_iUnion.mpr ⟨⟨p, hp⟩, hptU ⟨p, hp⟩⟩)
  obtain ⟨R, τ, hτ_term, hτ_cov⟩ :=
    exists_fin_termMap_biUnion Sfin
      (P := fun pt x ↦ x ∈ X ∧ ∃ y ∈ Y, (x, y) ∈ B pt ∧ F (x, y) = 0 ∧
        (∀ i, f i (x, y) = 0) ∧ (∀ j, 0 < g j (x, y)))
      (Q := fun x y ↦ y ∈ Y ∧ F (x, y) = 0 ∧ (∀ i, f i (x, y) = 0) ∧ (∀ j, 0 < g j (x, y)))
      (fun pt _ ↦ ⟨Rloc pt, τloc pt, hτterm pt, fun x ⟨hx, hex⟩ ↦ hτcov pt x hx hex⟩)
  refine ⟨R, τ, hτ_term, fun x hx ⟨y, hy, hF0, hf0, hg0⟩ ↦ ?_⟩
  have hxy := hSfin (show (x, y) ∈ X ×ˢ Y from ⟨hx, hy⟩)
  simp only [Set.mem_iUnion] at hxy
  rcases hxy with ⟨pt, hptS, hUpt⟩
  exact hτ_cov x ⟨pt, hptS, hx, y, hy, hUB pt hUpt, hF0, hf0, hg0⟩

/-- **Helper B (Local Noetherian Factorization Selection)**: around `(x₀, y₀) ∈ X ×ˢ Y`, produces
subboxes `X₁ ⊆ X`, `Y₁ ⊆ Y`, analytic coefficients `A_α(x)`, and a finite `L^*`-term selector on
the locus `∃ α, A_α(x) ≠ 0`. -/
theorem exists_local_noetherian_select {m k p q : ℕ}
    (ih : SelectHyp m)
    {aX bX : Fin k → ℝ} {aY bY : Fin (m + 1) → ℝ}
    {F : (Fin k → ℝ) × (Fin (m + 1) → ℝ) → ℝ}
    {f : Fin p → (Fin k → ℝ) × (Fin (m + 1) → ℝ) → ℝ}
    {g : Fin q → (Fin k → ℝ) × (Fin (m + 1) → ℝ) → ℝ}
    (hF : AnalyticOnNhd ℝ F (Real.compactBox aX bX ×ˢ Real.compactBox aY bY))
    (hf : ∀ i, AnalyticOnNhd ℝ (f i) (Real.compactBox aX bX ×ˢ Real.compactBox aY bY))
    (hg : ∀ j, AnalyticOnNhd ℝ (g j) (Real.compactBox aX bX ×ˢ Real.compactBox aY bY))
    {x₀ : Fin k → ℝ} {y₀ : Fin (m + 1) → ℝ}
    (hx₀ : x₀ ∈ Real.compactBox aX bX) (hy₀ : y₀ ∈ Real.compactBox aY bY) :
    ∃ (Ux : Set (Fin k → ℝ)) (Uy : Set (Fin (m + 1) → ℝ))
      (aX₁ bX₁ : Fin k → ℝ) (aY₁ bY₁ : Fin (m + 1) → ℝ)
      (M : ℕ) (A : Fin M → (Fin k → ℝ) → ℝ)
      (R : ℕ) (τ : Fin R → (Fin k → ℝ) → (Fin (m + 1) → ℝ)),
      IsOpen Ux ∧ IsOpen Uy ∧ x₀ ∈ Ux ∧ y₀ ∈ Uy ∧
      Real.compactBox aX₁ bX₁ ⊆ Real.compactBox aX bX ∧
      Real.compactBox aY₁ bY₁ ⊆ Real.compactBox aY bY ∧
      Ux ∩ Real.compactBox aX bX ⊆ Real.compactBox aX₁ bX₁ ∧
      Uy ∩ Real.compactBox aY bY ⊆ Real.compactBox aY₁ bY₁ ∧
      (∀ x ∈ Real.compactBox aX₁ bX₁, (∀ α, A α x = 0) →
        ∀ y ∈ Real.compactBox aY₁ bY₁, F (x, y) = 0) ∧
      (∀ r j, IsTermFun Real.anDivRootFamily (fun x ↦ τ r x j)) ∧
      ∀ x ∈ Real.compactBox aX₁ bX₁, (∃ α : Fin M, A α x ≠ 0) →
        (∃ y ∈ Real.compactBox aY₁ bY₁,
          F (x, y) = 0 ∧ (∀ i, f i (x, y) = 0) ∧ (∀ j, 0 < g j (x, y))) →
        ∃ r : Fin R, τ r x ∈ Real.compactBox aY₁ bY₁ ∧
          F (x, τ r x) = 0 ∧ (∀ i, f i (x, τ r x) = 0) ∧ (∀ j, 0 < g j (x, τ r x)) := by
  let X := Real.compactBox aX bX
  let Y := Real.compactBox aY bY
  obtain ⟨D, a, w, ha_an, hw_an, hF_eq, hnz_y₀⟩ :=
    Real.exists_multiIndex_noetherian_factorization (hF (x₀, y₀) ⟨hx₀, hy₀⟩)
  let I_D := Real.multiIndicesLe (m + 1) D
  let J_D := Real.multiIndicesEq (m + 1) (D + 1)
  have hnhds : ∀ᶠ pt : (Fin k → ℝ) × (Fin (m + 1) → ℝ) in 𝓝 (x₀, y₀),
      (∀ α ∈ I_D, AnalyticAt ℝ (a α) pt.1) ∧
      (∀ β ∈ J_D, ∀ α ∈ I_D, AnalyticAt ℝ (w β α) pt) ∧
      F pt = ∑ α ∈ I_D, a α pt.1 *
        (Real.monomialEval y₀ α pt.2 +
          ∑ β ∈ J_D, Real.monomialEval y₀ β pt.2 * w β α pt) := by
    have h1 : ∀ᶠ pt : (Fin k → ℝ) × (Fin (m + 1) → ℝ) in 𝓝 (x₀, y₀),
        ∀ α ∈ I_D, AnalyticAt ℝ (a α) pt.1 := by
      have ha_ev : ∀ᶠ x in 𝓝 x₀, ∀ α ∈ I_D, AnalyticAt ℝ (a α) x :=
        (eventually_all.mpr fun α : I_D ↦ (ha_an α.val).eventually_analyticAt).mono
          fun _ hx α hα ↦ hx ⟨α, hα⟩
      exact (continuous_fst.tendsto (x₀, y₀)).eventually ha_ev
    have h2 : ∀ᶠ pt : (Fin k → ℝ) × (Fin (m + 1) → ℝ) in 𝓝 (x₀, y₀),
        ∀ β ∈ J_D, ∀ α ∈ I_D, AnalyticAt ℝ (w β α) pt :=
      (eventually_all.mpr fun p : J_D × I_D ↦ (hw_an p.1.val p.2.val).eventually_analyticAt).mono
        fun _ hpt β hβ α hα ↦ hpt (⟨β, hβ⟩, ⟨α, hα⟩)
    exact h1.and (h2.and hF_eq)
  rw [nhds_prod_eq, Filter.eventually_prod_iff] at hnhds
  rcases hnhds with ⟨Px, hPx, Py, hPy, hPxy⟩
  obtain ⟨rX, hrX, hWx_sub⟩ := exists_pos_compactBox_subset_nhds hPx
  obtain ⟨rY, hrY, hWy_sub⟩ := exists_pos_compactBox_subset_nhds hPy
  let rX' := rX / 2
  let rY' := rY / 2
  have hrX' : 0 < rX' := half_pos hrX
  have hrY' : 0 < rY' := half_pos hrY
  let UY_big : Set (Fin (m + 1) → ℝ) :=
    Set.pi Set.univ fun i ↦ Set.Ioo (y₀ i - rY) (y₀ i + rY)
  have hUY_open : IsOpen UY_big := isOpen_wOpenBox _ _
  have hUY_conv : Convex ℝ UY_big := convex_pi fun _ _ ↦ convex_Ioo _ _
  have hUY_sub : UY_big ⊆ {y | Py y} :=
    fun y hy ↦ hWy_sub (openBox_subset_compactBox _ _ hy)
  let aWx' : Fin k → ℝ := fun i ↦ x₀ i - rX'
  let bWx' : Fin k → ℝ := fun i ↦ x₀ i + rX'
  let aWy' : Fin (m + 1) → ℝ := fun i ↦ y₀ i - rY'
  let bWy' : Fin (m + 1) → ℝ := fun i ↦ y₀ i + rY'
  let aX₁ : Fin k → ℝ := fun i ↦ max (aX i) (aWx' i)
  let bX₁ : Fin k → ℝ := fun i ↦ min (bX i) (bWx' i)
  let aY₁ : Fin (m + 1) → ℝ := fun i ↦ max (aY i) (aWy' i)
  let bY₁ : Fin (m + 1) → ℝ := fun i ↦ min (bY i) (bWy' i)
  let X₁ := Real.compactBox aX₁ bX₁
  let Y₁ := Real.compactBox aY₁ bY₁
  have hX₁_eq : X ∩ Real.compactBox aWx' bWx' = X₁ := compactBox_inter aX bX aWx' bWx'
  have hY₁_eq : Y ∩ Real.compactBox aWy' bWy' = Y₁ := compactBox_inter aY bY aWy' bWy'
  have hX₁_sub_Px : ∀ x ∈ X₁, Px x := fun x hx ↦ hWx_sub <| by
    rw [Real.mem_compactBox_iff]; intro i
    have hxi := (Real.mem_compactBox_iff.mp (hX₁_eq.symm.subset hx).2) i
    dsimp only [aWx', bWx', rX'] at hxi
    constructor <;> linarith [hxi.1, hxi.2]
  have hY₁_sub_UY : Y₁ ⊆ UY_big := fun y hy i _ ↦ by
    have hyi := (Real.mem_compactBox_iff.mp (hY₁_eq.symm.subset hy).2) i
    dsimp only [aWy', bWy', rY'] at hyi
    exact ⟨by linarith [hyi.1], by linarith [hyi.2]⟩
  let eI : Fin I_D.card ≃ {α // α ∈ I_D} := I_D.equivFin.symm
  let A : Fin I_D.card → (Fin k → ℝ) → ℝ := fun ν x ↦ a (eI ν).val x
  let Pbase : (Fin (m + 1) → ℕ) → (Fin k → ℝ) × (Fin (m + 1) → ℝ) → ℝ :=
    fun α pt ↦ Real.monomialEval y₀ α pt.2 +
      ∑ β ∈ J_D, Real.monomialEval y₀ β pt.2 * w β α pt
  have hA_an : ∀ ν, AnalyticOnNhd ℝ (A ν) X₁ := fun ν x hx ↦
    (hPxy (hX₁_sub_Px x hx) (hUY_sub (mem_openBox_radius y₀ hrY))).1 (eI ν).val (eI ν).property
  have hF_fac_on : ∀ x ∈ X₁, ∀ y ∈ Y₁,
      F (x, y) = ∑ ν : Fin I_D.card, A ν x * Pbase (eI ν).val (x, y) := by
    intro x hx y hy
    have hEq := (hPxy (hX₁_sub_Px x hx) (hUY_sub (hY₁_sub_UY hy))).2.2
    rw [hEq, ← Finset.sum_attach I_D fun α ↦ a α x * Pbase α (x, y)]
    exact Fintype.sum_equiv eI.symm
      (fun α : I_D ↦ a α.val x * Pbase α.val (x, y))
      (fun ν : Fin I_D.card ↦ A ν x * Pbase (eI ν).val (x, y))
      (fun α ↦ by simp [A])
  have hPbase_an :
      ∀ α ∈ I_D, ∀ x ∈ X₁, AnalyticOnNhd ℝ (fun y ↦ Pbase α (x, y)) UY_big := by
    intro α hα x hx y hy
    have hmon_an : ∀ γ : Fin (m + 1) → ℕ,
        AnalyticAt ℝ (fun y' ↦ Real.monomialEval y₀ γ y') y :=
      fun γ ↦ Finset.analyticAt_fun_prod Finset.univ fun i _ ↦
        (((ContinuousLinearMap.proj (R := ℝ) i).analyticAt y).sub analyticAt_const).pow (γ i)
    refine (hmon_an α).add (Finset.analyticAt_fun_sum J_D fun β hβ ↦ (hmon_an β).mul ?_)
    exact ((hPxy (hX₁_sub_Px x hx) (hUY_sub hy)).2.1 β hβ α hα).comp
      (analyticAt_const.prod analyticAt_id)
  have hPbase_an_prod : ∀ α ∈ I_D, AnalyticOnNhd ℝ (Pbase α) (X₁ ×ˢ Y₁) := by
    intro α hα ⟨x, y⟩ ⟨hx, hy⟩
    have hmon_an : ∀ γ : Fin (m + 1) → ℕ,
        AnalyticAt ℝ
          (fun pt : (Fin k → ℝ) × (Fin (m + 1) → ℝ) ↦ Real.monomialEval y₀ γ pt.2)
          (x, y) := fun γ ↦
      Finset.analyticAt_fun_prod Finset.univ fun i _ ↦
        ((((ContinuousLinearMap.proj (R := ℝ) i).comp
          (ContinuousLinearMap.snd ℝ (Fin k → ℝ) (Fin (m + 1) → ℝ))).analyticAt
            (x, y)).sub analyticAt_const).pow (γ i)
    refine (hmon_an α).add (Finset.analyticAt_fun_sum J_D fun β hβ ↦ (hmon_an β).mul ?_)
    exact (hPxy (hX₁_sub_Px x hx) (hUY_sub (hY₁_sub_UY hy))).2.1 β hβ α hα
  choose TA hTA_term hTA_eq using fun ν ↦
    IsTermFun.exists_eqOn_compactBox_of_analyticOnNhd (hA_an ν)
  have hbranch : ∀ ν₀ : Fin I_D.card,
      ∃ (Rν : ℕ) (τν : Fin Rν → (Fin k → ℝ) → (Fin (m + 1) → ℝ)),
        (∀ r j, IsTermFun Real.anDivRootFamily (fun x ↦ τν r x j)) ∧
        ∀ x, (x ∈ X₁ ∧ A ν₀ x ≠ 0 ∧ (∀ ν, |A ν x| ≤ |A ν₀ x|) ∧
            ∃ y ∈ Y₁, F (x, y) = 0 ∧ (∀ i, f i (x, y) = 0) ∧ (∀ j, 0 < g j (x, y))) →
          ∃ r : Fin Rν, τν r x ∈ Y₁ ∧
            F (x, τν r x) = 0 ∧ (∀ i, f i (x, τν r x) = 0) ∧ (∀ j, 0 < g j (x, τν r x)) := by
    intro ν₀
    let aXB : Fin (k + I_D.card) → ℝ := Fin.append aX₁ (fun _ ↦ (-1 : ℝ))
    let bXB : Fin (k + I_D.card) → ℝ := Fin.append bX₁ (fun _ ↦ (1 : ℝ))
    let XB := Real.compactBox aXB bXB
    have hXB_mem : ∀ z : Fin (k + I_D.card) → ℝ,
        z ∈ XB ↔ (z ∘ Fin.castAdd I_D.card) ∈ X₁ ∧
          (z ∘ Fin.natAdd k) ∈ Real.unitCube I_D.card := by
      intro z
      simp only [XB, X₁, Real.mem_compactBox_iff, Real.mem_unitCube_iff, aXB, bXB]
      constructor
      · intro hz
        exact ⟨fun i ↦ by simpa using hz (Fin.castAdd I_D.card i),
          fun j ↦ by simpa using hz (Fin.natAdd k j)⟩
      · rintro ⟨hx, hb⟩ u
        refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) u
        · simpa using hx i
        · simpa using hb j
    let H : (Fin (k + I_D.card) → ℝ) × (Fin (m + 1) → ℝ) → ℝ := fun pt ↦
      ∑ ν : Fin I_D.card,
        (if ν = ν₀ then (1 : ℝ) else pt.1 (Fin.natAdd k ν)) *
          Pbase (eI ν).val (pt.1 ∘ Fin.castAdd I_D.card, pt.2)
    have hproj_an : ∀ (z : Fin (k + I_D.card) → ℝ) (y : Fin (m + 1) → ℝ),
        AnalyticAt ℝ
          (fun pt : (Fin (k + I_D.card) → ℝ) × (Fin (m + 1) → ℝ) ↦
            (pt.1 ∘ Fin.castAdd I_D.card, pt.2)) (z, y) := fun z y ↦
      (analyticAt_pi_iff.mpr fun i ↦
        ((ContinuousLinearMap.proj (R := ℝ) (Fin.castAdd I_D.card i)).comp
          (ContinuousLinearMap.fst ℝ (Fin (k + I_D.card) → ℝ)
            (Fin (m + 1) → ℝ))).analyticAt (z, y)).prod analyticAt_snd
    have hH_an : AnalyticOnNhd ℝ H (XB ×ˢ Y₁) := by
      rintro ⟨z, y⟩ ⟨hz, hy⟩
      have hzx : z ∘ Fin.castAdd I_D.card ∈ X₁ := ((hXB_mem z).mp hz).1
      refine Finset.analyticAt_fun_sum Finset.univ fun ν _ ↦ ?_
      have hcoeff : AnalyticAt ℝ
          (fun pt : (Fin (k + I_D.card) → ℝ) × (Fin (m + 1) → ℝ) ↦
            if ν = ν₀ then (1 : ℝ) else pt.1 (Fin.natAdd k ν)) (z, y) := by
        by_cases hν : ν = ν₀
        · simpa [hν] using analyticAt_const
        · simp only [hν, ↓reduceIte]
          exact ((ContinuousLinearMap.proj (R := ℝ) (Fin.natAdd k ν)).comp
            (ContinuousLinearMap.fst ℝ (Fin (k + I_D.card) → ℝ)
              (Fin (m + 1) → ℝ))).analyticAt (z, y)
      exact hcoeff.mul ((hPbase_an_prod (eI ν).val (eI ν).property _ ⟨hzx, hy⟩).comp (hproj_an z y))
    have hH_nz : ∀ z ∈ XB, ∀ y₁ ∈ Y₁, ¬ (fun y' ↦ H (z, y')) =ᶠ[𝓝 y₁] 0 := by
      intro z hz y₁ hy₁ hev
      have hzx : z ∘ Fin.castAdd I_D.card ∈ X₁ := ((hXB_mem z).mp hz).1
      have hHan_UY : AnalyticOnNhd ℝ (fun y' ↦ H (z, y')) UY_big := fun y hy ↦ by
        change AnalyticAt ℝ
          (fun y' ↦ ∑ ν : Fin I_D.card,
            (if ν = ν₀ then (1 : ℝ) else z (Fin.natAdd k ν)) *
              Pbase (eI ν).val (z ∘ Fin.castAdd I_D.card, y')) y
        exact Finset.analyticAt_fun_sum Finset.univ fun ν _ ↦
          analyticAt_const.mul (hPbase_an (eI ν).val (eI ν).property _ hzx y hy)
      have hzero_UY : Set.EqOn (fun y' ↦ H (z, y')) 0 UY_big :=
        hHan_UY.eqOn_zero_of_preconnected_of_eventuallyEq_zero hUY_conv.isPreconnected
          (hY₁_sub_UY hy₁) hev
      have hzero_y₀ : (fun y' ↦ H (z, y')) =ᶠ[𝓝 y₀] 0 :=
        Filter.mem_of_superset (hUY_open.mem_nhds (mem_openBox_radius y₀ hrY)) hzero_UY
      let bfun : (Fin (m + 1) → ℕ) → ℝ := fun α ↦
        if hα : α ∈ I_D then
          let ν := eI.symm ⟨α, hα⟩
          if ν = ν₀ then (1 : ℝ) else z (Fin.natAdd k ν)
        else 0
      have hcont_w : ∀ β ∈ J_D, ∀ α ∈ I_D,
          ContinuousAt (fun y' ↦ w β α (z ∘ Fin.castAdd I_D.card, y')) y₀ :=
        fun β hβ α hα ↦
          (((hPxy (hX₁_sub_Px _ hzx)
              (hUY_sub (mem_openBox_radius y₀ hrY))).2.1 β hβ α hα).comp
            (analyticAt_const.prod analyticAt_id)).continuousAt
      have hb_nz : ∃ α₀ ∈ I_D, bfun α₀ ≠ 0 := ⟨(eI ν₀).val, (eI ν₀).property, by simp [bfun]⟩
      refine hnz_y₀ (z ∘ Fin.castAdd I_D.card) bfun hcont_w hb_nz ?_
      filter_upwards [hzero_y₀] with y' hy'
      change ∑ α ∈ I_D, bfun α * Pbase α (z ∘ Fin.castAdd I_D.card, y') = 0
      rw [← Finset.sum_coe_sort I_D
        fun α ↦ bfun α * Pbase α (z ∘ Fin.castAdd I_D.card, y')]
      rw [Fintype.sum_equiv eI.symm
        (fun α : I_D ↦ bfun α.val * Pbase α.val (z ∘ Fin.castAdd I_D.card, y'))
        (fun ν ↦
          (if ν = ν₀ then (1 : ℝ) else z (Fin.natAdd k ν)) *
            Pbase (eI ν).val (z ∘ Fin.castAdd I_D.card, y'))
        (fun ⟨α, hα⟩ ↦ by simp [bfun, hα])]
      exact hy'
    let fB : Fin p → (Fin (k + I_D.card) → ℝ) × (Fin (m + 1) → ℝ) → ℝ :=
      fun i pt ↦ f i (pt.1 ∘ Fin.castAdd I_D.card, pt.2)
    let gB : Fin q → (Fin (k + I_D.card) → ℝ) × (Fin (m + 1) → ℝ) → ℝ :=
      fun j pt ↦ g j (pt.1 ∘ Fin.castAdd I_D.card, pt.2)
    have hfB_an : ∀ i, AnalyticOnNhd ℝ (fB i) (XB ×ˢ Y₁) := by
      rintro i ⟨z, y⟩ ⟨hz, hy⟩
      exact (hf i _ ⟨(hX₁_eq.symm.subset ((hXB_mem z).mp hz).1).1,
        (hY₁_eq.symm.subset hy).1⟩).comp (hproj_an z y)
    have hgB_an : ∀ j, AnalyticOnNhd ℝ (gB j) (XB ×ˢ Y₁) := by
      rintro j ⟨z, y⟩ ⟨hz, hy⟩
      exact (hg j _ ⟨(hX₁_eq.symm.subset ((hXB_mem z).mp hz).1).1,
        (hY₁_eq.symm.subset hy).1⟩).comp (hproj_an z y)
    obtain ⟨RB, τB, hτB_term, hτB_cov⟩ :=
      selectHyp_of_fiber_not_eventuallyEq_zero ih hH_an hfB_an hgB_an hH_nz
    let mapTerm : Fin (k + I_D.card) → (Fin k → ℝ) → ℝ :=
      Fin.addCases (fun i x ↦ x i)
        (fun ν x ↦ Real.wResDivFun ![TA ν x, TA ν₀ x])
    have hmapTerm : ∀ u, IsTermFun Real.anDivRootFamily (mapTerm u) := by
      intro u
      refine Fin.addCases (fun i ↦ ?_) (fun ν ↦ ?_) u
      · simpa [mapTerm] using IsTermFun.proj i
      · simp only [mapTerm, Fin.addCases_right]
        refine IsTermFun.apply Real.wResDivFun Real.restrictedDivFun_mem_anDivRootFamily
          (fun idx x ↦ (![TA ν x, TA ν₀ x] : Fin 2 → ℝ) idx) (fun idx ↦ ?_)
        fin_cases idx
        · exact ((hTA_term ν).mono Real.restrictedAnalyticFamily_subset_anDivRootFamily).of_eq
            (by ext; rfl)
        · exact ((hTA_term ν₀).mono Real.restrictedAnalyticFamily_subset_anDivRootFamily).of_eq
            (by ext; rfl)
    refine ⟨RB, fun r x ↦ τB r (fun u ↦ mapTerm u x),
      fun r j ↦ (hτB_term r j).comp mapTerm hmapTerm, ?_⟩
    rintro x ⟨hx₁, hA0, hle, y, hy₁, hF0, hf0, hg0⟩
    have hleft : (fun u ↦ mapTerm u x) ∘ Fin.castAdd I_D.card = x := by
      ext i; simp [mapTerm]
    have hmap_XB : (fun u ↦ mapTerm u x) ∈ XB := by
      rw [hXB_mem]
      refine ⟨by simpa [hleft] using hx₁, Real.mem_unitCube_iff.mpr fun ν ↦ ?_⟩
      simp only [Function.comp_apply, mapTerm, Fin.addCases_right]
      rw [hTA_eq ν hx₁, hTA_eq ν₀ hx₁,
        Real.restrictedDivFun_of_le_ne (x := ![A ν x, A ν₀ x]) (hle ν) hA0]
      have habs : |A ν x / A ν₀ x| ≤ 1 := by
        rw [abs_div, div_le_one (abs_pos.mpr hA0)]; exact hle ν
      exact abs_le.mp habs
    have hF_eq_H : ∀ y' ∈ Y₁, F (x, y') = A ν₀ x * H (fun u ↦ mapTerm u x, y') := fun y' hy' ↦ by
      rw [hF_fac_on x hx₁ y' hy']
      dsimp only [H]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun ν _ ↦ ?_
      rw [hleft]
      by_cases hν : ν = ν₀
      · subst hν; simp
      · simp only [hν, ↓reduceIte, mapTerm, Fin.addCases_right]
        have hdiv : Real.wResDivFun ![TA ν x, TA ν₀ x] = A ν x / A ν₀ x := by
          rw [hTA_eq ν hx₁, hTA_eq ν₀ hx₁]
          exact Real.restrictedDivFun_of_le_ne (x := ![A ν x, A ν₀ x]) (hle ν) hA0
        rw [hdiv]
        field_simp [hA0]
    have hH0 : H (fun u ↦ mapTerm u x, y) = 0 :=
      (mul_eq_zero.mp ((hF_eq_H y hy₁).symm.trans hF0)).resolve_left hA0
    obtain ⟨r, hry₁, hrH, hrf, hrg⟩ := hτB_cov (fun u ↦ mapTerm u x) hmap_XB
      ⟨y, hy₁, hH0, fun i ↦ by simpa [fB, hleft] using hf0 i,
        fun j ↦ by simpa [gB, hleft] using hg0 j⟩
    refine ⟨r, hry₁, ?_, ?_, ?_⟩
    · rw [hF_eq_H _ hry₁, hrH, mul_zero]
    · intro i; simpa [fB, hleft] using hrf i
    · intro j; simpa [gB, hleft] using hrg j
  obtain ⟨R, τ, hτ_term, hτ_cov⟩ := exists_fin_termMap_iUnion
    (Q := fun x y ↦ y ∈ Y₁ ∧ F (x, y) = 0 ∧ (∀ i, f i (x, y) = 0) ∧ (∀ j, 0 < g j (x, y)))
    hbranch
  refine ⟨Set.pi Set.univ fun i ↦ Set.Ioo (aWx' i) (bWx' i),
    Set.pi Set.univ fun i ↦ Set.Ioo (aWy' i) (bWy' i),
    aX₁, bX₁, aY₁, bY₁, I_D.card, A, R, τ,
    isOpen_wOpenBox aWx' bWx', isOpen_wOpenBox aWy' bWy',
    mem_openBox_radius x₀ hrX', mem_openBox_radius y₀ hrY',
    fun x hx ↦ (hX₁_eq.symm.subset hx).1, fun y hy ↦ (hY₁_eq.symm.subset hy).1,
    fun x hx ↦ hX₁_eq.subset ⟨hx.2, openBox_subset_compactBox aWx' bWx' hx.1⟩,
    fun y hy ↦ hY₁_eq.subset ⟨hy.2, openBox_subset_compactBox aWy' bWy' hy.1⟩,
    (fun x hx hA0 y hy ↦ by
      rw [hF_fac_on x hx y hy]
      exact Finset.sum_eq_zero fun ν _ ↦ by simp [hA0 ν]),
    hτ_term, ?_⟩
  rintro x hx₁ ⟨ν₁, hν₁⟩ hy
  obtain ⟨ν₀, _, hmax⟩ := Finset.exists_max_image Finset.univ (fun ν ↦ |A ν x|)
    ⟨ν₁, Finset.mem_univ ν₁⟩
  have hAν₀ : A ν₀ x ≠ 0 := by
    intro h0
    have hle := hmax ν₁ (Finset.mem_univ ν₁)
    rw [h0, abs_zero] at hle
    exact hν₁ (abs_eq_zero.mp (le_antisymm hle (abs_nonneg _)))
  exact hτ_cov x ⟨ν₀, hx₁, hAν₀, fun ν ↦ hmax ν (Finset.mem_univ ν), hy⟩

end FirstOrder.Language
