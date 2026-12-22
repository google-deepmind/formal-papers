module

public import PaperLib.Analysis.AnalyticOMinimality.AnalyticFamily
public import PaperLib.Analysis.AnalyticOMinimality.AnalyticGerm

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.Analytic.Complexification.Weierstrass
import TauCeti.Analysis.Analytic.SingularDirection
import TauCeti.Geometry.RealAlgebraic.CAD.Existence
import TauCeti.Geometry.RealAlgebraic.Semialgebraic.QuantifierElimination

/-!
# Gabrielov–Denef–van den Dries Analytic Projection Theorem

Proves that the coordinate projection of any basic real-analytic equality and strict-inequality
system over a product of compact coordinate boxes is quantifier-free definable in
`Real.anDivFamily` (`FirstOrder.Language.isQFDefinableIn_anDivFamily_proj_compactBox`).

## Main declarations

- `FirstOrder.Language.isQFDefinableIn_anDivFamily_proj_compactBox`: core Gabrielov–Denef–
  van den Dries projection theorem for basic analytic systems on compact boxes.
-/

@[expose] public section

open Filter Topology

namespace FirstOrder.Language

/-! ### 1. Analytic Box-Cover, Polynomial, and Semialgebraic Helpers -/

private lemma compactBox_inter {m : ℕ} (a₁ b₁ a₂ b₂ : Fin m → ℝ) :
    Real.compactBox a₁ b₁ ∩ Real.compactBox a₂ b₂ =
      Real.compactBox (fun i ↦ max (a₁ i) (a₂ i)) (fun i ↦ min (b₁ i) (b₂ i)) := by
  ext x
  simp only [Set.mem_inter_iff, Real.mem_compactBox_iff, max_le_iff, le_min_iff, ← forall_and]
  exact forall_congr' fun _ ↦ by tauto

private lemma isCompact_compactBox {m : ℕ} (a b : Fin m → ℝ) :
    IsCompact (Real.compactBox a b) := by
  rw [Real.compactBox_def]; exact isCompact_univ_pi fun _ ↦ isCompact_Icc

private lemma isOpen_wOpenBox {m : ℕ} (a b : Fin m → ℝ) :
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

private lemma openBox_subset_compactBox {m : ℕ} (a b : Fin m → ℝ) :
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

/-- Linear equivalence splitting the last coordinate of `Fin (m + 1) → ℝ`. -/
private noncomputable def splitLastCLE (m : ℕ) :
    (Fin (m + 1) → ℝ) ≃L[ℝ] (Fin m → ℝ) × ℝ :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun y ↦ (Fin.init y, y (Fin.last m))
      invFun := fun p ↦ Fin.snoc p.1 p.2
      left_inv := fun y ↦ Fin.snoc_init_self y
      right_inv := fun ⟨u, t⟩ ↦ Prod.ext (by simp) (by simp)
      map_add' := fun y₁ y₂ ↦ Prod.ext (by ext i; simp [Fin.init]) rfl
      map_smul' := fun c y ↦ Prod.ext (by ext i; simp [Fin.init]) rfl }

/-- Linear equivalence splitting `Fin (k + m) → ℝ` into `Fin k → ℝ` and `Fin m → ℝ`. -/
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

/-- Index type for the Weierstrass coefficients and affine box bounds in the local elimination. -/
private abbrev WeierstrassParamIdx (d p q r : ℕ) : Type :=
  Fin d ⊕ (Fin p × Fin d) ⊕ (Fin q × Fin d) ⊕ Fin r

private lemma isSemialgebraic_exists_weierstrass_root {d p q r : ℕ} (δ : ℝ)
    (aY bY ℓ₁ : Fin r → ℝ) :
    TauCeti.IsSemialgebraic
      {z : WeierstrassParamIdx d p q r → ℝ |
        ∃ s : ℝ, -δ ≤ s ∧ s ≤ δ ∧
          s ^ d + ∑ α : Fin d, z (Sum.inl α) * s ^ (α : ℕ) = 0 ∧
          (∀ i : Fin p, ∑ α : Fin d, z (Sum.inr (Sum.inl (i, α))) * s ^ (α : ℕ) = 0) ∧
          (∀ j : Fin q,
            0 < ∑ α : Fin d, z (Sum.inr (Sum.inr (Sum.inl (j, α)))) * s ^ (α : ℕ)) ∧
          (∀ ν : Fin r,
            aY ν ≤ z (Sum.inr (Sum.inr (Sum.inr ν))) + s * ℓ₁ ν ∧
            z (Sum.inr (Sum.inr (Sum.inr ν))) + s * ℓ₁ ν ≤ bY ν)} := by
  let σ := WeierstrassParamIdx d p q r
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

/-! ### 4. The Gabrielov–Denef–van den Dries Analytic Projection Theorem -/

/-- Induction hypothesis at fiber dimension `m`: every projection of a basic real-analytic system
over a product of compact boxes `X × Y` (`dim Y = m`) is quantifier-free definable in
`Real.anDivFamily`. -/
private def BasicAnalyticProjHyp (m : ℕ) : Prop :=
  ∀ (k p q : ℕ) (aX bX : Fin k → ℝ) (aY bY : Fin m → ℝ)
    (f : Fin p → (Fin k → ℝ) × (Fin m → ℝ) → ℝ)
    (g : Fin q → (Fin k → ℝ) × (Fin m → ℝ) → ℝ),
    (∀ i, AnalyticOnNhd ℝ (f i) (Real.compactBox aX bX ×ˢ Real.compactBox aY bY)) →
    (∀ j, AnalyticOnNhd ℝ (g j) (Real.compactBox aX bX ×ˢ Real.compactBox aY bY)) →
    IsQFDefinableIn Real.anDivFamily
      {x : Fin k → ℝ | x ∈ Real.compactBox aX bX ∧
        ∃ y ∈ Real.compactBox aY bY, (∀ i, f i (x, y) = 0) ∧ (∀ j, 0 < g j (x, y))}

private lemma basicAnalyticProj_zero : BasicAnalyticProjHyp 0 := by
  intro k p q aX bX aY bY f g hf hg
  have h0mem : (0 : Fin 0 → ℝ) ∈ Real.compactBox aY bY :=
    Real.mem_compactBox_iff.mpr fun i ↦ Fin.elim0 i
  have hfan : ∀ i : Fin p, AnalyticOnNhd ℝ (fun x ↦ f i (x, 0)) (Real.compactBox aX bX) :=
    fun i x hx ↦
      (hf i (x, 0) ⟨hx, h0mem⟩).comp (f := fun x' : Fin k → ℝ ↦ (x', (0 : Fin 0 → ℝ)))
        (analyticAt_id.prod analyticAt_const)
  have hgan : ∀ j : Fin q, AnalyticOnNhd ℝ (fun x ↦ g j (x, 0)) (Real.compactBox aX bX) :=
    fun j x hx ↦
      (hg j (x, 0) ⟨hx, h0mem⟩).comp (f := fun x' : Fin k → ℝ ↦ (x', (0 : Fin 0 → ℝ)))
        (analyticAt_id.prod analyticAt_const)
  choose Tf hTf_term hTf_eq using fun i ↦
    IsTermFun.exists_eqOn_compactBox_of_analyticOnNhd (hfan i)
  choose Tg hTg_term hTg_eq using fun j ↦
    IsTermFun.exists_eqOn_compactBox_of_analyticOnNhd (hgan j)
  have hS_eq :
      {x : Fin k → ℝ | x ∈ Real.compactBox aX bX ∧
        ∃ y ∈ Real.compactBox aY bY, (∀ i, f i (x, y) = 0) ∧ (∀ j, 0 < g j (x, y))} =
      Real.compactBox aX bX ∩
        (⋂ i : Fin p, {x | Tf i x = 0}) ∩
        (⋂ j : Fin q, {x | 0 < Tg j x}) := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
    constructor
    · rintro ⟨hx, y, _, hfy, hgy⟩
      have hy0 : y = 0 := Subsingleton.elim y 0
      subst hy0
      exact ⟨⟨hx, fun i ↦ (hTf_eq i hx).trans (hfy i)⟩,
        fun j ↦ by simpa [hTg_eq j hx] using hgy j⟩
    · rintro ⟨⟨hx, hTf⟩, hTg⟩
      exact ⟨hx, 0, h0mem, fun i ↦ (hTf_eq i hx).symm.trans (hTf i),
        fun j ↦ by have h := hTg_eq j hx; dsimp only at h; rw [← h]; exact hTg j⟩
  rw [hS_eq]
  refine ((IsQFDefinableIn.compactBox aX bX).inter
    (IsQFDefinableIn.iInter _ fun i ↦
      IsQFDefinableIn.eqLocus
        ((hTf_term i).mono Real.restrictedAnalyticFamily_subset_anDivFamily)
        IsTermFun.zero)).inter
    (IsQFDefinableIn.iInter _ fun j ↦
      IsQFDefinableIn.ltLocus IsTermFun.zero
        ((hTg_term j).mono Real.restrictedAnalyticFamily_subset_anDivFamily))

/-- Applying the dimension-`m` hypothesis to a single sign condition on finitely many analytic
functions on `X × W`. -/
private lemma basicAnalyticProj_of_sign_pattern {m k N : ℕ}
    (ih : BasicAnalyticProjHyp m)
    {aX bX : Fin k → ℝ} {aW bW : Fin m → ℝ}
    {h : Fin N → (Fin k → ℝ) × (Fin m → ℝ) → ℝ}
    (hh : ∀ ν, AnalyticOnNhd ℝ (h ν) (Real.compactBox aX bX ×ˢ Real.compactBox aW bW))
    (ε : Fin N → SignType) :
    IsQFDefinableIn Real.anDivFamily
      {x : Fin k → ℝ | x ∈ Real.compactBox aX bX ∧
        ∃ u ∈ Real.compactBox aW bW, ∀ ν : Fin N, SignType.sign (h ν (x, u)) = ε ν} := by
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
  refine (ih k S0.card Sp.card aX bX aW bW f g hf hg).of_eq ?_
  ext x
  simp only [Set.mem_ofPred_eq]
  refine and_congr_right fun _ ↦ exists_congr fun u ↦ and_congr_right fun _ ↦ ?_
  constructor
  · rintro ⟨hf0, hgp⟩ ν
    cases hε : ε ν with
    | zero =>
      have hmem : ν ∈ S0 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hε⟩
      have hv := hf0 (e0.symm ⟨ν, hmem⟩)
      have hev : (e0 (e0.symm ⟨ν, hmem⟩)).val = ν := by simp
      simp only [f, hev] at hv
      exact sign_eq_zero_iff.mpr hv
    | pos =>
      have hmem : ν ∈ Sp := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hε]⟩
      have hv := hgp (ep.symm ⟨ν, hmem⟩)
      have hev : (ep (ep.symm ⟨ν, hmem⟩)).val = ν := by simp
      simp only [g, hev, hε, SignType.pos_eq_one, ↓reduceIte] at hv
      exact sign_eq_one_iff.mpr hv
    | neg =>
      have hmem : ν ∈ Sp := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hε]⟩
      have hv := hgp (ep.symm ⟨ν, hmem⟩)
      have hev : (ep (ep.symm ⟨ν, hmem⟩)).val = ν := by simp
      have hne1 : (SignType.neg : SignType) ≠ 1 := by decide
      simp only [g, hev, hε, hne1, ↓reduceIte, neg_pos] at hv
      exact sign_eq_neg_one_iff.mpr hv
  · intro hsign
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

/-- **Helper A (Weierstrass Elimination Step)**: assuming `BasicAnalyticProjHyp m`, if `F(x, ·)`
is nowhere eventually zero along `X ×ˢ Y` (`dim Y = m + 1`), then the projection of
`F = 0 ∧ (∀ i, f_i = 0) ∧ (∀ j, 0 < g_j)` over `Y` is QF-definable in `Real.anDivFamily`. -/
private lemma basicAnalyticProj_of_fiber_not_eventuallyEq_zero {m k p q : ℕ}
    (ih : BasicAnalyticProjHyp m)
    {aX bX : Fin k → ℝ} {aY bY : Fin (m + 1) → ℝ}
    {F : (Fin k → ℝ) × (Fin (m + 1) → ℝ) → ℝ}
    {f : Fin p → (Fin k → ℝ) × (Fin (m + 1) → ℝ) → ℝ}
    {g : Fin q → (Fin k → ℝ) × (Fin (m + 1) → ℝ) → ℝ}
    (hF : AnalyticOnNhd ℝ F (Real.compactBox aX bX ×ˢ Real.compactBox aY bY))
    (hf : ∀ i, AnalyticOnNhd ℝ (f i) (Real.compactBox aX bX ×ˢ Real.compactBox aY bY))
    (hg : ∀ j, AnalyticOnNhd ℝ (g j) (Real.compactBox aX bX ×ˢ Real.compactBox aY bY))
    (hF_nz : ∀ x ∈ Real.compactBox aX bX, ∀ y ∈ Real.compactBox aY bY,
      ¬ (fun y' ↦ F (x, y')) =ᶠ[𝓝 y] 0) :
    IsQFDefinableIn Real.anDivFamily
      {x : Fin k → ℝ | x ∈ Real.compactBox aX bX ∧
        ∃ y ∈ Real.compactBox aY bY,
          F (x, y) = 0 ∧ (∀ i, f i (x, y) = 0) ∧ (∀ j, 0 < g j (x, y))} := by
  let X := Real.compactBox aX bX
  let Y := Real.compactBox aY bY
  -- Local elimination around each `(x₀, y₀) ∈ X ×ˢ Y`.
  have hlocal : ∀ pt : (Fin k → ℝ) × (Fin (m + 1) → ℝ), pt ∈ X ×ˢ Y →
      ∃ (U : Set ((Fin k → ℝ) × (Fin (m + 1) → ℝ)))
        (B : Set ((Fin k → ℝ) × (Fin (m + 1) → ℝ))),
        IsOpen U ∧ pt ∈ U ∧ U ⊆ B ∧
        IsQFDefinableIn Real.anDivFamily
          {x : Fin k → ℝ | x ∈ X ∧
            ∃ y ∈ Y, (x, y) ∈ B ∧
              F (x, y) = 0 ∧ (∀ i, f i (x, y) = 0) ∧ (∀ j, 0 < g j (x, y))} := by
    rintro ⟨x₀, y₀⟩ ⟨hx₀, hy₀⟩
    let eY := splitLastCLE m
    let eXU := splitAppendCLE k m
    -- Linear change of variables in `y` putting `F(x₀, ·)` in general position.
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
    -- Apply real Weierstrass preparation to `F` in `(z, t)` at `(z₀, t₀)`.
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
    -- Apply real Weierstrass division to each `f i` and `g j`.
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
    -- Shrink to a common product neighborhood `W_x × W_u × [t₀ - δ, t₀ + δ]`.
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
            ∑ α : Fin d, rg j α zt.1 * (zt.2 - t₀) ^ (α : ℕ)) := by
      refine (hU_an.continuousAt.eventually_ne hU0).and (hFfac.and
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
    refine ⟨Uopen_x ×ˢ Uopen_y, Bset, ?_, ?_, ?_, ?_⟩
    · exact (isOpen_wOpenBox aWx bWx).prod
        (M.toHomeomorph.isOpenMap _ ((isOpen_wOpenBox aWu bWu).prod isOpen_Ioo))
    · refine ⟨mem_openBox_radius x₀ hrX, ⟨(u₀, t₀), ⟨mem_openBox_radius u₀ hrU,
        by constructor <;> linarith⟩, hMu₀⟩⟩
    · rintro ⟨x, y⟩ ⟨hxU, ⟨⟨u, t⟩, ⟨huU, htU⟩, rfl⟩⟩
      exact ⟨openBox_subset_compactBox aWx bWx hxU,
        ⟨(u, t), ⟨openBox_subset_compactBox aWu bWu huU, ⟨htU.1.le, htU.2.le⟩⟩, rfl⟩⟩
    -- Now prove QF definability on `X ∩ Wx` via semialgebraic elimination of `s = t - t₀`.
    let aX' : Fin k → ℝ := fun i ↦ max (aX i) (aWx i)
    let bX' : Fin k → ℝ := fun i ↦ min (bX i) (bWx i)
    have hX'_eq : X ∩ Wx = Real.compactBox aX' bX' := compactBox_inter aX bX aWx bWx
    let ℓ₁ : Fin (m + 1) → ℝ := fun ν ↦ M (0, 1) ν
    let S_alg :=
      {z : WeierstrassParamIdx d p q (m + 1) → ℝ |
        ∃ s : ℝ, -δ' ≤ s ∧ s ≤ δ' ∧
          s ^ d + ∑ α : Fin d, z (Sum.inl α) * s ^ (α : ℕ) = 0 ∧
          (∀ i : Fin p, ∑ α : Fin d, z (Sum.inr (Sum.inl (i, α))) * s ^ (α : ℕ) = 0) ∧
          (∀ j : Fin q, 0 < ∑ α : Fin d,
            z (Sum.inr (Sum.inr (Sum.inl (j, α)))) * s ^ (α : ℕ)) ∧
          (∀ ν : Fin (m + 1),
            aY ν ≤ z (Sum.inr (Sum.inr (Sum.inr ν))) + s * ℓ₁ ν ∧
            z (Sum.inr (Sum.inr (Sum.inr ν))) + s * ℓ₁ ν ≤ bY ν)}
    have hSalg : TauCeti.IsSemialgebraic S_alg :=
      isSemialgebraic_exists_weierstrass_root δ' aY bY ℓ₁
    obtain ⟨N, Q, Φ, hSalg_eq⟩ := hSalg.exists_eq_setOf_sign_eval
    -- Analytic evaluation map `φ : WeierstrassParamIdx → (X' × Wu) → ℝ`.
    let φ : WeierstrassParamIdx d p q (m + 1) → (Fin k → ℝ) × (Fin m → ℝ) → ℝ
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
    -- Show our target local projection equals the finite union over sign patterns with `Φ ε`.
    have hM_shift : ∀ (u : Fin m → ℝ) (s : ℝ) (ν : Fin (m + 1)),
        M (u, t₀ + s) ν = M (u, t₀) ν + s * ℓ₁ ν := by
      intro u s ν
      have h1 : (u, t₀ + s) = (u, t₀) + s • ((0 : Fin m → ℝ), (1 : ℝ)) := by
        ext <;> simp
      rw [h1, map_add, map_smul]; simp [ℓ₁]
    let validEps : Finset (Fin N → SignType) :=
      @Finset.filter _ Φ (Classical.decPred Φ) Finset.univ
    have hEq_union :
        {x : Fin k → ℝ | x ∈ X ∧
          ∃ y ∈ Y, (x, y) ∈ Bset ∧
            F (x, y) = 0 ∧ (∀ i, f i (x, y) = 0) ∧ (∀ j, 0 < g j (x, y))} =
        ⋃ ε ∈ validEps,
          {x : Fin k → ℝ | x ∈ Real.compactBox aX' bX' ∧
            ∃ u ∈ Wu, ∀ ν : Fin N, SignType.sign (hpoly ν (x, u)) = ε ν} := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, validEps, Finset.mem_filter,
        Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hxX, y, hyY, ⟨hxWx, ⟨⟨u, t⟩, ⟨huWu, htIcc⟩, rfl⟩⟩,
            hF0, hf0, hg0⟩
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
        exact ⟨fun ν ↦ SignType.sign (hpoly ν (x, u)),
          hmem_alg, hx', u, huWu, fun _ ↦ rfl⟩
      · rintro ⟨ε, hΦε, hx', u, huWu, hsign⟩
        have hxXW : x ∈ X ∧ x ∈ Wx := hX'_eq.symm.subset hx'
        have hmem_alg : (fun idx ↦ φ idx (x, u)) ∈ S_alg := by
          rw [hSalg_eq]
          change Φ fun ν ↦ SignType.sign (hpoly ν (x, u))
          simpa [funext hsign] using hΦε
        rcases hmem_alg with ⟨s, hs1, hs2, hmon, hfrem, hgrem, hbox⟩
        let t := t₀ + s
        have htIcc : t ∈ Set.Icc (t₀ - δ') (t₀ + δ') := ⟨by linarith, by linarith⟩
        have hprop := (hP12 (hPxu (hWx_sub hxXW.2) (hWu_sub huWu)) (hIcc_sub htIcc)).2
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
        refine ⟨hxXW.1, M (u, t), ?_,
          ⟨hxXW.2, ⟨(u, t), ⟨huWu, htIcc⟩, rfl⟩⟩, ?_, ?_, ?_⟩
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
    rw [hEq_union]
    exact IsQFDefinableIn.biUnion validEps _ fun ε _ ↦
      basicAnalyticProj_of_sign_pattern ih hhpoly_an ε
  -- Pass from the local cover of compact `X ×ˢ Y` to a finite subcover.
  have hcomp : IsCompact (X ×ˢ Y) :=
    (isCompact_compactBox aX bX).prod (isCompact_compactBox aY bY)
  choose U B hUopen hptU hUB hBdef using fun pt : X ×ˢ Y ↦ hlocal pt.val pt.property
  have hcover : X ×ˢ Y ⊆ ⋃ pt : X ×ˢ Y, U pt :=
    fun p hp ↦ Set.mem_iUnion.mpr ⟨⟨p, hp⟩, hptU ⟨p, hp⟩⟩
  obtain ⟨Sfin, hSfin⟩ := hcomp.elim_finite_subcover U hUopen hcover
  have hEq_global :
      {x : Fin k → ℝ | x ∈ X ∧
        ∃ y ∈ Y, F (x, y) = 0 ∧ (∀ i, f i (x, y) = 0) ∧ (∀ j, 0 < g j (x, y))} =
      ⋃ pt ∈ Sfin,
        {x : Fin k → ℝ | x ∈ X ∧
          ∃ y ∈ Y, (x, y) ∈ B pt ∧
            F (x, y) = 0 ∧ (∀ i, f i (x, y) = 0) ∧ (∀ j, 0 < g j (x, y))} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
    constructor
    · rintro ⟨hx, y, hy, hF0, hf0, hg0⟩
      have hxy := hSfin (show (x, y) ∈ X ×ˢ Y from ⟨hx, hy⟩)
      simp only [Set.mem_iUnion] at hxy
      rcases hxy with ⟨pt, hptS, hxyU⟩
      exact ⟨pt, hptS, hx, y, hy, hUB pt hxyU, hF0, hf0, hg0⟩
    · rintro ⟨pt, _, hx, y, hy, _, hF0, hf0, hg0⟩
      exact ⟨hx, y, hy, hF0, hf0, hg0⟩
  rw [hEq_global]
  exact IsQFDefinableIn.biUnion Sfin _ fun pt _ ↦ hBdef pt

/-- **Helper B (Local Noetherian Factorization Elimination)**: around `(x₀, y₀) ∈ X ×ˢ Y`,
there exist a local open product `Ux ×ˢ Uy` and compact subboxes `X₁ ⊆ X`, `Y₁ ⊆ Y` with
finitely many analytic coefficient functions `A_α(x)` on `X₁` such that:
1. whenever all `A_α(x) = 0`, `F(x, ·) ≡ 0` on `Y₁`;
2. on `∃ α, A_α(x) ≠ 0`, the projection of `F = 0 ∧ (∀ i, f_i = 0) ∧ (∀ j, 0 < g_j)`
   over `Y₁` is QF-definable in `Real.anDivFamily`. -/
private lemma exists_local_noetherian_proj {m k p q : ℕ}
    (ih : BasicAnalyticProjHyp m)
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
      (M : ℕ) (A : Fin M → (Fin k → ℝ) → ℝ),
      IsOpen Ux ∧ IsOpen Uy ∧ x₀ ∈ Ux ∧ y₀ ∈ Uy ∧
      Real.compactBox aX₁ bX₁ ⊆ Real.compactBox aX bX ∧
      Real.compactBox aY₁ bY₁ ⊆ Real.compactBox aY bY ∧
      Ux ∩ Real.compactBox aX bX ⊆ Real.compactBox aX₁ bX₁ ∧
      Uy ∩ Real.compactBox aY bY ⊆ Real.compactBox aY₁ bY₁ ∧
      (∀ α, AnalyticOnNhd ℝ (A α) (Real.compactBox aX₁ bX₁)) ∧
      (∀ x ∈ Real.compactBox aX₁ bX₁, (∀ α, A α x = 0) →
        ∀ y ∈ Real.compactBox aY₁ bY₁, F (x, y) = 0) ∧
      IsQFDefinableIn Real.anDivFamily
        {x : Fin k → ℝ | x ∈ Real.compactBox aX₁ bX₁ ∧
          (∃ α : Fin M, A α x ≠ 0) ∧
          ∃ y ∈ Real.compactBox aY₁ bY₁,
            F (x, y) = 0 ∧ (∀ i, f i (x, y) = 0) ∧ (∀ j, 0 < g j (x, y))} := by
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
  -- Choose slightly smaller radii `rX / 2`, `rY / 2` so `Y₁` sits inside an OPEN CONVEX box `UY`.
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
  -- Enumerate `I_D` by `Fin M`.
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
    rw [hEq]
    have hbij : ∑ α ∈ I_D, a α x * Pbase α (x, y) =
        ∑ ν : Fin I_D.card, A ν x * Pbase (eI ν).val (x, y) := by
      rw [← Finset.sum_attach I_D fun α ↦ a α x * Pbase α (x, y)]
      exact Fintype.sum_equiv eI.symm
        (fun α : I_D ↦ a α.val x * Pbase α.val (x, y))
        (fun ν : Fin I_D.card ↦ A ν x * Pbase (eI ν).val (x, y))
        (fun α ↦ by simp [A])
    exact hbij
  refine ⟨Set.pi Set.univ fun i ↦ Set.Ioo (aWx' i) (bWx' i),
    Set.pi Set.univ fun i ↦ Set.Ioo (aWy' i) (bWy' i),
    aX₁, bX₁, aY₁, bY₁, I_D.card, A,
    isOpen_wOpenBox aWx' bWx', isOpen_wOpenBox aWy' bWy',
    mem_openBox_radius x₀ hrX', mem_openBox_radius y₀ hrY',
    fun x hx ↦ (hX₁_eq.symm.subset hx).1, fun y hy ↦ (hY₁_eq.symm.subset hy).1,
    fun x hx ↦ hX₁_eq.subset ⟨hx.2, openBox_subset_compactBox aWx' bWx' hx.1⟩,
    fun y hy ↦ hY₁_eq.subset ⟨hy.2, openBox_subset_compactBox aWy' bWy' hy.1⟩,
    hA_an, ?_, ?_⟩
  · intro x hx hA0 y hy
    rw [hF_fac_on x hx y hy]
    exact Finset.sum_eq_zero fun ν _ ↦ by simp [hA0 ν]
  -- For each `ν₀ : Fin I_D.card`, handle the branch where `|A ν₀ x|` is maximal and `≠ 0`.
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
  -- Get term functions `TA ν` agreeing with `A ν` on `X₁`.
  choose TA hTA_term hTA_eq using fun ν ↦
    IsTermFun.exists_eqOn_compactBox_of_analyticOnNhd (hA_an ν)
  have hbranch : ∀ ν₀ : Fin I_D.card,
      IsQFDefinableIn Real.anDivFamily
        {x : Fin k → ℝ |
          x ∈ X₁ ∧ A ν₀ x ≠ 0 ∧ (∀ ν, |A ν x| ≤ |A ν₀ x|) ∧
          ∃ y ∈ Y₁,
            F (x, y) = 0 ∧ (∀ i, f i (x, y) = 0) ∧ (∀ j, 0 < g j (x, y))} := by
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
    -- Define `H((x, b), y) := Pbase(eI ν₀)(x, y) + ∑_{ν ≠ ν₀} b_ν Pbase(eI ν)(x, y)`.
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
      -- Translate back to `(Fin (m + 1) → ℕ) → ℝ` and contradict `hnz_y₀`.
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
      have hb_nz : ∃ α₀ ∈ I_D, bfun α₀ ≠ 0 :=
        ⟨(eI ν₀).val, (eI ν₀).property, by simp [bfun]⟩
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
    -- Lift `f` and `g` to `XB ×ˢ Y₁`.
    let fB : Fin p → (Fin (k + I_D.card) → ℝ) × (Fin (m + 1) → ℝ) → ℝ :=
      fun i pt ↦ f i (pt.1 ∘ Fin.castAdd I_D.card, pt.2)
    let gB : Fin q → (Fin (k + I_D.card) → ℝ) × (Fin (m + 1) → ℝ) → ℝ :=
      fun j pt ↦ g j (pt.1 ∘ Fin.castAdd I_D.card, pt.2)
    have hfB_an : ∀ i, AnalyticOnNhd ℝ (fB i) (XB ×ˢ Y₁) := by
      rintro i ⟨z, y⟩ ⟨hz, hy⟩
      have hzx : z ∘ Fin.castAdd I_D.card ∈ X := (hX₁_eq.symm.subset ((hXB_mem z).mp hz).1).1
      have hyY : y ∈ Y := (hY₁_eq.symm.subset hy).1
      exact (hf i _ ⟨hzx, hyY⟩).comp (hproj_an z y)
    have hgB_an : ∀ j, AnalyticOnNhd ℝ (gB j) (XB ×ˢ Y₁) := by
      rintro j ⟨z, y⟩ ⟨hz, hy⟩
      have hzx : z ∘ Fin.castAdd I_D.card ∈ X := (hX₁_eq.symm.subset ((hXB_mem z).mp hz).1).1
      have hyY : y ∈ Y := (hY₁_eq.symm.subset hy).1
      exact (hg j _ ⟨hzx, hyY⟩).comp (hproj_an z y)
    have hProjB := basicAnalyticProj_of_fiber_not_eventuallyEq_zero ih hH_an hfB_an hgB_an hH_nz
    -- Substitute `b_ν = wResDivFun (TA ν x, TA ν₀ x)`.
    let mapTerm : Fin (k + I_D.card) → (Fin k → ℝ) → ℝ :=
      Fin.addCases (fun i x ↦ x i)
        (fun ν x ↦ Real.wResDivFun ![TA ν x, TA ν₀ x])
    have hmapTerm : ∀ u, IsTermFun Real.anDivFamily (mapTerm u) := by
      intro u
      refine Fin.addCases (fun i ↦ ?_) (fun ν ↦ ?_) u
      · simpa [mapTerm] using IsTermFun.proj i
      · simp only [mapTerm, Fin.addCases_right]
        refine IsTermFun.apply Real.wResDivFun Real.restrictedDivFun_mem_anDivFamily
          (fun idx x ↦ (![TA ν x, TA ν₀ x] : Fin 2 → ℝ) idx) (fun idx ↦ ?_)
        fin_cases idx
        · exact ((hTA_term ν).mono Real.restrictedAnalyticFamily_subset_anDivFamily).of_eq
            (by ext; rfl)
        · exact ((hTA_term ν₀).mono Real.restrictedAnalyticFamily_subset_anDivFamily).of_eq
            (by ext; rfl)
    let Rν₀ : Set (Fin k → ℝ) :=
      X₁ ∩ {x | TA ν₀ x ≠ 0} ∩
        ⋂ ν : Fin I_D.card, {x | (TA ν x) ^ 2 ≤ (TA ν₀ x) ^ 2}
    have hRν₀ : IsQFDefinableIn Real.anDivFamily Rν₀ := by
      refine ((IsQFDefinableIn.compactBox aX₁ bX₁).inter
        (IsQFDefinableIn.neLocus
          ((hTA_term ν₀).mono Real.restrictedAnalyticFamily_subset_anDivFamily)
          IsTermFun.zero)).inter
        (IsQFDefinableIn.iInter _ fun ν ↦
          IsQFDefinableIn.sublevel
            (((hTA_term ν).mono Real.restrictedAnalyticFamily_subset_anDivFamily).pow 2)
            (((hTA_term ν₀).mono Real.restrictedAnalyticFamily_subset_anDivFamily).pow 2))
    refine (hRν₀.inter (hProjB.comp mapTerm hmapTerm)).of_eq ?_
    ext x
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Rν₀, Set.mem_iInter]
    constructor
    · rintro ⟨⟨⟨hx₁, hTA0⟩, hsq⟩, ⟨_, y, hy₁, hH0, hf0, hg0⟩⟩
      have hA0 : A ν₀ x ≠ 0 := (hTA_eq ν₀ hx₁) ▸ hTA0
      have hle : ∀ ν, |A ν x| ≤ |A ν₀ x| := fun ν ↦ by
        have h1 : (A ν x) ^ 2 ≤ (A ν₀ x) ^ 2 := by
          rw [← hTA_eq ν hx₁, ← hTA_eq ν₀ hx₁]; exact hsq ν
        exact sq_le_sq.mp h1
      have hleft : (fun u ↦ mapTerm u x) ∘ Fin.castAdd I_D.card = x := by
        ext i; simp [mapTerm]
      have hF_eq_H : F (x, y) = A ν₀ x * H (fun u ↦ mapTerm u x, y) := by
        rw [hF_fac_on x hx₁ y hy₁]
        dsimp only [H]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun ν _ ↦ ?_
        rw [hleft]
        by_cases hν : ν = ν₀
        · subst hν; simp
        · simp only [hν, ↓reduceIte, mapTerm, Fin.addCases_right]
          have hdiv : Real.wResDivFun ![TA ν x, TA ν₀ x] = A ν x / A ν₀ x := by
            rw [hTA_eq ν hx₁, hTA_eq ν₀ hx₁]
            exact Real.restrictedDivFun_of_le_ne (hle ν) hA0
          rw [hdiv]
          field_simp [hA0]
      refine ⟨hx₁, hA0, hle, y, hy₁, ?_, ?_, ?_⟩
      · rw [hF_eq_H, hH0, mul_zero]
      · intro i; simpa [fB, hleft] using hf0 i
      · intro j; simpa [gB, hleft] using hg0 j
    · rintro ⟨hx₁, hA0, hle, y, hy₁, hF0, hf0, hg0⟩
      have hTA0 : TA ν₀ x ≠ 0 := (hTA_eq ν₀ hx₁).symm ▸ hA0
      have hsq : ∀ ν, (TA ν x) ^ 2 ≤ (TA ν₀ x) ^ 2 := fun ν ↦ by
        rw [hTA_eq ν hx₁, hTA_eq ν₀ hx₁]; exact sq_le_sq.mpr (hle ν)
      have hleft : (fun u ↦ mapTerm u x) ∘ Fin.castAdd I_D.card = x := by
        ext i; simp [mapTerm]
      have hmap_XB : (fun u ↦ mapTerm u x) ∈ XB := by
        rw [hXB_mem]
        refine ⟨by simpa [hleft] using hx₁, Real.mem_unitCube_iff.mpr fun ν ↦ ?_⟩
        simp only [Function.comp_apply, mapTerm, Fin.addCases_right]
        rw [hTA_eq ν hx₁, hTA_eq ν₀ hx₁, Real.restrictedDivFun_of_le_ne (hle ν) hA0]
        have habs : |A ν x / A ν₀ x| ≤ 1 := by
          rw [abs_div, div_le_one (abs_pos.mpr hA0)]; exact hle ν
        exact abs_le.mp habs
      have hF_eq_H : F (x, y) = A ν₀ x * H (fun u ↦ mapTerm u x, y) := by
        rw [hF_fac_on x hx₁ y hy₁]
        dsimp only [H]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun ν _ ↦ ?_
        rw [hleft]
        by_cases hν : ν = ν₀
        · subst hν; simp
        · simp only [hν, ↓reduceIte, mapTerm, Fin.addCases_right]
          have hdiv : Real.wResDivFun ![TA ν x, TA ν₀ x] = A ν x / A ν₀ x := by
            rw [hTA_eq ν hx₁, hTA_eq ν₀ hx₁]
            exact Real.restrictedDivFun_of_le_ne (hle ν) hA0
          rw [hdiv]
          field_simp [hA0]
      have hH0 : H (fun u ↦ mapTerm u x, y) = 0 :=
        (mul_eq_zero.mp (hF_eq_H.symm.trans hF0)).resolve_left hA0
      refine ⟨⟨⟨hx₁, hTA0⟩, hsq⟩, hmap_XB, y, hy₁, hH0, ?_, ?_⟩
      · intro i; simpa [fB, hleft] using hf0 i
      · intro j; simpa [gB, hleft] using hg0 j
  -- Combine all branches `ν₀ : Fin I_D.card` by taking their finite union.
  have hUnion_eq :
      {x : Fin k → ℝ | x ∈ X₁ ∧ (∃ ν : Fin I_D.card, A ν x ≠ 0) ∧
        ∃ y ∈ Y₁, F (x, y) = 0 ∧ (∀ i, f i (x, y) = 0) ∧ (∀ j, 0 < g j (x, y))} =
      ⋃ ν₀ : Fin I_D.card,
        {x : Fin k → ℝ |
          x ∈ X₁ ∧ A ν₀ x ≠ 0 ∧ (∀ ν, |A ν x| ≤ |A ν₀ x|) ∧
          ∃ y ∈ Y₁,
            F (x, y) = 0 ∧ (∀ i, f i (x, y) = 0) ∧ (∀ j, 0 < g j (x, y))} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
    constructor
    · rintro ⟨hx₁, ⟨ν₁, hν₁⟩, hy⟩
      obtain ⟨ν₀, _, hmax⟩ := Finset.exists_max_image Finset.univ (fun ν ↦ |A ν x|)
        ⟨ν₁, Finset.mem_univ ν₁⟩
      have hAν₀ : A ν₀ x ≠ 0 := by
        intro h0
        have hle := hmax ν₁ (Finset.mem_univ ν₁)
        rw [h0, abs_zero] at hle
        exact hν₁ (abs_eq_zero.mp (le_antisymm hle (abs_nonneg _)))
      exact ⟨ν₀, hx₁, hAν₀, fun ν ↦ hmax ν (Finset.mem_univ ν), hy⟩
    · rintro ⟨ν₀, hx₁, hAν₀, _, hy⟩
      exact ⟨hx₁, ⟨ν₀, hAν₀⟩, hy⟩
  rw [hUnion_eq]
  exact IsQFDefinableIn.iUnion _ hbranch

/-- Projecting a face `{y ∈ compactBox aY bY | y r = c}` reduces immediately to fiber dimension
`m`. -/
private lemma basicAnalyticProj_face {m k p q : ℕ}
    (ih : BasicAnalyticProjHyp m)
    {aX bX : Fin k → ℝ} {aY bY : Fin (m + 1) → ℝ}
    {f : Fin p → (Fin k → ℝ) × (Fin (m + 1) → ℝ) → ℝ}
    {g : Fin q → (Fin k → ℝ) × (Fin (m + 1) → ℝ) → ℝ}
    (hf : ∀ i, AnalyticOnNhd ℝ (f i) (Real.compactBox aX bX ×ˢ Real.compactBox aY bY))
    (hg : ∀ j, AnalyticOnNhd ℝ (g j) (Real.compactBox aX bX ×ˢ Real.compactBox aY bY))
    (r : Fin (m + 1)) (c : ℝ) :
    IsQFDefinableIn Real.anDivFamily
      {x : Fin k → ℝ | x ∈ Real.compactBox aX bX ∧
        ∃ y ∈ Real.compactBox aY bY, y r = c ∧
          (∀ i, f i (x, y) = 0) ∧ (∀ j, 0 < g j (x, y))} := by
  by_cases hc : aY r ≤ c ∧ c ≤ bY r
  · let aY' : Fin m → ℝ := fun i ↦ aY (r.succAbove i)
    let bY' : Fin m → ℝ := fun i ↦ bY (r.succAbove i)
    let ins : (Fin m → ℝ) → (Fin (m + 1) → ℝ) := r.insertNth (α := fun _ ↦ ℝ) c
    have hins_maps : Set.MapsTo ins (Real.compactBox aY' bY') (Real.compactBox aY bY) := by
      intro u hu
      rw [Real.mem_compactBox_iff]
      intro i
      by_cases hi : i = r
      · subst hi; simpa [ins] using hc
      · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hi
        simpa [ins, aY', bY'] using (Real.mem_compactBox_iff.mp hu) j
    have hins_snd : ∀ (x : Fin k → ℝ) (u : Fin m → ℝ),
        AnalyticAt ℝ
          (fun pt : (Fin k → ℝ) × (Fin m → ℝ) ↦ ins pt.2) (x, u) := fun x u ↦
      analyticAt_pi_iff.mpr fun i ↦ by
        by_cases hi : i = r
        · subst hi; simpa [ins] using analyticAt_const
        · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hi
          convert ((ContinuousLinearMap.proj (R := ℝ) j).comp
            (ContinuousLinearMap.snd ℝ (Fin k → ℝ) (Fin m → ℝ))).analyticAt (x, u) using 1
          ext pt; simp
    let f' : Fin p → (Fin k → ℝ) × (Fin m → ℝ) → ℝ :=
      fun i pt ↦ f i (pt.1, ins pt.2)
    let g' : Fin q → (Fin k → ℝ) × (Fin m → ℝ) → ℝ :=
      fun j pt ↦ g j (pt.1, ins pt.2)
    have hf' : ∀ i, AnalyticOnNhd ℝ (f' i)
        (Real.compactBox aX bX ×ˢ Real.compactBox aY' bY') := fun i ⟨x, u⟩ ⟨hx, hu⟩ ↦
      (hf i (x, ins u) ⟨hx, hins_maps hu⟩).comp
        (f := fun pt : (Fin k → ℝ) × (Fin m → ℝ) ↦ (pt.1, ins pt.2))
        (analyticAt_fst.prod (hins_snd x u))
    have hg' : ∀ j, AnalyticOnNhd ℝ (g' j)
        (Real.compactBox aX bX ×ˢ Real.compactBox aY' bY') := fun j ⟨x, u⟩ ⟨hx, hu⟩ ↦
      (hg j (x, ins u) ⟨hx, hins_maps hu⟩).comp
        (f := fun pt : (Fin k → ℝ) × (Fin m → ℝ) ↦ (pt.1, ins pt.2))
        (analyticAt_fst.prod (hins_snd x u))
    refine (ih k p q aX bX aY' bY' f' g' hf' hg').of_eq ?_
    ext x
    simp only [Set.mem_ofPred_eq]
    refine and_congr_right fun _ ↦ ?_
    constructor
    · rintro ⟨u, hu, hfu, hgu⟩
      exact ⟨ins u, hins_maps hu, by simp [ins], hfu, hgu⟩
    · rintro ⟨y, hy, hyr, hfy, hgy⟩
      refine ⟨r.removeNth y, ?_, ?_, ?_⟩
      · rw [Real.mem_compactBox_iff]
        intro j
        simpa [aY', bY', Fin.removeNth] using (Real.mem_compactBox_iff.mp hy) (r.succAbove j)
      · have hyeq : ins (r.removeNth y) = y := by
          dsimp only [ins]; rw [← hyr, Fin.insertNth_self_removeNth]
        simpa [f', hyeq] using hfy
      · have hyeq : ins (r.removeNth y) = y := by
          dsimp only [ins]; rw [← hyr, Fin.insertNth_self_removeNth]
        simpa [g', hyeq] using hgy
  · refine IsQFDefinableIn.empty.of_eq ?_
    ext x
    simp only [Set.mem_empty_iff_false, Set.mem_ofPred_eq, false_iff, not_and, not_exists]
    intro _ y hy hyr
    exact (hc (hyr ▸ (Real.mem_compactBox_iff.mp hy) r)).elim

/-- **Step `p = 0`**: assuming `BasicAnalyticProjHyp m`, the projection of a pure strict
inequality system `∀ j, 0 < g_j(x, y)` over a box `Y` of dimension `m + 1` is QF-definable in
`Real.anDivFamily`. -/
private lemma basicAnalyticProj_step_zero_eq {m k q : ℕ}
    (ih : BasicAnalyticProjHyp m)
    {aX bX : Fin k → ℝ} {aY bY : Fin (m + 1) → ℝ}
    {g : Fin q → (Fin k → ℝ) × (Fin (m + 1) → ℝ) → ℝ}
    (hg : ∀ j, AnalyticOnNhd ℝ (g j) (Real.compactBox aX bX ×ˢ Real.compactBox aY bY)) :
    IsQFDefinableIn Real.anDivFamily
      {x : Fin k → ℝ | x ∈ Real.compactBox aX bX ∧
        ∃ y ∈ Real.compactBox aY bY, ∀ j : Fin q, 0 < g j (x, y)} := by
  let X := Real.compactBox aX bX
  let Y := Real.compactBox aY bY
  let G : (Fin k → ℝ) × (Fin (m + 1) → ℝ) → ℝ := fun pt ↦ ∏ j : Fin q, g j pt
  have hG_an : AnalyticOnNhd ℝ G (X ×ˢ Y) := fun pt hpt ↦
    Finset.analyticAt_fun_prod Finset.univ fun j _ ↦ hg j pt hpt
  let v0 : (Fin k → ℝ) × (Fin (m + 1) → ℝ) := (0, Pi.single (0 : Fin (m + 1)) (1 : ℝ))
  let F : (Fin k → ℝ) × (Fin (m + 1) → ℝ) → ℝ := fun pt ↦ fderiv ℝ G pt v0
  have hF_an : AnalyticOnNhd ℝ F (X ×ˢ Y) := fun pt hpt ↦
    ((ContinuousLinearMap.apply ℝ ℝ v0).analyticAt _).comp (hG_an pt hpt).fderiv
  have hderiv_G : ∀ (x : Fin k → ℝ) (y : Fin (m + 1) → ℝ) (t : ℝ),
      (x, Function.update y 0 t) ∈ X ×ˢ Y →
      HasDerivAt (fun s : ℝ ↦ G (x, Function.update y 0 s))
        (F (x, Function.update y 0 t)) t := by
    intro x y t hmem
    have hupd : HasDerivAt (fun s : ℝ ↦ (x, Function.update y 0 s)) v0 t := by
      have heq : (fun s : ℝ ↦ (x, Function.update y 0 s)) =
          fun s : ℝ ↦ (x, Function.update y 0 0) + s • v0 := by
        ext s i
        · simp [v0]
        · by_cases hi : i = 0
          · subst hi; simp [v0]
          · simp [v0, Function.update_of_ne hi, Pi.single_eq_of_ne hi]
      rw [heq]
      simpa using ((hasDerivAt_id t).smul_const v0).const_add (x, Function.update y 0 0)
    exact (hG_an _ hmem).differentiableAt.hasFDerivAt.comp_hasDerivAt t hupd
  -- Cover compact `X ×ˢ Y` by local Noetherian boxes for `F` (with `p = 0`).
  let f0 : Fin 0 → (Fin k → ℝ) × (Fin (m + 1) → ℝ) → ℝ := Fin.elim0
  have hf0 : ∀ i : Fin 0, AnalyticOnNhd ℝ (f0 i) (X ×ˢ Y) := fun i ↦ Fin.elim0 i
  choose Ux Uy aX₁ bX₁ aY₁ bY₁ M A hUx hUy hxU hyU hX₁sub hY₁sub hUxsub hUysub
    hAan hAzero hQFnz using fun pt : X ×ˢ Y ↦
      exists_local_noetherian_proj ih hF_an hf0 hg pt.property.1 pt.property.2
  have hcomp : IsCompact (X ×ˢ Y) :=
    (isCompact_compactBox aX bX).prod (isCompact_compactBox aY bY)
  obtain ⟨Sfin, hSfin⟩ := hcomp.elim_finite_subcover
    (fun pt : X ×ˢ Y ↦ Ux pt ×ˢ Uy pt) (fun pt ↦ (hUx pt).prod (hUy pt))
    (fun p hp ↦ Set.mem_iUnion.mpr ⟨⟨p, hp⟩, ⟨hxU ⟨p, hp⟩, hyU ⟨p, hp⟩⟩⟩)
  -- Define boundary union, interior critical-point union, and constant-slice face union.
  let E_bdry : Set (Fin k → ℝ) :=
    ⋃ r : Fin (m + 1),
      ({x : Fin k → ℝ | x ∈ X ∧ ∃ y ∈ Y, y r = aY r ∧ ∀ j, 0 < g j (x, y)} ∪
       {x : Fin k → ℝ | x ∈ X ∧ ∃ y ∈ Y, y r = bY r ∧ ∀ j, 0 < g j (x, y)})
  let E_nz : Set (Fin k → ℝ) :=
    ⋃ pt ∈ Sfin,
      {x : Fin k → ℝ | x ∈ Real.compactBox (aX₁ pt) (bX₁ pt) ∧
        (∃ α : Fin (M pt), A pt α x ≠ 0) ∧
        ∃ y ∈ Real.compactBox (aY₁ pt) (bY₁ pt),
          F (x, y) = 0 ∧ (∀ i : Fin 0, f0 i (x, y) = 0) ∧ (∀ j, 0 < g j (x, y))}
  let E_face : Set (Fin k → ℝ) :=
    ⋃ pt ∈ Sfin,
      {x : Fin k → ℝ | x ∈ Real.compactBox (aX₁ pt) (bX₁ pt) ∧
        (∀ α : Fin (M pt), A pt α x = 0) ∧
        ∃ y ∈ Real.compactBox (aY₁ pt) (bY₁ pt),
          y 0 = aY₁ pt 0 ∧ ∀ j, 0 < g j (x, y)}
  have hE_bdry : IsQFDefinableIn Real.anDivFamily E_bdry :=
    IsQFDefinableIn.iUnion _ fun r ↦
      ((basicAnalyticProj_face ih hf0 hg r (aY r)).of_eq (by
        ext x; simp only [Set.mem_ofPred_eq]
        exact and_congr_right fun _ ↦ exists_congr fun _ ↦
          and_congr_right fun _ ↦ and_congr_right fun _ ↦
            ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨fun i ↦ Fin.elim0 i, h⟩⟩)).union
      ((basicAnalyticProj_face ih hf0 hg r (bY r)).of_eq (by
        ext x; simp only [Set.mem_ofPred_eq]
        exact and_congr_right fun _ ↦ exists_congr fun _ ↦
          and_congr_right fun _ ↦ and_congr_right fun _ ↦
            ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨fun i ↦ Fin.elim0 i, h⟩⟩))
  have hE_nz : IsQFDefinableIn Real.anDivFamily E_nz :=
    IsQFDefinableIn.biUnion Sfin _ fun pt _ ↦ hQFnz pt
  have hE_face : IsQFDefinableIn Real.anDivFamily E_face := by
    refine IsQFDefinableIn.biUnion Sfin _ fun pt _ ↦ ?_
    choose TA hTA_term hTA_eq using fun α ↦
      IsTermFun.exists_eqOn_compactBox_of_analyticOnNhd (hAan pt α)
    have hface_def : IsQFDefinableIn Real.anDivFamily
        {x : Fin k → ℝ | x ∈ Real.compactBox (aX₁ pt) (bX₁ pt) ∧
          ∃ y ∈ Real.compactBox (aY₁ pt) (bY₁ pt),
            y 0 = aY₁ pt 0 ∧ ∀ j, 0 < g j (x, y)} :=
      (basicAnalyticProj_face ih (f := f0) (fun i ↦ Fin.elim0 i)
        (fun j ↦ (hg j).mono (Set.prod_mono (hX₁sub pt) (hY₁sub pt))) 0 (aY₁ pt 0)).of_eq
        (by
          ext x; simp only [Set.mem_ofPred_eq]
          exact and_congr_right fun _ ↦ exists_congr fun _ ↦
            and_congr_right fun _ ↦ and_congr_right fun _ ↦
              ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨fun i ↦ Fin.elim0 i, h⟩⟩)
    have hzero_def : IsQFDefinableIn Real.anDivFamily
        (⋂ α : Fin (M pt), {x : Fin k → ℝ | TA α x = 0}) :=
      IsQFDefinableIn.iInter _ fun α ↦
        IsQFDefinableIn.eqLocus
          ((hTA_term α).mono Real.restrictedAnalyticFamily_subset_anDivFamily)
          IsTermFun.zero
    refine (hzero_def.inter hface_def).of_eq ?_
    ext x
    simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hTA0, hx₁, hy⟩
      exact ⟨hx₁, fun α ↦ (hTA_eq α hx₁).symm.trans (hTA0 α), hy⟩
    · rintro ⟨hx₁, hA0, hy⟩
      exact ⟨fun α ↦ (hTA_eq α hx₁).trans (hA0 α), hx₁, hy⟩
  refine ((hE_bdry.union hE_nz).union hE_face).of_eq ?_
  ext x
  simp only [Set.mem_union, Set.mem_ofPred_eq, E_bdry, E_nz, E_face, Set.mem_iUnion]
  constructor
  · rintro ((⟨r, ⟨hx, y, hy, _, hgy⟩ | ⟨hx, y, hy, _, hgy⟩⟩ |
        ⟨pt, _, hx₁, _, y, hy₁, _, _, hgy⟩) |
        ⟨pt, _, hx₁, _, y, hy₁, _, hgy⟩)
    · exact ⟨hx, y, hy, hgy⟩
    · exact ⟨hx, y, hy, hgy⟩
    · exact ⟨hX₁sub pt hx₁, y, hY₁sub pt hy₁, hgy⟩
    · exact ⟨hX₁sub pt hx₁, y, hY₁sub pt hy₁, hgy⟩
  · rintro ⟨hx, y₁, hy₁, hgy₁⟩
    let K : Set (Fin (m + 1) → ℝ) := {y ∈ Y | ∀ j : Fin q, 0 ≤ g j (x, y)}
    have hK_closed : IsClosed K := by
      have hY_cl : IsClosed Y := (isCompact_compactBox aY bY).isClosed
      by_cases hq0 : q = 0
      · subst hq0
        have hKY : K = Y := by ext y; simp [K]
        exact hKY ▸ hY_cl
      · have hcont_g : ∀ j : Fin q, ContinuousOn (fun y ↦ g j (x, y)) Y := fun j y hy ↦
          ((hg j (x, y) ⟨hx, hy⟩).comp (analyticAt_const.prod analyticAt_id)).continuousAt
            |>.continuousWithinAt
        have heq : K = ⋂ j : Fin q, (Y ∩ (fun y ↦ g j (x, y)) ⁻¹' Set.Ici 0) := by
          ext y
          simp only [K, Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_inter_iff,
            Set.mem_preimage, Set.mem_Ici]
          let j0 : Fin q := ⟨0, Nat.pos_of_ne_zero hq0⟩
          exact ⟨fun ⟨hy, h⟩ j ↦ ⟨hy, h j⟩,
            fun h ↦ ⟨(h j0).1, fun j ↦ (h j).2⟩⟩
        rw [heq]
        refine isClosed_iInter fun j ↦ ?_
        exact (hcont_g j).preimage_isClosed_of_isClosed hY_cl isClosed_Ici
    have hK_comp : IsCompact K :=
      (isCompact_compactBox aY bY).of_isClosed_subset hK_closed fun _ hy ↦ hy.1
    have hy₁K : y₁ ∈ K := ⟨hy₁, fun j ↦ (hgy₁ j).le⟩
    have hG_cont : ContinuousOn (fun y ↦ G (x, y)) K := fun y hy ↦
      ((hG_an (x, y) ⟨hx, hy.1⟩).comp (analyticAt_const.prod analyticAt_id)).continuousAt
        |>.continuousWithinAt
    obtain ⟨y', hy'K, hy'max⟩ := hK_comp.exists_isMaxOn ⟨y₁, hy₁K⟩ hG_cont
    have hG_pos : 0 < G (x, y') :=
      lt_of_lt_of_le (Finset.prod_pos fun j _ ↦ hgy₁ j) (hy'max hy₁K)
    have hgy'_pos : ∀ j : Fin q, 0 < g j (x, y') := fun j ↦ by
      refine lt_of_le_of_ne (hy'K.2 j) fun h0 ↦ ?_
      have hG0 : G (x, y') = 0 := Finset.prod_eq_zero (Finset.mem_univ j) h0.symm
      linarith
    by_cases hbdry : ∃ r : Fin (m + 1), y' r = aY r ∨ y' r = bY r
    · rcases hbdry with ⟨r, hr | hr⟩
      · exact Or.inl (Or.inl ⟨r, Or.inl ⟨hx, y', hy'K.1, hr, hgy'_pos⟩⟩)
      · exact Or.inl (Or.inl ⟨r, Or.inr ⟨hx, y', hy'K.1, hr, hgy'_pos⟩⟩)
    · push Not at hbdry
      have hy'_int : ∀ r : Fin (m + 1), aY r < y' r ∧ y' r < bY r := fun r ↦
        ⟨lt_of_le_of_ne ((Real.mem_compactBox_iff.mp hy'K.1) r).1 (hbdry r).1.symm,
         lt_of_le_of_ne ((Real.mem_compactBox_iff.mp hy'K.1) r).2 (hbdry r).2⟩
      -- `y'` is an interior point of `K`, so `t ↦ G(x, update y' 0 t)` has a local max at `y' 0`.
      have hK_nhds : K ∈ 𝓝 y' := by
        have hY_nhds : Y ∈ 𝓝 y' :=
          Filter.mem_of_superset
            ((isOpen_wOpenBox aY bY).mem_nhds fun r _ ↦ hy'_int r)
            (openBox_subset_compactBox aY bY)
        have hg_nhds : ∀ᶠ y in 𝓝 y', ∀ j : Fin q, 0 < g j (x, y) :=
          eventually_all.mpr fun j ↦
            Filter.Tendsto.eventually
              ((hg j (x, y') ⟨hx, hy'K.1⟩).comp
                (analyticAt_const.prod analyticAt_id)).continuousAt
              (Ioi_mem_nhds (hgy'_pos j))
        filter_upwards [hY_nhds, hg_nhds] with y hyY hgy
        exact ⟨hyY, fun j ↦ (hgy j).le⟩
      have hlocmax : IsLocalMax (fun t : ℝ ↦ G (x, Function.update y' 0 t)) (y' 0) := by
        have hcont_upd : ContinuousAt (fun t : ℝ ↦ Function.update y' 0 t) (y' 0) := by
          have heq : (fun t : ℝ ↦ Function.update y' 0 t) =
              fun t : ℝ ↦
                Function.update y' 0 0 + t • Pi.single (0 : Fin (m + 1)) (1 : ℝ) := by
            ext t i
            by_cases hi : i = 0
            · subst hi; simp
            · simp [Function.update_of_ne hi, Pi.single_eq_of_ne hi]
          rw [heq]; fun_prop
        have hmem_nhds : ∀ᶠ t in 𝓝 (y' 0), Function.update y' 0 t ∈ K := by
          have h0 : Function.update y' 0 (y' 0) = y' := Function.update_eq_self 0 y'
          exact hcont_upd.preimage_mem_nhds (h0.symm ▸ hK_nhds)
        filter_upwards [hmem_nhds] with t ht
        simpa [Function.update_eq_self] using hy'max ht
      have hF_zero : F (x, y') = 0 := by
        have hd0 := hderiv_G x y' (y' 0) (by simpa [Function.update_eq_self] using ⟨hx, hy'K.1⟩)
        have hEq0 : Function.update y' 0 (y' 0) = y' := Function.update_eq_self 0 y'
        rw [hEq0] at hd0
        rw [← hd0.deriv, hlocmax.deriv_eq_zero]
      have hcov := hSfin (show (x, y') ∈ X ×ˢ Y from ⟨hx, hy'K.1⟩)
      simp only [Set.mem_iUnion] at hcov
      rcases hcov with ⟨pt, hptS, hxyU⟩
      have hx₁ : x ∈ Real.compactBox (aX₁ pt) (bX₁ pt) := hUxsub pt ⟨hxyU.1, hx⟩
      have hy₁' : y' ∈ Real.compactBox (aY₁ pt) (bY₁ pt) := hUysub pt ⟨hxyU.2, hy'K.1⟩
      by_cases hAnz : ∃ α : Fin (M pt), A pt α x ≠ 0
      · exact Or.inl (Or.inr ⟨pt, hptS, hx₁, hAnz, y', hy₁', hF_zero,
          fun i ↦ Fin.elim0 i, hgy'_pos⟩)
      · push Not at hAnz
        -- `F(x, ·) ≡ 0` on `Y₁ pt`, so `G(x, update y' 0 ·)` is constant on `[a0, y' 0]`.
        let a0 := aY₁ pt 0
        have ha0_le : a0 ≤ y' 0 := ((Real.mem_compactBox_iff.mp hy₁') 0).1
        have hseg_mem : ∀ t ∈ Set.Icc a0 (y' 0),
            Function.update y' 0 t ∈ Real.compactBox (aY₁ pt) (bY₁ pt) := by
          intro t ht
          rw [Real.mem_compactBox_iff]
          intro r
          by_cases hr : r = 0
          · subst hr
            simp only [Function.update_self]
            exact ⟨ht.1, ht.2.trans ((Real.mem_compactBox_iff.mp hy₁') 0).2⟩
          · rw [Function.update_of_ne hr]
            exact (Real.mem_compactBox_iff.mp hy₁') r
        have hG_const : ∀ t ∈ Set.Icc a0 (y' 0),
            G (x, Function.update y' 0 t) = G (x, y') := by
          intro t ht
          rcases eq_or_lt_of_le ht.2 with rfl | hlt
          · simp [Function.update_eq_self]
          · have hcont_seg : ContinuousOn (fun s ↦ G (x, Function.update y' 0 s))
                (Set.Icc t (y' 0)) := fun s hs ↦
              (hderiv_G x y' s
                ⟨hx, hY₁sub pt (hseg_mem s ⟨ht.1.trans hs.1, hs.2⟩)⟩).continuousAt
                |>.continuousWithinAt
            have hdiff_seg : DifferentiableOn ℝ (fun s ↦ G (x, Function.update y' 0 s))
                (Set.Ioo t (y' 0)) := fun s hs ↦
              (hderiv_G x y' s
                ⟨hx, hY₁sub pt
                  (hseg_mem s ⟨ht.1.trans hs.1.le, hs.2.le⟩)⟩).differentiableAt
                |>.differentiableWithinAt
            obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope _ hlt hcont_seg hdiff_seg
            have hmem_c := hseg_mem c ⟨ht.1.trans hc.1.le, hc.2.le⟩
            have hderiv_c : deriv (fun s ↦ G (x, Function.update y' 0 s)) c = 0 := by
              rw [(hderiv_G x y' c ⟨hx, hY₁sub pt hmem_c⟩).deriv]
              exact hAzero pt x hx₁ hAnz _ hmem_c
            rw [hderiv_c] at hslope
            have hnum : G (x, Function.update y' 0 (y' 0)) -
                G (x, Function.update y' 0 t) = 0 :=
              (div_eq_zero_iff.mp hslope.symm).resolve_right (sub_ne_zero.mpr hlt.ne')
            rw [Function.update_eq_self] at hnum
            linarith
        -- By IVT, every `g j (x, update y' 0 a0) > 0`.
        have hga0_pos : ∀ j : Fin q, 0 < g j (x, Function.update y' 0 a0) := by
          intro j
          by_contra hle
          push Not at hle
          have hcont_gj : ContinuousOn (fun s ↦ g j (x, Function.update y' 0 s))
              (Set.Icc a0 (y' 0)) := fun s hs ↦ by
            have hmem := hY₁sub pt (hseg_mem s hs)
            have hupd_c : ContinuousAt (fun r : ℝ ↦ (x, Function.update y' 0 r)) s := by
              have heq : (fun r : ℝ ↦ (x, Function.update y' 0 r)) =
                  fun r : ℝ ↦ (x, Function.update y' 0 0) + r • v0 := by
                ext r i
                · simp [v0]
                · by_cases hi : i = 0
                  · subst hi; simp [v0]
                  · simp [v0, Function.update_of_ne hi, Pi.single_eq_of_ne hi]
              rw [heq]; fun_prop
            exact ((hg j _ ⟨hx, hmem⟩).continuousAt.comp hupd_c).continuousWithinAt
          have h0_mem : (0 : ℝ) ∈ Set.Icc (g j (x, Function.update y' 0 a0))
              (g j (x, Function.update y' 0 (y' 0))) := by
            rw [Function.update_eq_self]; exact ⟨hle, (hgy'_pos j).le⟩
          obtain ⟨t₀, ht₀, hgt₀⟩ := intermediate_value_Icc ha0_le hcont_gj h0_mem
          have hG0 : G (x, Function.update y' 0 t₀) = 0 :=
            Finset.prod_eq_zero (Finset.mem_univ j) hgt₀
          linarith [hG_const t₀ ht₀]
        refine Or.inr ⟨pt, hptS, hx₁, hAnz, Function.update y' 0 a0,
          hseg_mem a0 ⟨le_rfl, ha0_le⟩, Function.update_self 0 a0 y', hga0_pos⟩

/-- **Gabrielov–Denef–van den Dries Analytic Projection Theorem**: for every `m, k, p, q : ℕ`,
pair of compact boxes `X ⊆ ℝ^k`, `Y ⊆ ℝ^m`, and finite families of functions `f_i, g_j`
real-analytic on `X ×ˢ Y`, the projection
`{x ∈ X | ∃ y ∈ Y, (∀ i, f_i(x, y) = 0) ∧ (∀ j, 0 < g_j(x, y))}`
is quantifier-free definable in `Real.anDivFamily`. -/
private theorem isQFDefinableIn_proj_basicAnalytic : ∀ (m : ℕ), BasicAnalyticProjHyp m
  | 0 => basicAnalyticProj_zero
  | m + 1 => by
    have ih := isQFDefinableIn_proj_basicAnalytic m
    intro k p q aX bX aY bY f g hf hg
    let X := Real.compactBox aX bX
    let Y := Real.compactBox aY bY
    let F : (Fin k → ℝ) × (Fin (m + 1) → ℝ) → ℝ :=
      fun pt ↦ ∑ i : Fin p, (f i pt) ^ 2
    have hF_an : AnalyticOnNhd ℝ F (X ×ˢ Y) := fun pt hpt ↦
      Finset.analyticAt_fun_sum Finset.univ fun i _ ↦ (hf i pt hpt).pow 2
    have hF_iff : ∀ x y, F (x, y) = 0 ↔ ∀ i : Fin p, f i (x, y) = 0 := fun x y ↦ by
      dsimp only [F]
      rw [Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ sq_nonneg _)]
      simp
    let f0 : Fin 0 → (Fin k → ℝ) × (Fin (m + 1) → ℝ) → ℝ := Fin.elim0
    have hf0 : ∀ i : Fin 0, AnalyticOnNhd ℝ (f0 i) (X ×ˢ Y) := fun i ↦ Fin.elim0 i
    choose Ux Uy aX₁ bX₁ aY₁ bY₁ M A hUx hUy hxU hyU hX₁sub hY₁sub hUxsub hUysub
      hAan hAzero hQFnz using fun pt : X ×ˢ Y ↦
        exists_local_noetherian_proj ih hF_an hf0 hg pt.property.1 pt.property.2
    have hcomp : IsCompact (X ×ˢ Y) :=
      (isCompact_compactBox aX bX).prod (isCompact_compactBox aY bY)
    obtain ⟨Sfin, hSfin⟩ := hcomp.elim_finite_subcover
      (fun pt : X ×ˢ Y ↦ Ux pt ×ˢ Uy pt) (fun pt ↦ (hUx pt).prod (hUy pt))
      (fun p hp ↦ Set.mem_iUnion.mpr ⟨⟨p, hp⟩, ⟨hxU ⟨p, hp⟩, hyU ⟨p, hp⟩⟩⟩)
    let E_nz : Set (Fin k → ℝ) :=
      ⋃ pt ∈ Sfin,
        {x : Fin k → ℝ | x ∈ Real.compactBox (aX₁ pt) (bX₁ pt) ∧
          (∃ α : Fin (M pt), A pt α x ≠ 0) ∧
          ∃ y ∈ Real.compactBox (aY₁ pt) (bY₁ pt),
            F (x, y) = 0 ∧ (∀ i : Fin 0, f0 i (x, y) = 0) ∧ (∀ j, 0 < g j (x, y))}
    let E_zero : Set (Fin k → ℝ) :=
      ⋃ pt ∈ Sfin,
        {x : Fin k → ℝ | x ∈ Real.compactBox (aX₁ pt) (bX₁ pt) ∧
          (∀ α : Fin (M pt), A pt α x = 0) ∧
          ∃ y ∈ Real.compactBox (aY₁ pt) (bY₁ pt), ∀ j, 0 < g j (x, y)}
    have hE_nz : IsQFDefinableIn Real.anDivFamily E_nz :=
      IsQFDefinableIn.biUnion Sfin _ fun pt _ ↦ hQFnz pt
    have hE_zero : IsQFDefinableIn Real.anDivFamily E_zero := by
      refine IsQFDefinableIn.biUnion Sfin _ fun pt _ ↦ ?_
      choose TA hTA_term hTA_eq using fun α ↦
        IsTermFun.exists_eqOn_compactBox_of_analyticOnNhd (hAan pt α)
      have hpos_def := basicAnalyticProj_step_zero_eq ih
        (fun j ↦ (hg j).mono (Set.prod_mono (hX₁sub pt) (hY₁sub pt)))
      have hzero_def : IsQFDefinableIn Real.anDivFamily
          (⋂ α : Fin (M pt), {x : Fin k → ℝ | TA α x = 0}) :=
        IsQFDefinableIn.iInter _ fun α ↦
          IsQFDefinableIn.eqLocus
            ((hTA_term α).mono Real.restrictedAnalyticFamily_subset_anDivFamily)
            IsTermFun.zero
      refine (hzero_def.inter hpos_def).of_eq ?_
      ext x
      simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨hTA0, hx₁, hy⟩
        exact ⟨hx₁, fun α ↦ (hTA_eq α hx₁).symm.trans (hTA0 α), hy⟩
      · rintro ⟨hx₁, hA0, hy⟩
        exact ⟨fun α ↦ (hTA_eq α hx₁).trans (hA0 α), hx₁, hy⟩
    refine (hE_nz.union hE_zero).of_eq ?_
    ext x
    simp only [Set.mem_union, Set.mem_ofPred_eq, E_nz, E_zero, Set.mem_iUnion]
    constructor
    · rintro (⟨pt, _, hx₁, _, y, hy₁, hF0, _, hgy⟩ |
          ⟨pt, _, hx₁, hA0, y, hy₁, hgy⟩)
      · exact ⟨hX₁sub pt hx₁, y, hY₁sub pt hy₁, (hF_iff x y).mp hF0, hgy⟩
      · exact ⟨hX₁sub pt hx₁, y, hY₁sub pt hy₁,
          (hF_iff x y).mp (hAzero pt x hx₁ hA0 y hy₁), hgy⟩
    · rintro ⟨hx, y, hy, hfy, hgy⟩
      have hcov := hSfin (show (x, y) ∈ X ×ˢ Y from ⟨hx, hy⟩)
      simp only [Set.mem_iUnion] at hcov
      rcases hcov with ⟨pt, hptS, hxyU⟩
      have hx₁ : x ∈ Real.compactBox (aX₁ pt) (bX₁ pt) := hUxsub pt ⟨hxyU.1, hx⟩
      have hy₁ : y ∈ Real.compactBox (aY₁ pt) (bY₁ pt) := hUysub pt ⟨hxyU.2, hy⟩
      by_cases hAnz : ∃ α : Fin (M pt), A pt α x ≠ 0
      · exact Or.inl ⟨pt, hptS, hx₁, hAnz, y, hy₁, (hF_iff x y).mpr hfy,
          fun i ↦ Fin.elim0 i, hgy⟩
      · push Not at hAnz
        exact Or.inr ⟨pt, hptS, hx₁, hAnz, y, hy₁, hgy⟩

/-- Publicly exported form of `isQFDefinableIn_proj_basicAnalytic` (without referencing the
private induction predicate). -/
theorem isQFDefinableIn_anDivFamily_proj_compactBox {k m p q : ℕ}
    {aX bX : Fin k → ℝ} {aY bY : Fin m → ℝ}
    {f : Fin p → (Fin k → ℝ) × (Fin m → ℝ) → ℝ}
    {g : Fin q → (Fin k → ℝ) × (Fin m → ℝ) → ℝ}
    (hf : ∀ i, AnalyticOnNhd ℝ (f i) (Real.compactBox aX bX ×ˢ Real.compactBox aY bY))
    (hg : ∀ j, AnalyticOnNhd ℝ (g j) (Real.compactBox aX bX ×ˢ Real.compactBox aY bY)) :
    IsQFDefinableIn Real.anDivFamily
      {x : Fin k → ℝ | x ∈ Real.compactBox aX bX ∧
        ∃ y ∈ Real.compactBox aY bY, (∀ i, f i (x, y) = 0) ∧ (∀ j, 0 < g j (x, y))} :=
  isQFDefinableIn_proj_basicAnalytic m k p q aX bX aY bY f g hf hg

end FirstOrder.Language
