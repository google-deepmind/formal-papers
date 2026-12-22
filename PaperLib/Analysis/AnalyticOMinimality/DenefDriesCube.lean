module

public import PaperLib.Analysis.AnalyticOMinimality.LocalGermCube

/-!
# Inductive Analytic Cube Projection Elimination (Denef–van den Dries)

Completes the inductive proof of `FirstOrder.Language.hasCubeElim_all` from
`FirstOrder.Language.exists_qf_local_germ_step`:

1. `hasCubeElim_succ`: compactness covering of $[-1, 1]^n \times [-1, 1]^{m+1}$ by finitely many
   local boxes from `exists_qf_local_germ_step` augmented with boundary inequalities for
   $y \in [-1, 1]^{m+1}$.
2. `hasCubeElim_all`: full induction on the number of existentially quantified cube variables `m`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language Filter Topology

namespace FirstOrder.Language

section CubeInduction

attribute [local instance] anDivInvField anDivInvLinearOrder

/-- Inductive step `HasCubeElim m → HasCubeElim (m + 1)`: cover `unitCube (n + (m + 1))` by
finitely many local boxes from `exists_qf_local_germ_step` augmented with boundary inequalities
for `y ∈ [-1, 1]^{m + 1}`. -/
theorem hasCubeElim_succ {m : ℕ} (ih : HasCubeElim m) : HasCubeElim (m + 1) := by
  classical
  intro n k₁ k₂ eqs pos heqs hpos
  let BndIdx := Fin (m + 1) ⊕ Fin (m + 1)
  -- Local elimination around any center p₀ ∈ unitCube (n + (m + 1))
  have hlocal : ∀ p₀ ∈ Real.unitCube (n + (m + 1)),
      let x₀ : Fin n → ℝ := fun i ↦ p₀ (Fin.castAdd (m + 1) i)
      let y₀ : Fin (m + 1) → ℝ := fun j ↦ p₀ (Fin.natAdd n j)
      ∃ (ρ : ℝ) (_ : 0 < ρ) (φ : anDivInvLang.Formula (Fin n)), φ.IsQF ∧
        ∀ (M : Type) [anDivInvLang.Structure M] [M ⊨ anDivInvTheory] (x : Fin n → M),
          InUnitCubeM M x → InClosedBoxM M x₀ ρ x →
          (Formula.Realize φ x ↔
            ∃ y : Fin (m + 1) → M, InUnitCubeM M y ∧ InClosedBoxM M y₀ ρ y ∧
              (∀ α, evalAn M (eqs α) (heqs α) (Fin.append x y) = 0) ∧
              (∀ β, 0 < evalAn M (pos β) (hpos β) (Fin.append x y))) := by
    intro p₀ hp₀ x₀ y₀
    let shiftMap : (Fin n → ℝ) × (Fin (m + 1) → ℝ) → Fin (n + (m + 1)) → ℝ :=
      fun q ↦ Fin.append (fun i ↦ x₀ i + q.1 i) (fun j ↦ y₀ j + q.2 j)
    have hshift_an : AnalyticAt ℝ shiftMap (0, 0) := by
      rw [analyticAt_pi_iff]
      intro idx
      refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) idx
      · simp only [Fin.append_left]
        exact analyticAt_const.add ((analyticAt_pi_iff.mp analyticAt_fst) i)
      · simp only [Fin.append_right]
        exact analyticAt_const.add ((analyticAt_pi_iff.mp analyticAt_snd) j)
    have hshift_zero : shiftMap (0, 0) = p₀ := by
      ext idx
      refine Fin.addCases (fun i ↦ by simp [shiftMap, x₀])
        (fun j ↦ by simp [shiftMap, y₀]) idx
    let bndFun : BndIdx → (Fin n → ℝ) × (Fin (m + 1) → ℝ) → ℝ
      | Sum.inl j => fun q ↦ 1 + (y₀ j + q.2 j)
      | Sum.inr j => fun q ↦ 1 - (y₀ j + q.2 j)
    have hbnd_an : ∀ l, AnalyticAt ℝ (bndFun l) (0, 0) := by
      rintro (j | j)
      · exact analyticAt_const.add (analyticAt_const.add ((analyticAt_pi_iff.mp analyticAt_snd) j))
      · exact analyticAt_const.sub (analyticAt_const.add ((analyticAt_pi_iff.mp analyticAt_snd) j))
    -- For each boundary sign split S : BndIdx → Bool, apply Sub-lemma B
    let fE_raw : (S : BndIdx → Bool) → (Fin k₁ ⊕ {l : BndIdx // S l = true}) →
        (Fin n → ℝ) × (Fin (m + 1) → ℝ) → ℝ := fun _ x q ↦
      match x with
      | Sum.inl α => eqs α (shiftMap q)
      | Sum.inr l => bndFun l.val q
    let fP_raw : (S : BndIdx → Bool) → (Fin k₂ ⊕ {l : BndIdx // S l = false}) →
        (Fin n → ℝ) × (Fin (m + 1) → ℝ) → ℝ := fun _ x q ↦
      match x with
      | Sum.inl β => pos β (shiftMap q)
      | Sum.inr l => bndFun l.val q
    have hsplit : ∀ S : BndIdx → Bool,
        let EIdx := Fin k₁ ⊕ {l : BndIdx // S l = true}
        let PIdx := Fin k₂ ⊕ {l : BndIdx // S l = false}
        let eE : Fin (Fintype.card EIdx) ≃ EIdx := (Fintype.equivFin EIdx).symm
        let eP : Fin (Fintype.card PIdx) ≃ PIdx := (Fintype.equivFin PIdx).symm
        let fE : Fin (Fintype.card EIdx) → (Fin n → ℝ) × (Fin (m + 1) → ℝ) → ℝ :=
          fun a ↦ fE_raw S (eE a)
        let fP : Fin (Fintype.card PIdx) → (Fin n → ℝ) × (Fin (m + 1) → ℝ) → ℝ :=
          fun b ↦ fP_raw S (eP b)
        ∃ (ρS : ℝ) (_ : 0 < ρS)
          (hE_on : ∀ a, AnalyticOnNhd ℝ (fE a) (Metric.closedBall 0 ρS ×ˢ Metric.closedBall 0 ρS))
          (hP_on : ∀ b, AnalyticOnNhd ℝ (fP b) (Metric.closedBall 0 ρS ×ˢ Metric.closedBall 0 ρS)),
          ∀ (ρ : ℝ) (hρ : 0 < ρ) (hρ_le : ρ ≤ ρS),
            ∃ ψS : anDivInvLang.Formula (Fin n), ψS.IsQF ∧
              ∀ (M : Type) [anDivInvLang.Structure M] [M ⊨ anDivInvTheory] (u : Fin n → M),
                InUnitCubeM M u →
                (Formula.Realize ψS u ↔
                  ∃ v : Fin (m + 1) → M, InUnitCubeM M v ∧
                    (∀ a, evalAn M (rescalePair 0 0 ρ ρ (fE a))
                      (analyticOnNhd_rescalePair hρ.le hρ.le
                        ((hE_on a).mono (Set.prod_mono
                          (Metric.closedBall_subset_closedBall hρ_le)
                          (Metric.closedBall_subset_closedBall hρ_le))))
                      (Fin.append u v) = 0) ∧
                    (∀ b, 0 < evalAn M (rescalePair 0 0 ρ ρ (fP b))
                      (analyticOnNhd_rescalePair hρ.le hρ.le
                        ((hP_on b).mono (Set.prod_mono
                          (Metric.closedBall_subset_closedBall hρ_le)
                          (Metric.closedBall_subset_closedBall hρ_le))))
                      (Fin.append u v))) := by
      intro S EIdx PIdx eE eP fE fP
      have hfE : ∀ a, AnalyticAt ℝ (fE a) (0, 0) := fun a ↦ by
        dsimp only [fE, fE_raw]
        cases eE a with
        | inl α => exact (heqs α p₀ hp₀).comp_of_eq hshift_an hshift_zero
        | inr l => exact hbnd_an l.val
      have hfP : ∀ b, AnalyticAt ℝ (fP b) (0, 0) := fun b ↦ by
        dsimp only [fP, fP_raw]
        cases eP b with
        | inl β => exact (hpos β p₀ hp₀).comp_of_eq hshift_an hshift_zero
        | inr l => exact hbnd_an l.val
      exact exists_qf_local_germ_step ih fE fP hfE hfP
    choose ρS hρS_pos hE_on hP_on hS_step using hsplit
    let ρ : ℝ := Finset.univ.fold min 1 ρS
    have hρ_pos : 0 < ρ := finset_fold_min_pos Finset.univ fun S _ ↦ hρS_pos S
    have hρ_le : ∀ S : BndIdx → Bool, ρ ≤ ρS S := fun S ↦
      finset_fold_min_le Finset.univ ρS (Finset.mem_univ S)
    choose ψS hψS_qf hψS_iff using fun S : BndIdx → Bool ↦ hS_step S ρ hρ_pos (hρ_le S)
    let subU : Fin n → anDivInvLang.Term (Fin n) :=
      fun i ↦ anMul (anConst ρ⁻¹) (anSub (Term.var i) (anConst (x₀ i)))
    let eS := Fintype.equivFin (BndIdx → Bool)
    let φ : anDivInvLang.Formula (Fin n) :=
      BoundedFormula.listSup ((List.finRange (Fintype.card (BndIdx → Bool))).map fun k ↦
        (ψS (eS.symm k)).subst subU)
    have hφ_qf : φ.IsQF := isQF_listSup fun χ hχ ↦ by
      rcases List.mem_map.mp hχ with ⟨k, _, rfl⟩
      exact isQF_subst (hψS_qf _) subU
    refine ⟨ρ, hρ_pos, φ, hφ_qf, fun M _ _ x hx hbox_x ↦ ?_⟩
    have _ : IsStrictOrderedRing M := anDivInvIsStrictOrderedRing M
    let uM : Fin n → M := fun i ↦ anConstHom M ρ⁻¹ * (x i - anConstHom M (x₀ i))
    have huM_eq : (fun i ↦ (subU i).realize x) = uM := by
      ext i
      simp [subU, uM, anDivInv_realize_anMul, anDivInv_realize_anSub, anDivInv_realize_anConst]
    have huM_cube : InUnitCubeM M uM := mem_unitCube_of_closedBox_affine hρ_pos hbox_x
    have hx_rec : ∀ i, anConstHom M (x₀ i) + anConstHom M ρ * uM i = x i := fun i ↦ by
      dsimp only [uM]
      rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ hρ_pos.ne', map_one, one_mul, add_sub_cancel]
    have hφ_iff : Formula.Realize φ x ↔ ∃ S : BndIdx → Bool, Formula.Realize (ψS S) uM := by
      simp only [φ, Formula.Realize, BoundedFormula.realize_listSup, List.mem_map,
        List.mem_finRange, true_and, exists_exists_eq_and]
      constructor
      · rintro ⟨k, hk⟩
        rw [BoundedFormula.realize_subst] at hk
        exact ⟨eS.symm k, by simpa only [Formula.Realize, huM_eq] using hk⟩
      · rintro ⟨S, hS⟩
        refine ⟨eS S, ?_⟩
        rw [BoundedFormula.realize_subst]
        simpa only [Formula.Realize, eS.symm_apply_apply, huM_eq] using hS
    rw [hφ_iff]
    -- Helper: transfer shifted rescaled functions to eqs / pos / boundary inequalities
    have hshift_eq_M : ∀ (v : Fin (m + 1) → M), InUnitCubeM M v →
        let y : Fin (m + 1) → M := fun j ↦ anConstHom M (y₀ j) + anConstHom M ρ * v j
        (InUnitCubeM M y →
          ∀ (g : (Fin (n + (m + 1)) → ℝ) → ℝ)
            (hg : AnalyticOnNhd ℝ g (Real.unitCube (n + (m + 1))))
            (hgr : AnalyticOnNhd ℝ (rescalePair 0 0 ρ ρ (fun q ↦ g (shiftMap q)))
              (Real.unitCube (n + (m + 1)))),
            evalAn M g hg (Fin.append x y) =
              evalAn M (rescalePair 0 0 ρ ρ (fun q ↦ g (shiftMap q))) hgr
                (Fin.append uM v)) ∧
        (∀ l : BndIdx,
          (h1 : AnalyticOnNhd ℝ (rescalePair 0 0 ρ ρ (bndFun l))
            (Real.unitCube (n + (m + 1)))) →
          evalAn M (rescalePair 0 0 ρ ρ (bndFun l)) h1 (Fin.append uM v) =
            match l with
            | Sum.inl j => 1 + y j
            | Sum.inr j => 1 - y j) := by
      intro v hv y
      let varsUV : Fin (n + (m + 1)) → anDivInvLang.Term (Fin (n + (m + 1)) ⊕ Fin 0) :=
        fun idx ↦ Term.var (Sum.inl idx)
      let affXY : Fin (n + (m + 1)) → anDivInvLang.Term (Fin (n + (m + 1)) ⊕ Fin 0) :=
        Fin.append
          (fun i ↦ anAdd (anConst (x₀ i))
            (anMul (anConst ρ) (Term.var (Sum.inl (Fin.castAdd (m + 1) i)))))
          (fun j ↦ anAdd (anConst (y₀ j))
            (anMul (anConst ρ) (Term.var (Sum.inl (Fin.natAdd n j)))))
      have haff_M : ∀ xs : Fin 0 → M,
          (fun idx ↦ (affXY idx).realize (Sum.elim (Fin.append uM v) xs)) = Fin.append x y := by
        intro xs
        ext idx
        refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) idx
        · simp only [affXY, Fin.append_left, anDivInv_realize_anAdd, anDivInv_realize_anMul,
            anDivInv_realize_anConst, Term.realize, Sum.elim_inl]
          exact hx_rec i
        · simp [affXY, y, anDivInv_realize_anAdd, anDivInv_realize_anMul,
            anDivInv_realize_anConst]
      have haff_R : ∀ (pR : Fin (n + (m + 1)) → ℝ) (xs : Fin 0 → ℝ),
          (fun idx ↦ (affXY idx).realize (Sum.elim pR xs)) =
          shiftMap ((fun i ↦ ρ * pR (Fin.castAdd (m + 1) i)),
            (fun j ↦ ρ * pR (Fin.natAdd n j))) := fun pR xs ↦ by
        ext idx
        refine Fin.addCases (fun i ↦ by simp [affXY, shiftMap])
          (fun j ↦ by simp [affXY, shiftMap]) idx
      constructor
      · intro hy_cube g hg hgr
        have hxy_cube : InUnitCubeM M (Fin.append x y) := inUnitCubeM_append.mpr ⟨hx, hy_cube⟩
        have huv_cube : InUnitCubeM M (Fin.append uM v) := inUnitCubeM_append.mpr ⟨huM_cube, hv⟩
        let φt : anDivInvLang.Formula (Fin (n + (m + 1))) :=
          (anInCube varsUV ⊓ anInCube affXY) ⟹
            (anAnalyticFun g hg affXY ='
              anAnalyticFun (rescalePair 0 0 ρ ρ (fun q ↦ g (shiftMap q))) hgr varsUV)
        have hRt : ∀ pR : Fin (n + (m + 1)) → ℝ, Formula.Realize φt pR := fun pR ↦ by
          simp only [φt, Formula.Realize, BoundedFormula.realize_imp, BoundedFormula.realize_inf,
            realize_anInCube_real, BoundedFormula.realize_bdEqual, realize_anAnalyticFun_real,
            varsUV, Term.realize, Sum.elim_inl]
          rintro ⟨hpR_cube, haff_in⟩
          rw [haff_R pR] at haff_in ⊢
          rw [Set.indicator_of_mem haff_in, Set.indicator_of_mem hpR_cube]
          simp only [rescalePair_apply, Pi.zero_apply, zero_add]
        have hMt := realize_formula_of_realize_real_of_isQF
          (BoundedFormula.IsQF.imp (BoundedFormula.IsQF.inf (isQF_anInCube _) (isQF_anInCube _))
            (isQF_equal _ _)) hRt M (Fin.append uM v)
        simp only [Formula.Realize, BoundedFormula.realize_imp, BoundedFormula.realize_inf,
          anDivInv_realize_anInCube, BoundedFormula.realize_bdEqual, realize_anAnalyticFun_model,
          haff_M, varsUV, Term.realize, Sum.elim_inl] at hMt
        exact hMt ⟨huv_cube, fun i ↦ by simpa only [congrFun (haff_M default) i] using hxy_cube i⟩
      · intro l h1
        let rhsT : anDivInvLang.Term (Fin (n + (m + 1)) ⊕ Fin 0) :=
          match l with
          | Sum.inl j => anAdd (anConst 1) (affXY (Fin.natAdd n j))
          | Sum.inr j => anSub (anConst 1) (affXY (Fin.natAdd n j))
        let φb : anDivInvLang.Formula (Fin (n + (m + 1))) :=
          anInCube varsUV ⟹ (anAnalyticFun (rescalePair 0 0 ρ ρ (bndFun l)) h1 varsUV =' rhsT)
        have hRb : ∀ pR : Fin (n + (m + 1)) → ℝ, Formula.Realize φb pR := fun pR ↦ by
          simp only [φb, Formula.Realize, BoundedFormula.realize_imp, realize_anInCube_real,
            BoundedFormula.realize_bdEqual, realize_anAnalyticFun_real, varsUV, Term.realize,
            Sum.elim_inl]
          intro hpR_cube
          rw [Set.indicator_of_mem hpR_cube]
          cases l with
          | inl j => simp [rhsT, rescalePair_apply, bndFun, affXY]
          | inr j => simp [rhsT, rescalePair_apply, bndFun, affXY]
        have hMb := realize_formula_of_realize_real_of_isQF
          (BoundedFormula.IsQF.imp (isQF_anInCube _) (isQF_equal _ _)) hRb M (Fin.append uM v)
        simp only [Formula.Realize, BoundedFormula.realize_imp, anDivInv_realize_anInCube,
          BoundedFormula.realize_bdEqual, realize_anAnalyticFun_model, varsUV, Term.realize,
          Sum.elim_inl] at hMb
        rw [hMb (inUnitCubeM_append.mpr ⟨huM_cube, hv⟩)]
        cases l with
        | inl j =>
          simp only [rhsT, anDivInv_realize_anAdd, anDivInv_realize_anConst_one]
          congr 1
          simpa only [Fin.append_right] using congrFun (haff_M default) (Fin.natAdd n j)
        | inr j =>
          simp only [rhsT, anDivInv_realize_anSub, anDivInv_realize_anConst_one]
          congr 1
          simpa only [Fin.append_right] using congrFun (haff_M default) (Fin.natAdd n j)
    -- Close the local existential equivalence
    constructor
    · rintro ⟨S, hS⟩
      obtain ⟨v, hv, hvE, hvP⟩ := (hψS_iff S M uM huM_cube).mp hS
      let y : Fin (m + 1) → M := fun j ↦ anConstHom M (y₀ j) + anConstHom M ρ * v j
      have hbox_y : InClosedBoxM M y₀ ρ y := inClosedBoxM_of_unitCube_affine hρ_pos hv
      have huv_cube : InUnitCubeM M (Fin.append uM v) := inUnitCubeM_append.mpr ⟨huM_cube, hv⟩
      obtain ⟨hxy_eval, hbnd_eval⟩ := hshift_eq_M v hv
      have hbnd_res_an : ∀ l : BndIdx,
          AnalyticOnNhd ℝ (rescalePair 0 0 ρ ρ (bndFun l)) (Real.unitCube (n + (m + 1))) := by
        intro l
        refine analyticOnNhd_rescalePair hρ_pos.le hρ_pos.le fun q _ ↦ ?_
        cases l with
        | inl j =>
          exact analyticAt_const.add (analyticAt_const.add
            (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (m + 1) ↦ ℝ) j).analyticAt
              q.2).comp analyticAt_snd))
        | inr j =>
          exact analyticAt_const.sub (analyticAt_const.add
            (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (m + 1) ↦ ℝ) j).analyticAt
              q.2).comp analyticAt_snd))
      have hbnd_nonneg : ∀ l : BndIdx,
          (0 : M) ≤ match l with | Sum.inl j => 1 + y j | Sum.inr j => 1 - y j := fun l ↦ by
        let eE := Fintype.equivFin (Fin k₁ ⊕ {l : BndIdx // S l = true})
        let eP := Fintype.equivFin (Fin k₂ ⊕ {l : BndIdx // S l = false})
        cases hSl : S l
        · have hgt := hvP (eP (Sum.inr ⟨l, hSl⟩))
          have hcg := evalAn_congr_of_eqOn
            (analyticOnNhd_rescalePair hρ_pos.le hρ_pos.le
              ((hP_on S (eP (Sum.inr ⟨l, hSl⟩))).mono (Set.prod_mono
                (Metric.closedBall_subset_closedBall (hρ_le S))
                (Metric.closedBall_subset_closedBall (hρ_le S)))))
            (hbnd_res_an l)
            (fun _ _ ↦ by dsimp only; rw [eP.symm_apply_apply]) M huv_cube
          rw [hcg, hbnd_eval l (hbnd_res_an l)] at hgt
          cases l <;> exact hgt.le
        · have h0 := hvE (eE (Sum.inr ⟨l, hSl⟩))
          have hcg := evalAn_congr_of_eqOn
            (analyticOnNhd_rescalePair hρ_pos.le hρ_pos.le
              ((hE_on S (eE (Sum.inr ⟨l, hSl⟩))).mono (Set.prod_mono
                (Metric.closedBall_subset_closedBall (hρ_le S))
                (Metric.closedBall_subset_closedBall (hρ_le S)))))
            (hbnd_res_an l)
            (fun _ _ ↦ by dsimp only; rw [eE.symm_apply_apply]) M huv_cube
          rw [hcg, hbnd_eval l (hbnd_res_an l)] at h0
          cases l <;> exact h0.ge
      have hy_cube : InUnitCubeM M y := fun j ↦ by
        have hlo : (0 : M) ≤ 1 + y j := hbnd_nonneg (Sum.inl j)
        have hhi : (0 : M) ≤ 1 - y j := hbnd_nonneg (Sum.inr j)
        exact ⟨by linarith, by linarith⟩
      let eE := Fintype.equivFin (Fin k₁ ⊕ {l : BndIdx // S l = true})
      let eP := Fintype.equivFin (Fin k₂ ⊕ {l : BndIdx // S l = false})
      refine ⟨y, hy_cube, hbox_y, fun α ↦ ?_, fun β ↦ ?_⟩
      · have h0 := hvE (eE (Sum.inl α))
        have h1 := analyticOnNhd_rescalePair hρ_pos.le hρ_pos.le
          ((hE_on S (eE (Sum.inl α))).mono (Set.prod_mono
            (Metric.closedBall_subset_closedBall (hρ_le S))
            (Metric.closedBall_subset_closedBall (hρ_le S))))
        have hgr : AnalyticOnNhd ℝ (rescalePair 0 0 ρ ρ (fun q ↦ eqs α (shiftMap q)))
            (Real.unitCube (n + (m + 1))) := by
          have heq : (fun a ↦ fE_raw S ((Fintype.equivFin _).symm a)) (eE (Sum.inl α)) =
              fun q ↦ eqs α (shiftMap q) := by
            dsimp only; rw [eE.symm_apply_apply]
          rwa [heq] at h1
        rw [hxy_eval hy_cube (eqs α) (heqs α) hgr]
        have hcg := evalAn_congr_of_eqOn h1 hgr
          (fun _ _ ↦ by dsimp only; rw [eE.symm_apply_apply]) M huv_cube
        rw [← hcg]; exact h0
      · have hgt := hvP (eP (Sum.inl β))
        have h1 := analyticOnNhd_rescalePair hρ_pos.le hρ_pos.le
          ((hP_on S (eP (Sum.inl β))).mono (Set.prod_mono
            (Metric.closedBall_subset_closedBall (hρ_le S))
            (Metric.closedBall_subset_closedBall (hρ_le S))))
        have hgr : AnalyticOnNhd ℝ (rescalePair 0 0 ρ ρ (fun q ↦ pos β (shiftMap q)))
            (Real.unitCube (n + (m + 1))) := by
          have heq : (fun b ↦ fP_raw S ((Fintype.equivFin _).symm b)) (eP (Sum.inl β)) =
              fun q ↦ pos β (shiftMap q) := by
            dsimp only; rw [eP.symm_apply_apply]
          rwa [heq] at h1
        rw [hxy_eval hy_cube (pos β) (hpos β) hgr]
        have hcg := evalAn_congr_of_eqOn h1 hgr
          (fun _ _ ↦ by dsimp only; rw [eP.symm_apply_apply]) M huv_cube
        rw [← hcg]; exact hgt
    · rintro ⟨y, hy_cube, hbox_y, hy_eq, hy_pos⟩
      let v : Fin (m + 1) → M := fun j ↦ anConstHom M ρ⁻¹ * (y j - anConstHom M (y₀ j))
      have hv_cube : InUnitCubeM M v := mem_unitCube_of_closedBox_affine hρ_pos hbox_y
      have huv_cube : InUnitCubeM M (Fin.append uM v) := inUnitCubeM_append.mpr ⟨huM_cube, hv_cube⟩
      have hy_rec : (fun j ↦ anConstHom M (y₀ j) + anConstHom M ρ * v j) = y := by
        ext j; dsimp only [v]
        rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ hρ_pos.ne', map_one, one_mul, add_sub_cancel]
      let S : BndIdx → Bool
        | Sum.inl j => decide (1 + y j = 0)
        | Sum.inr j => decide (1 - y j = 0)
      obtain ⟨hxy_eval, hbnd_eval⟩ := hshift_eq_M v hv_cube
      rw [hy_rec] at hxy_eval hbnd_eval
      refine ⟨S, (hψS_iff S M uM huM_cube).mpr ⟨v, hv_cube, ?_, ?_⟩⟩
      · intro a
        cases ha : (Fintype.equivFin _).symm a with
        | inl α =>
          have hgr : AnalyticOnNhd ℝ (rescalePair 0 0 ρ ρ (fun q ↦ eqs α (shiftMap q)))
              (Real.unitCube (n + (m + 1))) := by
            have h := analyticOnNhd_rescalePair hρ_pos.le hρ_pos.le
              ((hE_on S a).mono (Set.prod_mono
                (Metric.closedBall_subset_closedBall (hρ_le S))
                (Metric.closedBall_subset_closedBall (hρ_le S))))
            simpa only [ha] using h
          have hcg := evalAn_congr_of_eqOn
            (analyticOnNhd_rescalePair hρ_pos.le hρ_pos.le
              ((hE_on S a).mono (Set.prod_mono
                (Metric.closedBall_subset_closedBall (hρ_le S))
                (Metric.closedBall_subset_closedBall (hρ_le S)))))
            hgr (fun _ _ ↦ by dsimp only; rw [ha]) M huv_cube
          rw [hcg, ← hxy_eval hy_cube (eqs α) (heqs α) hgr]
          exact hy_eq α
        | inr l =>
          have h1 : AnalyticOnNhd ℝ (rescalePair 0 0 ρ ρ (bndFun l.val))
              (Real.unitCube (n + (m + 1))) := by
            have h := analyticOnNhd_rescalePair hρ_pos.le hρ_pos.le
              ((hE_on S a).mono (Set.prod_mono
                (Metric.closedBall_subset_closedBall (hρ_le S))
                (Metric.closedBall_subset_closedBall (hρ_le S))))
            simpa only [ha] using h
          have hcg := evalAn_congr_of_eqOn
            (analyticOnNhd_rescalePair hρ_pos.le hρ_pos.le
              ((hE_on S a).mono (Set.prod_mono
                (Metric.closedBall_subset_closedBall (hρ_le S))
                (Metric.closedBall_subset_closedBall (hρ_le S)))))
            h1 (fun _ _ ↦ by dsimp only; rw [ha]) M huv_cube
          rw [hcg, hbnd_eval l.val h1]
          rcases l with ⟨j | j, hl⟩ <;> simpa [S] using hl
      · intro b
        cases hb : (Fintype.equivFin _).symm b with
        | inl β =>
          have hgr : AnalyticOnNhd ℝ (rescalePair 0 0 ρ ρ (fun q ↦ pos β (shiftMap q)))
              (Real.unitCube (n + (m + 1))) := by
            have h := analyticOnNhd_rescalePair hρ_pos.le hρ_pos.le
              ((hP_on S b).mono (Set.prod_mono
                (Metric.closedBall_subset_closedBall (hρ_le S))
                (Metric.closedBall_subset_closedBall (hρ_le S))))
            simpa only [hb] using h
          have hcg := evalAn_congr_of_eqOn
            (analyticOnNhd_rescalePair hρ_pos.le hρ_pos.le
              ((hP_on S b).mono (Set.prod_mono
                (Metric.closedBall_subset_closedBall (hρ_le S))
                (Metric.closedBall_subset_closedBall (hρ_le S)))))
            hgr (fun _ _ ↦ by dsimp only; rw [hb]) M huv_cube
          rw [hcg, ← hxy_eval hy_cube (pos β) (hpos β) hgr]
          exact hy_pos β
        | inr l =>
          have h1 : AnalyticOnNhd ℝ (rescalePair 0 0 ρ ρ (bndFun l.val))
              (Real.unitCube (n + (m + 1))) := by
            have h := analyticOnNhd_rescalePair hρ_pos.le hρ_pos.le
              ((hP_on S b).mono (Set.prod_mono
                (Metric.closedBall_subset_closedBall (hρ_le S))
                (Metric.closedBall_subset_closedBall (hρ_le S))))
            simpa only [hb] using h
          have hcg := evalAn_congr_of_eqOn
            (analyticOnNhd_rescalePair hρ_pos.le hρ_pos.le
              ((hP_on S b).mono (Set.prod_mono
                (Metric.closedBall_subset_closedBall (hρ_le S))
                (Metric.closedBall_subset_closedBall (hρ_le S)))))
            h1 (fun _ _ ↦ by dsimp only; rw [hb]) M huv_cube
          rw [hcg, hbnd_eval l.val h1]
          rcases l with ⟨j | j, hl⟩
          · have hne : 1 + y j ≠ 0 := by simpa [S] using hl
            have hge : 0 ≤ 1 + y j := by linarith [(hy_cube j).1]
            exact lt_of_le_of_ne hge hne.symm
          · have hne : 1 - y j ≠ 0 := by simpa [S] using hl
            have hge : 0 ≤ 1 - y j := by linarith [(hy_cube j).2]
            exact lt_of_le_of_ne hge hne.symm
  -- Compactness cover of Real.unitCube (n + (m + 1))
  let rad : (Fin (n + (m + 1)) → ℝ) → ℝ := fun p₀ ↦
    if hp₀ : p₀ ∈ Real.unitCube (n + (m + 1)) then (hlocal p₀ hp₀).choose else 1
  have hrad_pos : ∀ p₀ ∈ Real.unitCube (n + (m + 1)), 0 < rad p₀ := fun p₀ hp₀ ↦ by
    simp only [rad, hp₀, ↓reduceDIte]
    exact (hlocal p₀ hp₀).choose_spec.choose
  obtain ⟨T, hT_mem, hT_cov⟩ := exists_fin_closedBall_cover_unitCube hrad_pos
  let varsN : Fin n → anDivInvLang.Term (Fin n ⊕ Fin 0) := fun i ↦ Term.var (Sum.inl i)
  let pieceF : {p₀ // p₀ ∈ T} → anDivInvLang.Formula (Fin n) := fun p₀ ↦
    let h := hlocal p₀.val (hT_mem p₀.val p₀.property)
    anInClosedBox (fun i ↦ p₀.val (Fin.castAdd (m + 1) i)) h.choose varsN ⊓
      h.choose_spec.choose_spec.choose
  let ψ : anDivInvLang.Formula (Fin n) := BoundedFormula.listSup (T.attach.toList.map pieceF)
  have hψ_qf : ψ.IsQF := isQF_listSup fun χ hχ ↦ by
    rcases List.mem_map.mp hχ with ⟨p₀, _, rfl⟩
    exact BoundedFormula.IsQF.inf (isQF_anInClosedBox _ _ _)
      (hlocal p₀.val (hT_mem p₀.val p₀.property)).choose_spec.choose_spec.choose_spec.1
  refine ⟨ψ, hψ_qf, fun M _ _ x hx ↦ ?_⟩
  simp only [ψ, Formula.Realize, BoundedFormula.realize_listSup, List.mem_map, Finset.mem_toList,
    Finset.mem_attach, true_and, exists_exists_eq_and]
  simp only [Subtype.exists, pieceF, BoundedFormula.realize_inf,
    anDivInv_realize_anInClosedBox, varsN, Term.realize, Sum.elim_inl]
  constructor
  · rintro ⟨p₀, hp₀, hbox_x, hreal⟩
    have hspec := (hlocal p₀ (hT_mem p₀ hp₀)).choose_spec.choose_spec.choose_spec.2 M x hx hbox_x
    obtain ⟨y, hy, _, hy_eq, hy_pos⟩ := hspec.mp hreal
    exact ⟨y, hy, hy_eq, hy_pos⟩
  · rintro ⟨y, hy, hy_eq, hy_pos⟩
    let eT := Fintype.equivFin {p₀ // p₀ ∈ T}
    obtain ⟨j₀, hbox_xy⟩ := inClosedBoxM_cover_of_real_cover
      (c := fun j ↦ (eT.symm j).val) (ρ := fun j ↦ rad (eT.symm j).val)
      (fun p hp ↦ let ⟨p₀, hp₀, h⟩ := hT_cov p hp
        ⟨eT ⟨p₀, hp₀⟩, by simpa only [eT.symm_apply_apply] using h⟩)
      M (inUnitCubeM_append.mpr ⟨hx, hy⟩)
    let p₀ : Fin (n + (m + 1)) → ℝ := (eT.symm j₀).val
    have hp₀ : p₀ ∈ T := (eT.symm j₀).property
    have hrad_eq : rad p₀ = (hlocal p₀ (hT_mem p₀ hp₀)).choose := by
      simp only [rad, hT_mem p₀ hp₀, ↓reduceDIte]
    have hbox_xy' : InClosedBoxM M p₀ (hlocal p₀ (hT_mem p₀ hp₀)).choose (Fin.append x y) := by
      simpa only [p₀, hrad_eq] using hbox_xy
    have hbox_x : InClosedBoxM M (fun i ↦ p₀ (Fin.castAdd (m + 1) i))
        (hlocal p₀ (hT_mem p₀ hp₀)).choose x := fun i ↦ by
      simpa only [Fin.append_left] using hbox_xy' (Fin.castAdd (m + 1) i)
    have hbox_y : InClosedBoxM M (fun j ↦ p₀ (Fin.natAdd n j))
        (hlocal p₀ (hT_mem p₀ hp₀)).choose y := fun j ↦ by
      simpa only [Fin.append_right] using hbox_xy' (Fin.natAdd n j)
    have hspec := (hlocal p₀ (hT_mem p₀ hp₀)).choose_spec.choose_spec.choose_spec.2 M x hx hbox_x
    exact ⟨p₀, hp₀, hbox_x, hspec.mpr ⟨y, hy, hbox_y, hy_eq, hy_pos⟩⟩

/-- **Basic Analytic Cube Projection Elimination**: for every `m : ℕ`, any finite system of
analytic equations and strict positivity inequalities on `unitCube (n + m)` eliminates the `m`
existentially quantified cube variables uniformly across all models of `anDivInvTheory`. -/
theorem hasCubeElim_all : ∀ m : ℕ, HasCubeElim m
  | 0 => hasCubeElim_zero
  | m + 1 => hasCubeElim_succ (hasCubeElim_all m)

end CubeInduction

end FirstOrder.Language
