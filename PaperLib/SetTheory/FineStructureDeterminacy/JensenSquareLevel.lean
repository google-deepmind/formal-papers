module

public import PaperLib.SetTheory.FineStructureDeterminacy.JensenSquareComp
public import PaperLib.SetTheory.FineStructureDeterminacy.JensenSquareIndec

/-!
# Singularization Levels, Regularity Reflection, and Master Boundedness

Builds the fine-structural invariant layer for Jensen's $\Box_\kappa$ in $L$:

1. **Hull-stage & universal Skolem decoding**: proves `sStage_subset_strictHullA_ords`,
   `jensen_subset_strictHullA_ords`, `exists_ordList_strictHullA`, and
   `exists_reductDecForm_of_mem_strictHullA` (using `reductDecForm` from `JensenSquareTower`).
2. **Singularization level (`ZFSet.singLevel`) and regularity reflection**: defines
   `IsCofinalMapOn` (proved `Delta0A 3`), `IsRegularInJensen α β`, `singLevel α`, and proves
   existence under `jensenClass = Set.univ` plus regularity reflection along $\Sigma_1$-embeddings.
3. **Singularization reduct (`ZFSet.singReduct`), Master Boundedness, and Branch 0**: defines
   `IsSigma1SingA ρ A α`, `singReductOf β α`, `singReduct α`, proves existence via
   `exists_masterCode_mem_of_mem_jensen_succ`, proves `ω * reductOrd ρ A ≤ α ≤ ω * ρ`,
   proves the Master Boundedness Lemma for `j < singReduct`, and handles the successor-reduct
   branch (`¬ IsSuccLimit ρ →` cofinal `ω`-sequence of `IsMultIndec` ordinals `< α`).
-/

@[expose] public section

universe u

open scoped Cardinal FirstOrder Ordinal
open Cardinal FirstOrder FirstOrder.Language Order Ordinal

namespace ZFSet

/-! ### 1. Generic Hull-Stage Inclusion and Universal Skolem Decoding -/

/-- Every element of `sStage γ` (`γ ≤ ω * ρ`, `0 < ρ`) lies in the strict $\Sigma_1(A)$-hull
of ordinals `< γ` inside `⟨jensen ρ, A⟩`. -/
theorem sStage_subset_strictHullA_ords {ρ γ : Ordinal.{u}} {A : Set ZFSet.{u}}
    (hρ : 0 < ρ) (hγ : γ ≤ Ordinal.omega0 * ρ) :
    ∀ y ∈ sStage γ,
      y ∈ StrictHullA ρ A {z : ZFSet.{u} | ∃ ξ < γ, z = ξ.toZFSet} := by
  let Ords : Set ZFSet.{u} := {z : ZFSet.{u} | ∃ ξ < γ, z = ξ.toZFSet}
  have hStage : ∀ μ < γ, sStage μ ∈ StrictHullA ρ A Ords := by
    intro μ hμ
    have hμρ : μ < Ordinal.omega0 * ρ := hμ.trans_le hγ
    have hSJ : sStage μ ∈ jensen ρ := (sStage_sOrder_mem_jensen hμρ).1
    have hFJ : sOrdSeq μ ∈ jensen ρ := sOrdSeq_mem_jensen hμρ
    have hRJ : sOrder μ ∈ jensen ρ := (sStage_sOrder_mem_jensen hμρ).2
    have hμJ : μ.toZFSet ∈ jensen ρ := toZFSet_mem_jensen_iff.mpr hμρ
    let φ : Delta0A 3 :=
      Delta0A.bdEx (2 : Fin 3)
        (Delta0A.bdEx (Fin.last 3)
          (Delta0A.bdEx (2 : Fin 3).castSucc.castSucc
            (Delta0A.bdEx (Fin.last 5)
              ((d0AEqPair.mapVars ![(2 : Fin 7), 4, 6]).and
                (d0AIsStagePair.mapVars ![0, 4, 1, 6])))))
    have hφ : ∀ (y z : ZFSet.{u}), φ.Eval A (Fin.snoc (Fin.snoc ![μ.toZFSet] y) z) ↔
        ∃ F R, z = pair F R ∧ ∃ o : Ordinal.{u},
          μ.toZFSet = o.toZFSet ∧ F = sOrdSeq o ∧ y = sStage o ∧ R = sOrder o := by
      intro y z
      simp only [φ, Delta0A.eval_bdEx, Delta0A.eval_and, Delta0A.mapVars_eval,
        Fin.snoc_castSucc, Fin.snoc_last]
      constructor
      · rintro ⟨w₁, _, F, _, w₂, _, R, _, hP, hS⟩
        have h1 : Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc
            (Fin.snoc (Fin.snoc ![μ.toZFSet] y) z) w₁) F) w₂) R ∘ ![(2 : Fin 7), 4, 6] =
            ![z, F, R] := funext fun r ↦ by match r with | 0 => rfl | 1 => rfl | 2 => rfl
        have h2 : Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc
            (Fin.snoc (Fin.snoc ![μ.toZFSet] y) z) w₁) F) w₂) R ∘ ![0, 4, 1, 6] =
            ![μ.toZFSet, F, y, R] := funext fun r ↦ by
          match r with | 0 => rfl | 1 => rfl | 2 => rfl | 3 => rfl
        rw [h1, eval_d0A_eq_pair] at hP
        rw [h2, eval_d0A_isStagePair] at hS
        exact ⟨F, R, hP, hS⟩
      · rintro ⟨F, R, rfl, hS⟩
        refine ⟨{F}, mem_insert_iff.mpr (Or.inl rfl), F, mem_singleton.mpr rfl,
          {F, R}, mem_insert_of_mem _ (mem_singleton.mpr rfl),
          R, mem_insert_of_mem _ (mem_singleton.mpr rfl), ?_, ?_⟩
        · have h1 : Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc
              (Fin.snoc (Fin.snoc ![μ.toZFSet] y) (pair F R)) {F}) F) {F, R}) R ∘
              ![(2 : Fin 7), 4, 6] = ![pair F R, F, R] := funext fun r ↦ by
            match r with | 0 => rfl | 1 => rfl | 2 => rfl
          rw [h1, eval_d0A_eq_pair]
        · have h2 : Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc
              (Fin.snoc (Fin.snoc ![μ.toZFSet] y) (pair F R)) {F}) F) {F, R}) R ∘
              ![0, 4, 1, 6] = ![μ.toZFSet, F, y, R] := funext fun r ↦ by
            match r with | 0 => rfl | 1 => rfl | 2 => rfl | 3 => rfl
          rw [h2, eval_d0A_isStagePair]
          exact hS
    have hex : ∃ y ∈ jensen ρ, ∃ z ∈ jensen ρ,
        φ.Eval A (Fin.snoc (Fin.snoc ![μ.toZFSet] y) z) :=
      ⟨sStage μ, hSJ, pair (sOrdSeq μ) (sOrder μ),
        (isRudClosedSet_jensen_of_pos hρ).pair_mem hFJ hRJ,
        (hφ _ _).mpr ⟨sOrdSeq μ, sOrder μ, rfl, μ, rfl, rfl, rfl, rfl⟩⟩
    obtain ⟨y, ⟨hyJ, u, huJ, hev⟩, _⟩ := unifDelta0A_exists_unique hρ φ hex
    obtain ⟨z, _, hφz⟩ := unifDelta0A_sound φ huJ hev
    obtain ⟨F, R, _, o, ho, _, hSy, _⟩ := (hφ y z).mp hφz
    have hμo : μ = o := Ordinal.toZFSet_injective ho
    subst hμo
    have hyEq : y = sStage μ := hSy
    rw [hyEq] at hyJ hev
    exact ⟨hyJ, 1, φ, ![μ.toZFSet],
      fun i ↦ by match i with | 0 => exact ⟨⟨μ, hμ, rfl⟩, hμJ⟩, u, huJ, hev⟩
  have hOp : ∀ (i : Fin 17) {a b : ZFSet.{u}},
      a ∈ StrictHullA ρ A Ords → b ∈ StrictHullA ρ A Ords →
      basisOp i a b ∈ jensen ρ → basisOp i a b ∈ StrictHullA ρ A Ords := by
    intro i a b ha hb habJ
    obtain ⟨φ, hφ⟩ := Delta0A.exists_delta0A_of_isD0 (isD0_eq_basisOp.{u} i)
    let ψ : Delta0A 4 := φ.mapVars ![2, 0, 1]
    have hψ : ∀ y z : ZFSet.{u},
        ψ.Eval A (Fin.snoc (Fin.snoc ![a, b] y) z) ↔ y = basisOp i a b := by
      intro y z
      simp only [ψ, Delta0A.mapVars_eval, hφ]
      rfl
    have hex : ∃ y ∈ jensen ρ, ∃ z ∈ jensen ρ,
        ψ.Eval A (Fin.snoc (Fin.snoc ![a, b] y) z) :=
      ⟨basisOp i a b, habJ, basisOp i a b, habJ, (hψ _ _).mpr rfl⟩
    obtain ⟨y, ⟨hyJ, u, huJ, hev⟩, _⟩ := unifDelta0A_exists_unique hρ ψ hex
    obtain ⟨z, _, hψz⟩ := unifDelta0A_sound ψ huJ hev
    have hyEq : y = basisOp i a b := (hψ y z).mp hψz
    rw [hyEq] at hyJ hev
    have hIn : basisOp i a b ∈ StrictHullA ρ A (StrictHullA ρ A Ords) :=
      ⟨hyJ, 2, ψ, ![a, b],
        fun k ↦ by match k with | 0 => exact ⟨ha, ha.1⟩ | 1 => exact ⟨hb, hb.1⟩, u, huJ, hev⟩
    rwa [strictHullA_idem hρ] at hIn
  have hMain : ∀ ν ≤ γ, ∀ y ∈ sStage ν, y ∈ StrictHullA ρ A Ords := by
    intro ν
    induction ν using Ordinal.limitRecOn with
    | zero => intro _ y hy; rw [sStage_zero] at hy; exact (notMem_empty y hy).elim
    | add_one μ ih =>
      intro hμ1 y hy
      have hμlt : μ < γ := lt_of_lt_of_le (Order.lt_succ μ) hμ1
      have hIns : ∀ x ∈ insert (sStage μ) (sStage μ), x ∈ StrictHullA ρ A Ords := by
        intro x hx
        rcases mem_insert_iff.mp hx with rfl | hxS
        · exact hStage μ hμlt
        · exact ih hμlt.le x hxS
      rw [sStage_add_one, mem_basisStep_iff] at hy
      rcases hy with hyIns | ⟨i, a, ha, b, hb, rfl⟩
      · exact hIns y hyIns
      · have habJ : basisOp i a b ∈ jensen ρ :=
          sStage_omega0_mul ρ ▸ sStage_subset_of_le (hμ1.trans hγ)
            (sStage_add_one μ ▸ basisOp_mem_basisStep i ha hb)
        exact hOp i (hIns a ha) (hIns b hb) habJ
    | limit o ho ih =>
      intro hole y hy
      rw [sStage_of_isSuccLimit ho, mem_iUnion] at hy
      obtain ⟨⟨ξ, hξo⟩, hyξ⟩ := hy
      exact ih ξ hξo (hξo.le.trans hole) y hyξ
  exact hMain γ le_rfl

/-- Every element of `jensen δ` (`δ ≤ ρ`, `0 < ρ`) lies in `StrictHullA ρ A (ω * δ)`. -/
theorem jensen_subset_strictHullA_ords {ρ δ : Ordinal.{u}} {A : Set ZFSet.{u}}
    (hρ : 0 < ρ) (hδ : δ ≤ ρ) :
    ∀ y ∈ jensen δ,
      y ∈ StrictHullA ρ A {z : ZFSet.{u} | ∃ ξ < Ordinal.omega0 * δ, z = ξ.toZFSet} := by
  intro y hy
  rw [← sStage_omega0_mul δ] at hy
  exact sStage_subset_strictHullA_ords hρ (by gcongr) y hy

/-- Every element `w ∈ jensen ρ` (`0 < ρ`) belongs to `StrictHullA ρ A` of a finite list of
ordinals `< ω * ρ`. -/
theorem exists_ordList_strictHullA {ρ : Ordinal.{u}} {A : Set ZFSet.{u}} (hρ : 0 < ρ)
    {w : ZFSet.{u}} (hw : w ∈ jensen ρ) :
    ∃ q : List Ordinal.{u}, (∀ o ∈ q, o < Ordinal.omega0 * ρ) ∧
      w ∈ StrictHullA ρ A {z : ZFSet.{u} | ∃ o ∈ q, z = o.toZFSet} := by
  obtain ⟨_, m, ψ, xs, hxs, u, huJ, hev⟩ := jensen_eq_strictHullA_ords (A := A) hρ w hw
  choose os hoslt hoseq using fun r ↦ (hxs r).1
  refine ⟨List.ofFn os, fun o ho ↦ ?_, hw, m, ψ, xs, fun r ↦ ⟨?_, (hxs r).2⟩, u, huJ, hev⟩
  · obtain ⟨r, rfl⟩ := List.mem_ofFn.mp ho; exact hoslt r
  · exact ⟨os r, List.mem_ofFn.mpr ⟨r, rfl⟩, hoseq r⟩

/-- Universal single-valued $\Sigma_1(A)$ decoding for any `StrictHullA ρ A (jensen δ ∪ q)`
via `reductDecForm`. -/
theorem exists_reductDecForm_of_mem_strictHullA {ρ δ : Ordinal.{u}} {A : Set ZFSet.{u}}
    (hρ : 0 < ρ) (hA : IsAmenable ρ A) (hδ : 0 < δ) (hδle : δ ≤ ρ)
    {q : List Ordinal.{u}} (hq : ∀ o ∈ q, o < Ordinal.omega0 * ρ) {y : ZFSet.{u}}
    (hy : y ∈ StrictHullA ρ A ({z | z ∈ jensen δ} ∪ {z | ∃ o ∈ q, z = o.toZFSet})) :
    ∃ e ∈ jensen δ, ∃ z ∈ jensen ρ,
      reductDecForm.{u}.Eval A (Fin.snoc (Fin.snoc
        ![ordListToTuple q, natZF.{u} 0, natZF.{u} 1, natZF.{u} 2,
          natZF.{u} 3, natZF.{u} 4, natZF.{u} 5, e] y) z) := by
  have hrcδ := isRudClosedSet_jensen_of_pos hδ
  have hqJ : ordListToTuple q ∈ jensen ρ := ordListToTuple_mem_jensen hρ hq
  let qVec : Fin q.length → ZFSet.{u} := fun i ↦ (q.get i).toZFSet
  have hSetEq : {z : ZFSet.{u} | ∃ o ∈ q, z = o.toZFSet} = Set.range qVec := by
    ext z; simp only [Set.mem_ofPred_eq, Set.mem_range, qVec]
    exact ⟨fun ⟨o, ho, hz⟩ ↦ let ⟨i, hi⟩ := List.get_of_mem ho; ⟨i, hi.symm ▸ hz.symm⟩,
      fun ⟨i, hi⟩ ↦ ⟨q.get i, List.get_mem q i, hi.symm⟩⟩
  have hyHull : y ∈ StrictHullA ρ A ({z | z ∈ jensen δ} ∪ Set.range qVec) :=
    hSetEq ▸ hy
  obtain ⟨θ, x, hxδ, ⟨v, hvJ, hθv⟩, hUniq⟩ :=
    exists_delta0A4_of_mem_strictHullA hδ qVec hyHull
  have hqTupEq : vecToTuple qVec = ordListToTuple q := vecToTuple_get_eq_ordListToTuple q
  rw [hqTupEq] at hθv hUniq
  let e : ZFSet.{u} := pair θ.toZFCode.{u} x
  have heδ : e ∈ jensen δ := hrcδ.pair_mem (θ.toZFCode_mem_jensen hδ) hxδ
  have heJ : e ∈ jensen ρ := jensen_subset_of_le hδle heδ
  have hyJ : y ∈ jensen ρ := hy.1
  have hex : ∃ y' ∈ jensen ρ, ∃ z ∈ jensen ρ, sat4AForm.{u}.Eval A (Fin.snoc (Fin.snoc
      ![ordListToTuple q, natZF.{u} 0, natZF.{u} 1, natZF.{u} 2, natZF.{u} 3,
        natZF.{u} 4, natZF.{u} 5, e] y') z) :=
    ⟨y, hyJ, (Classical.choose_spec exists_sat4A_formula.{u} hρ hA hqJ heJ hyJ).mpr
      ⟨θ, x, jensen_subset_of_le hδle hxδ, rfl, v, hvJ, hθv⟩⟩
  obtain ⟨y', ⟨hy'J, z, hzJ, hev⟩, _⟩ := unifDelta0A_exists_unique hρ sat4AForm.{u} hex
  obtain ⟨z', hz'J, hsat'⟩ := unifDelta0A_sound sat4AForm.{u} hzJ hev
  obtain ⟨θ', x', _, heEq, v', hv'J, hθ'v⟩ :=
    (Classical.choose_spec exists_sat4A_formula.{u} hρ hA hqJ heJ hy'J).mp ⟨z', hz'J, hsat'⟩
  obtain ⟨hcEq, hxEq⟩ := pair_inj.mp heEq
  have hθEq : θ' = θ := Delta0A.toZFCode_injective hcEq.symm
  subst hθEq; subst hxEq
  have hyEq : y' = y := hUniq y' hy'J ⟨v', hv'J, hθ'v⟩
  rw [hyEq] at hev
  exact ⟨e, heδ, z, hzJ, hev⟩

/-- Uniqueness of `reductDecForm` outputs for any parameter `pTup` and code `e`. -/
theorem reductDecForm_unique {ρ : Ordinal.{u}} {A : Set ZFSet.{u}}
    {pTup e y₁ y₂ z₁ z₂ : ZFSet.{u}} (hz₁ : z₁ ∈ jensen ρ) (hz₂ : z₂ ∈ jensen ρ)
    (h1 : reductDecForm.{u}.Eval A (Fin.snoc (Fin.snoc
      ![pTup, natZF.{u} 0, natZF.{u} 1, natZF.{u} 2,
        natZF.{u} 3, natZF.{u} 4, natZF.{u} 5, e] y₁) z₁))
    (h2 : reductDecForm.{u}.Eval A (Fin.snoc (Fin.snoc
      ![pTup, natZF.{u} 0, natZF.{u} 1, natZF.{u} 2,
        natZF.{u} 3, natZF.{u} 4, natZF.{u} 5, e] y₂) z₂)) :
    y₁ = y₂ :=
  unifDelta0A_unique sat4AForm.{u} hz₁ hz₂ h1 h2

/-! ### 2. Cofinal Maps, Regularity in $J_\beta$, and `singLevel` -/

/-- `f` encodes a single-valued function on `u` into `α` whose image is cofinal in `α`. -/
def IsCofinalMapOn (f u α : ZFSet.{u}) : Prop :=
  (∀ x ∈ u, ∀ y₁ ∈ α, ∀ y₂ ∈ α, pair x y₁ ∈ f → pair x y₂ ∈ f → y₁ = y₂) ∧
  (∀ ξ ∈ α, ∃ x ∈ u, ∃ ζ ∈ α, (ξ = ζ ∨ ξ ∈ ζ) ∧ pair x ζ ∈ f)

@[simp] theorem not_isCofinalMapOn_empty_dom {f α : ZFSet.{u}} (hα : ∃ ξ, ξ ∈ α) :
    ¬ IsCofinalMapOn f ∅ α := by
  intro h
  obtain ⟨ξ, hξ⟩ := hα
  obtain ⟨x, hx, _⟩ := h.2 ξ hξ
  exact notMem_empty x hx

theorem isD0_isCofinalMapOn :
    IsD0 3 (fun xs : Fin 3 → ZFSet.{u} ↦ IsCofinalMapOn (xs 0) (xs 1) (xs 2)) := by
  have h1 : IsD0 3 (fun xs : Fin 3 → ZFSet.{u} ↦
      ∀ x ∈ xs 1, ∀ y₁ ∈ xs 2, ∀ y₂ ∈ xs 2,
        pair x y₁ ∈ xs 0 → pair x y₂ ∈ xs 0 → y₁ = y₂) :=
    IsD0.bdAll 1 (IsD0.bdAll 3 (IsD0.bdAll 4
      (IsD0.imp (isD0_pair_mem.relabel ![2, 1, 3])
        (IsD0.imp (isD0_pair_mem.relabel ![2, 0, 3]) (IsD0.of_eq 1 0)))))
  have h2 : IsD0 3 (fun xs : Fin 3 → ZFSet.{u} ↦
      ∀ ξ ∈ xs 2, ∃ x ∈ xs 1, ∃ ζ ∈ xs 2, (ξ = ζ ∨ ξ ∈ ζ) ∧ pair x ζ ∈ xs 0) :=
    IsD0.bdAll 2 (IsD0.bdEx 2 (IsD0.bdEx 4
      (IsD0.and (IsD0.or (IsD0.of_eq 2 0) (IsD0.of_mem 2 0))
        (isD0_pair_mem.relabel ![1, 0, 3]))))
  exact IsD0.and h1 h2

/-- `α` is regular inside `jensen β`: no `f ∈ jensen β` defines a cofinal single-valued map
from any `u ∈ jensen α` into `α`. -/
def IsRegularInJensen (α β : Ordinal.{u}) : Prop :=
  ∀ u ∈ jensen α, ∀ f ∈ jensen β, ¬ IsCofinalMapOn f u α.toZFSet

@[simp] theorem isRegularInJensen_zero_right (α : Ordinal.{u}) :
    IsRegularInJensen α 0 := by
  intro _ _ f hf
  rw [jensen_zero] at hf
  exact (notMem_empty f hf).elim

theorem IsRegularInJensen.mono {α β₁ β₂ : Ordinal.{u}} (hle : β₁ ≤ β₂)
    (h : IsRegularInJensen α β₂) : IsRegularInJensen α β₁ :=
  fun u hu f hf ↦ h u hu f (jensen_subset_of_le hle hf)

private theorem mem_trans_pair_right {M x y : ZFSet.{u}} (hM : M.IsTransitive)
    (hp : pair x y ∈ M) : y ∈ M := by
  have h1 : ({x, y} : ZFSet.{u}) ∈ pair x y := by
    simp [ZFSet.pair]
  exact hM.mem_trans (by simp : y ∈ ({x, y} : ZFSet.{u})) (hM.mem_trans h1 hp)

theorem isRegularInJensen_of_omega0_mul_lt {α β : Ordinal.{u}}
    (hβ : Ordinal.omega0 * β < α) : IsRegularInJensen α β := by
  intro u _ f hf hCof
  have hmem : (Ordinal.omega0 * β).toZFSet ∈ α.toZFSet :=
    Ordinal.toZFSet_mem_toZFSet_iff.mpr hβ
  obtain ⟨x, _, ζ, hζα, hle, hpair⟩ := hCof.2 _ hmem
  have htr := isTransitive_jensen β
  have hζJ : ζ ∈ jensen β := mem_trans_pair_right htr (htr.mem_trans hpair hf)
  obtain ⟨η, _, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hζα
  have hηlt : η < Ordinal.omega0 * β := toZFSet_mem_jensen_iff.mp hζJ
  rcases hle with hEq | hLt
  · exact hηlt.ne (Ordinal.toZFSet_injective hEq).symm
  · exact (Ordinal.toZFSet_mem_toZFSet_iff.mp hLt).not_gt hηlt

theorem isRegularInJensen_of_isSuccLimit_omega0_mul {β : Ordinal.{u}}
    (hβ : IsSuccLimit β) : IsRegularInJensen (Ordinal.omega0 * β) β := by
  intro u hu f hf hCof
  rw [jensen_of_isSuccLimit hβ, mem_iUnion] at hf
  obtain ⟨⟨γ, hγβ⟩, hfγ⟩ := hf
  exact isRegularInJensen_of_omega0_mul_lt
    (mul_lt_mul_of_pos_left hγβ Ordinal.omega0_pos) u hu f hfγ hCof

theorem isRegularInJensen_of_le {α β : Ordinal.{u}} (hM : IsMultIndec α)
    (hβα : β ≤ α) : IsRegularInJensen α β := by
  rcases hβα.eq_or_lt with rfl | hlt
  · simpa [hM.omega0_mul_eq] using isRegularInJensen_of_isSuccLimit_omega0_mul hM.isSuccLimit
  · exact isRegularInJensen_of_omega0_mul_lt
      (hM.omega0_mul_eq ▸ mul_lt_mul_of_pos_left hlt Ordinal.omega0_pos)

/-- Under `V = L` (`jensenClass = Set.univ`), every `IsMultIndec` ordinal `α` strictly between
`κ.ord` and `(Order.succ κ).ord` is singularized at some successor level `jensen (β + 1)`. -/
theorem exists_not_isRegularInJensen_succ {κ α : Ordinal.{u}} {c : Cardinal.{u}}
    (hVL : jensenClass.{u} = Set.univ) (hκ : κ = c.ord)
    (h1 : κ < α) (h2 : α < (Order.succ c).ord) (hM : IsMultIndec α) :
    ∃ β : Ordinal.{u}, ¬ IsRegularInJensen α (β + 1) := by
  classical
  have hαcard : α.card ≤ c := Order.le_of_lt_succ (Cardinal.lt_ord.mp h2)
  have hmk : Cardinal.mk α.ToType ≤ Cardinal.mk κ.ToType := by
    have hA : Cardinal.mk α.ToType = α.card := by
      rw [← Ordinal.card_type (· < · : α.ToType → α.ToType → Prop), Ordinal.type_toType]
    have hK : Cardinal.mk κ.ToType = κ.card := by
      rw [← Ordinal.card_type (· < · : κ.ToType → κ.ToType → Prop), Ordinal.type_toType]
    rw [hA, hK, hκ, Cardinal.card_ord]
    exact hαcard
  obtain ⟨ι⟩ := (Cardinal.le_def _ _).mp hmk
  let f : ZFSet.{u} := (κ.toZFSet.prod α.toZFSet).sep (fun z ↦
    ∃ a : α.ToType,
      z = pair (Ordinal.ToType.mk.symm (ι a)).val.toZFSet (Ordinal.ToType.mk.symm a).val.toZFSet)
  have hfL : f ∈ jensenClass.{u} := by rw [hVL]; trivial
  obtain ⟨β, hfβ⟩ := mem_jensenClass_iff.mp hfL
  refine ⟨β, fun hReg ↦ hReg κ.toZFSet ?_ f (jensen_subset_of_le (Order.le_succ β) hfβ) ?_⟩
  · exact toZFSet_mem_jensen_iff.mpr (hM.omega0_mul_eq.symm ▸ h1)
  · constructor
    · intro x _ y₁ _ y₂ _ h1p h2p
      obtain ⟨_, a₁, hEq₁⟩ := mem_sep.mp h1p
      obtain ⟨_, a₂, hEq₂⟩ := mem_sep.mp h2p
      obtain ⟨hx₁, hy₁Eq⟩ := pair_inj.mp hEq₁
      obtain ⟨hx₂, hy₂Eq⟩ := pair_inj.mp hEq₂
      have hSubEq : Ordinal.ToType.mk.symm (ι a₁) = Ordinal.ToType.mk.symm (ι a₂) :=
        Subtype.ext (Ordinal.toZFSet_injective (hx₁.symm.trans hx₂))
      have haEq : a₁ = a₂ := ι.injective (Ordinal.ToType.mk.symm.injective hSubEq)
      rw [hy₁Eq, hy₂Eq, haEq]
    · intro ξ hξ
      obtain ⟨o, hoα, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hξ
      let a : α.ToType := Ordinal.ToType.mk ⟨o, hoα⟩
      let xOrd : Ordinal.{u} := (Ordinal.ToType.mk.symm (ι a)).val
      have hxκ : xOrd < κ := (Ordinal.ToType.mk.symm (ι a)).property
      have haOrd : (Ordinal.ToType.mk.symm a).val = o :=
        congrArg Subtype.val (Ordinal.ToType.mk.symm_apply_apply ⟨o, hoα⟩)
      refine ⟨xOrd.toZFSet, Ordinal.toZFSet_mem_toZFSet_iff.mpr hxκ,
        o.toZFSet, Ordinal.toZFSet_mem_toZFSet_iff.mpr hoα, Or.inl rfl, ?_⟩
      refine mem_sep.mpr ⟨pair_mem_prod.mpr
        ⟨Ordinal.toZFSet_mem_toZFSet_iff.mpr hxκ, Ordinal.toZFSet_mem_toZFSet_iff.mpr hoα⟩,
        a, by rw [haOrd]⟩

/-- The singularization level `singLevel α`: least ordinal `β` such that `α` is singular in
`jensen (β + 1)`. -/
noncomputable def singLevel (α : Ordinal.{u}) : Ordinal.{u} :=
  sInf {β : Ordinal.{u} | ¬ IsRegularInJensen α (β + 1)}

theorem singLevel_spec {α : Ordinal.{u}} (hM : IsMultIndec α)
    (hEx : ∃ β : Ordinal.{u}, ¬ IsRegularInJensen α (β + 1)) :
    ¬ IsRegularInJensen α (singLevel α + 1) ∧
    IsRegularInJensen α (singLevel α) ∧
    α ≤ singLevel α ∧
    0 < singLevel α ∧
    α ≤ Ordinal.omega0 * singLevel α := by
  have hMem : ¬ IsRegularInJensen α (singLevel α + 1) :=
    csInf_mem (s := {β : Ordinal.{u} | ¬ IsRegularInJensen α (β + 1)}) hEx
  have hMin : ∀ γ < singLevel α, IsRegularInJensen α (γ + 1) := fun γ hγ ↦ by
    by_contra hNot
    exact hγ.not_ge (csInf_le' hNot)
  have hReg : IsRegularInJensen α (singLevel α) := by
    rcases Ordinal.zero_or_succ_or_isSuccLimit (singLevel α) with h0 | ⟨γ, hγ⟩ | hLim
    · rw [h0]; exact isRegularInJensen_zero_right α
    · rw [← hγ, Order.succ_eq_add_one]
      exact hMin γ (hγ ▸ Order.lt_succ γ)
    · intro u hu f hf
      rw [jensen_of_isSuccLimit hLim, mem_iUnion] at hf
      obtain ⟨⟨γ, hγlt⟩, hfγ⟩ := hf
      exact hMin γ hγlt u hu f (jensen_subset_of_le (Order.le_succ γ) hfγ)
  have hαle : α ≤ singLevel α := by
    by_contra hlt
    have h1 : singLevel α + 1 < α := by
      rw [← Order.succ_eq_add_one]
      exact hM.isSuccLimit.succ_lt (lt_of_not_ge hlt)
    exact hMem (isRegularInJensen_of_le hM h1.le)
  have hβpos : 0 < singLevel α := (Ordinal.omega0_pos.trans hM.1).trans_le hαle
  have hαωβ : α ≤ Ordinal.omega0 * singLevel α :=
    hM.omega0_mul_eq.symm.le.trans (mul_le_mul_right hαle Ordinal.omega0)
  exact ⟨hMem, hReg, hαle, hβpos, hαωβ⟩

/-- **Regularity reflection when `α < ω * β`**: any $\Sigma_1$-elementary embedding
`π₀ : jensen β₀ ≺_{Σ₁} jensen β` sending `α₀ ↦ α` reflects `IsRegularInJensen`. -/
theorem isRegularInJensen_reflect_of_lt {α₀ α β₀ β : Ordinal.{u}} {π₀ : ZFSet.{u} → ZFSet.{u}}
    (hβ₀ : 0 < β₀) (hMα₀ : IsMultIndec α₀) (hMα : IsMultIndec α)
    (hα₀lt : α₀ < Ordinal.omega0 * β₀)
    (hπ₀ : IsSigma1EmbA β₀ ∅ β ∅ π₀) (hMap : π₀ α₀.toZFSet = α.toZFSet)
    (hReg : IsRegularInJensen α β) : IsRegularInJensen α₀ β₀ := by
  obtain ⟨φCof, hφCof⟩ := Delta0A.exists_delta0A_of_isD0 isD0_isCofinalMapOn.{u}
  intro u₀ hu₀ f₀ hf₀ hCof
  have hu₀S : u₀ ∈ sStage α₀ := by rwa [← hMα₀.omega0_mul_eq, sStage_omega0_mul]
  rw [sStage_of_isSuccLimit hMα₀.isSuccLimit, mem_iUnion] at hu₀S
  obtain ⟨⟨ν, hνα₀⟩, hu₀ν⟩ := hu₀S
  have hνβ₀ : ν < Ordinal.omega0 * β₀ := hνα₀.trans hα₀lt
  have hνJ : ν.toZFSet ∈ jensen β₀ := toZFSet_mem_jensen_iff.mpr hνβ₀
  have hSJ : sStage ν ∈ jensen β₀ := (sStage_sOrder_mem_jensen hνβ₀).1
  have hFJ : sOrdSeq ν ∈ jensen β₀ := sOrdSeq_mem_jensen hνβ₀
  have hRJ : sOrder ν ∈ jensen β₀ := (sStage_sOrder_mem_jensen hνβ₀).2
  have hu₀β₀ : u₀ ∈ jensen β₀ := (isTransitive_jensen β₀).mem_trans hu₀ν hSJ
  have hα₀J : α₀.toZFSet ∈ jensen β₀ := toZFSet_mem_jensen_iff.mpr hα₀lt
  have hStage1 : d0AIsStagePair.{u}.Eval ∅ ![ν.toZFSet, sOrdSeq ν, sStage ν, sOrder ν] :=
    (eval_d0A_isStagePair ∅).mpr ⟨ν, rfl, rfl, rfl, rfl⟩
  have hStage2 : d0AIsStagePair.{u}.Eval ∅
      ![π₀ ν.toZFSet, π₀ (sOrdSeq ν), π₀ (sStage ν), π₀ (sOrder ν)] := by
    have hcomp : π₀ ∘ ![ν.toZFSet, sOrdSeq ν, sStage ν, sOrder ν] =
        ![π₀ ν.toZFSet, π₀ (sOrdSeq ν), π₀ (sStage ν), π₀ (sOrder ν)] :=
      funext fun i ↦ by match i with | 0 => rfl | 1 => rfl | 2 => rfl | 3 => rfl
    rw [← hcomp]
    exact (hπ₀.eval_delta0 hβ₀ d0AIsStagePair fun i ↦ by
      match i with | 0 => exact hνJ | 1 => exact hFJ | 2 => exact hSJ | 3 => exact hRJ).mp hStage1
  obtain ⟨ν', hν'Eq, _, hS'Eq, _⟩ := (eval_d0A_isStagePair ∅).mp hStage2
  have hν'α : ν' < α := by
    have h1 : ν.toZFSet ∈ α₀.toZFSet := Ordinal.toZFSet_mem_toZFSet_iff.mpr hνα₀
    have h2 : π₀ ν.toZFSet ∈ π₀ α₀.toZFSet := (hπ₀.mem_iff hβ₀ hνJ hα₀J).mp h1
    rw [hν'Eq, hMap] at h2
    exact Ordinal.toZFSet_mem_toZFSet_iff.mp h2
  have hπu₀α : π₀ u₀ ∈ jensen α := by
    have h1 : π₀ u₀ ∈ π₀ (sStage ν) := (hπ₀.mem_iff hβ₀ hu₀β₀ hSJ).mp hu₀ν
    rw [hS'Eq] at h1
    exact sStage_omega0_mul α ▸ sStage_subset_of_le (hMα.omega0_mul_eq.symm ▸ hν'α.le) h1
  have hCof2 : IsCofinalMapOn (π₀ f₀) (π₀ u₀) α.toZFSet := by
    rw [← hMap]
    have h1 : φCof.Eval ∅ ![f₀, u₀, α₀.toZFSet] := (hφCof ∅ ![f₀, u₀, α₀.toZFSet]).mpr hCof
    have hcomp : π₀ ∘ ![f₀, u₀, α₀.toZFSet] = ![π₀ f₀, π₀ u₀, π₀ α₀.toZFSet] :=
      funext fun i ↦ by match i with | 0 => rfl | 1 => rfl | 2 => rfl
    have h2 : φCof.Eval ∅ ![π₀ f₀, π₀ u₀, π₀ α₀.toZFSet] := by
      rw [← hcomp]
      exact (hπ₀.eval_delta0 hβ₀ φCof fun i ↦ by
        match i with | 0 => exact hf₀ | 1 => exact hu₀β₀ | 2 => exact hα₀J).mp h1
    exact (hφCof ∅ ![π₀ f₀, π₀ u₀, π₀ α₀.toZFSet]).mp h2
  exact hReg (π₀ u₀) hπu₀α (π₀ f₀) (hπ₀.1 f₀ hf₀) hCof2

/-! ### 3. Singularization Reduct, Master Boundedness, and Branch 0 -/

/-- `α` is $\Sigma_1(A)$-singular over `⟨jensen ρ, A⟩`: there exist `δ < α` and a finite list `q`
of ordinals `< ω * ρ` such that `StrictHullA ρ A (δ ∪ q) ∩ α` is cofinal in `α`. -/
def IsSigma1SingA (ρ : Ordinal.{u}) (A : Set ZFSet.{u}) (α : Ordinal.{u}) : Prop :=
  ∃ (δ : Ordinal.{u}) (q : List Ordinal.{u}),
    δ < α ∧ (∀ o ∈ q, o < Ordinal.omega0 * ρ) ∧
    ∀ ξ < α, ∃ η < α, ξ ≤ η ∧
      η.toZFSet ∈ StrictHullA ρ A
        ({z : ZFSet.{u} | ∃ ζ < δ, z = ζ.toZFSet} ∪
          {z : ZFSet.{u} | ∃ o ∈ q, z = o.toZFSet})

@[simp] theorem not_isSigma1SingA_zero_right (ρ : Ordinal.{u}) (A : Set ZFSet.{u}) :
    ¬ IsSigma1SingA ρ A 0 := by
  rintro ⟨δ, _, hδ, _⟩
  exact not_lt_zero hδ

private theorem isD0_eq_masterTriple :
    IsD0 6 (fun xs : Fin 6 → ZFSet.{u} ↦
      xs 0 = pair (xs 1) (pair (xs 2) (pair (pair (xs 3) (xs 4)) (xs 5)))) := by
  have h1 := IsD0.bdEx_eq_pair (n := 6) 0 <| (IsD0.of_eq 0 3).and <|
    IsD0.bdEx_eq_pair 1 <| (IsD0.of_eq 0 6).and <|
      IsD0.bdEx_eq_pair 1 <| (IsD0.of_eq 1 11).and <|
        isD0_eq_pair.relabel ![0, 9, 10]
  refine h1.congr fun xs ↦ ?_
  constructor
  · intro hEq
    exact ⟨xs 1, pair (xs 2) (pair (pair (xs 3) (xs 4)) (xs 5)), hEq, rfl,
      xs 2, pair (pair (xs 3) (xs 4)) (xs 5), rfl, rfl,
      pair (xs 3) (xs 4), xs 5, rfl, rfl, rfl⟩
  · rintro ⟨a₁, p₁, h0, ha₁, a₂, p₂, hp₁, ha₂, p₃, a₅, hp₂, ha₅, hp₃⟩
    change a₁ = xs 1 at ha₁
    change p₁ = pair a₂ p₂ at hp₁
    change a₂ = xs 2 at ha₂
    change p₂ = pair p₃ a₅ at hp₂
    change a₅ = xs 5 at ha₅
    change p₃ = pair (xs 3) (xs 4) at hp₃
    rw [h0, ha₁, hp₁, ha₂, hp₂, ha₅, hp₃]

/-- **Existence of the singularization reduct**: whenever `α` (`IsMultIndec α`, `α ≤ ω * β`)
is singular in `jensen (β + 1)`, some finite reduct `(reductTower β k)` already
$\Sigma_1$-singularizes `α`. -/
theorem exists_isSigma1SingA_reductTower {α β : Ordinal.{u}}
    (hM : IsMultIndec α) (hβ : 0 < β) (hαβ : α ≤ Ordinal.omega0 * β)
    (hSing : ¬ IsRegularInJensen α (β + 1)) :
    ∃ k : ℕ, IsSigma1SingA (reductTower β k).1 (reductTower β k).2 α := by
  classical
  have hExCof : ∃ u ∈ jensen α, ∃ f ∈ jensen (β + 1), IsCofinalMapOn f u α.toZFSet := by
    by_contra hNo; push Not at hNo; exact hSing hNo
  obtain ⟨u, huα, f, hf, hCof⟩ := hExCof
  obtain ⟨k, c, a, hc, ha, hMC⟩ := exists_masterCode_mem_of_mem_jensen_succ hβ hf
  set m := k + 1
  set ρm := (reductTower β m).1
  set Am := (reductTower β m).2
  have hρm_pos : 0 < ρm := reductTower_pos hβ m
  by_cases hDrop : Ordinal.omega0 * ρm < α
  · have hExDrop : ∃ j : ℕ, Ordinal.omega0 * (reductTower β j).1 < α := ⟨m, hDrop⟩
    have hj_spec : Ordinal.omega0 * (reductTower β (Nat.find hExDrop)).1 < α :=
      Nat.find_spec hExDrop
    rcases hj_eq : Nat.find hExDrop with _ | j
    · rw [hj_eq, reductTower_zero] at hj_spec
      exact False.elim (hj_spec.not_ge hαβ)
    · rw [hj_eq] at hj_spec
      have hj_le : α ≤ Ordinal.omega0 * (reductTower β j).1 :=
        not_lt.mp (Nat.find_min hExDrop (hj_eq ▸ Nat.lt_succ_self j))
      set ρj := (reductTower β j).1
      set Aj := (reductTower β j).2
      have hρj_pos : 0 < ρj := reductTower_pos hβ j
      have hρj1_eq : (reductTower β (j + 1)).1 = reductOrd ρj Aj := rfl
      have hpSpec := reductParam_spec (reductTower_hasParam hβ j)
      refine ⟨j, Ordinal.omega0 * reductOrd ρj Aj, reductParam ρj Aj,
        hρj1_eq ▸ hj_spec, hpSpec.2.1, fun ξ hξ ↦ ⟨ξ, hξ, le_rfl, ?_⟩⟩
      have hξJ : ξ.toZFSet ∈ jensen ρj := toZFSet_mem_jensen_iff.mpr (hξ.trans_le hj_le)
      have hIn1 := hpSpec.2.2 ξ.toZFSet hξJ
      have hSub : ({z | z ∈ jensen (reductOrd ρj Aj)} ∪
          {z | ∃ o ∈ reductParam ρj Aj, z = o.toZFSet}) ⊆
          StrictHullA ρj Aj ({z | ∃ ζ < Ordinal.omega0 * reductOrd ρj Aj, z = ζ.toZFSet} ∪
            {z | ∃ o ∈ reductParam ρj Aj, z = o.toZFSet}) := by
        rintro z (hzJ | ⟨o, ho, rfl⟩)
        · exact strictHullA_mono Set.subset_union_left
            (jensen_subset_strictHullA_ords hρj_pos (reductOrd_le hρj_pos) z hzJ)
        · exact subset_strictHullA hρj_pos (Or.inr ⟨o, ho, rfl⟩)
            (toZFSet_mem_jensen_iff.mpr (hpSpec.2.1 o ho))
      exact strictHullA_idem hρj_pos ▸ strictHullA_mono hSub hIn1
  · have hαle : α ≤ Ordinal.omega0 * ρm := not_lt.mp hDrop
    rw [jensen_of_isSuccLimit hM.isSuccLimit, mem_iUnion] at huα
    obtain ⟨⟨δ₁, hδ₁α⟩, huδ₁⟩ := huα
    have hδlt : Ordinal.omega0 * δ₁ < α := hM.2 hM.1 hδ₁α
    have hδ₁leρm : δ₁ ≤ ρm := by
      have h1 : Ordinal.omega0 * δ₁ ≤ Ordinal.omega0 * ρm := hδlt.le.trans hαle
      by_contra hgt
      exact h1.not_gt (mul_lt_mul_of_pos_left (lt_of_not_ge hgt) Ordinal.omega0_pos)
    obtain ⟨qc, hqclt, hqcHull⟩ := exists_ordList_strictHullA (A := Am) hρm_pos hc
    obtain ⟨qa, hqalt, hqaHull⟩ := exists_ordList_strictHullA (A := Am) hρm_pos ha
    obtain ⟨φT, hφT⟩ := Delta0A.exists_delta0A_of_isD0 isD0_eq_masterTriple.{u}
    have h0lt : (0 : Ordinal.{u}) < Ordinal.omega0 * ρm := mul_pos Ordinal.omega0_pos hρm_pos
    have hrcm := isRudClosedSet_jensen_of_pos hρm_pos
    have htrm := isTransitive_jensen ρm
    rcases hαle.eq_or_lt with hαEq | hαLt
    · let q : List Ordinal.{u} := qc ++ qa ++ [0]
      have hqlt : ∀ o ∈ q, o < Ordinal.omega0 * ρm := by
        intro o ho
        simp only [q, List.mem_append, List.mem_singleton] at ho
        rcases ho with (h | h) | rfl
        · exact hqclt o h
        · exact hqalt o h
        · exact h0lt
      let X : Set ZFSet.{u} := {z | ∃ ζ < Ordinal.omega0 * δ₁, z = ζ.toZFSet} ∪
        {z | ∃ o ∈ q, z = o.toZFSet}
      have hcH : c ∈ StrictHullA ρm Am X :=
        strictHullA_mono (by rintro z ⟨o, ho, rfl⟩; exact Or.inr ⟨o, by simp [q, ho], rfl⟩) hqcHull
      have haH : a ∈ StrictHullA ρm Am X :=
        strictHullA_mono (by rintro z ⟨o, ho, rfl⟩; exact Or.inr ⟨o, by simp [q, ho], rfl⟩) hqaHull
      have h0H : (∅ : ZFSet.{u}) ∈ StrictHullA ρm Am X :=
        subset_strictHullA hρm_pos
          (Or.inr ⟨0, by simp [q], Ordinal.toZFSet_zero.symm⟩)
          (Ordinal.toZFSet_zero ▸ toZFSet_mem_jensen_iff.mpr h0lt)
      let ψ : Delta0A 6 :=
        (d0AIsOrdinal.mapVars ![4]).and
          ((φT.mapVars ![5, 0, 1, 3, 4, 2]).and (Delta0A.pred 5))
      have hψ : ∀ x y z : ZFSet.{u},
          ψ.Eval Am (Fin.snoc (Fin.snoc ![c, a, ∅, x] y) z) ↔
            y.IsOrdinal ∧ z = pair c (pair a (pair (pair x y) ∅)) ∧ z ∈ Am := by
        intro x y z
        simp only [ψ, Delta0A.eval_and, Delta0A.mapVars_eval, Delta0A.eval_pred]
        have h1 : Fin.snoc (Fin.snoc ![c, a, ∅, x] y) z ∘ ![4] = ![y] :=
          funext fun i ↦ by match i with | 0 => rfl
        have h2 : Fin.snoc (Fin.snoc ![c, a, ∅, x] y) z ∘ ![5, 0, 1, 3, 4, 2] =
            ![z, c, a, x, y, ∅] := funext fun i ↦ by
          match i with | 0 => rfl | 1 => rfl | 2 => rfl | 3 => rfl | 4 => rfl | 5 => rfl
        rw [h1, h2, eval_d0A_isOrdinal, hφT]
        rfl
      refine ⟨m, Ordinal.omega0 * δ₁, q, hδlt, hqlt, fun ξ hξ ↦ ?_⟩
      obtain ⟨x, hxu, ζ, hζα, hle, hpair⟩ :=
        hCof.2 ξ.toZFSet (Ordinal.toZFSet_mem_toZFSet_iff.mpr hξ)
      obtain ⟨η, hηα, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hζα
      have hxδ₁ : x ∈ jensen δ₁ := (isTransitive_jensen δ₁).mem_trans hxu huδ₁
      have hxJ : x ∈ jensen ρm := jensen_subset_of_le hδ₁leρm hxδ₁
      have hxH : x ∈ StrictHullA ρm Am X :=
        strictHullA_mono Set.subset_union_left
          (jensen_subset_strictHullA_ords hρm_pos hδ₁leρm x hxδ₁)
      have hηJ : η.toZFSet ∈ jensen ρm := toZFSet_mem_jensen_iff.mpr (hηα.trans_le hαle)
      have hpJ : pair x η.toZFSet ∈ jensen ρm := hrcm.pair_mem hxJ hηJ
      have hzJ : pair c (pair a (pair (pair x η.toZFSet) ∅)) ∈ jensen ρm :=
        hrcm.pair_mem hc (hrcm.pair_mem ha (hrcm.pair_mem hpJ hrcm.empty_mem))
      have hzA : pair c (pair a (pair (pair x η.toZFSet) ∅)) ∈ Am := (hMC _ hpJ).mp hpair
      have hex : ∃ y ∈ jensen ρm, ∃ z ∈ jensen ρm,
          ψ.Eval Am (Fin.snoc (Fin.snoc ![c, a, ∅, x] y) z) :=
        ⟨η.toZFSet, hηJ, _, hzJ, (hψ _ _ _).mpr ⟨isOrdinal_toZFSet η, rfl, hzA⟩⟩
      obtain ⟨y, ⟨hyJ, w, hwJ, hev⟩, _⟩ := unifDelta0A_exists_unique hρm_pos ψ hex
      obtain ⟨z, _, hψz⟩ := unifDelta0A_sound ψ hwJ hev
      obtain ⟨hyOrd, rfl, hzA'⟩ := (hψ x y z).mp hψz
      have hyα : y ∈ α.toZFSet := by
        rw [hαEq, ← sep_isOrdinal_jensen ρm]
        exact mem_sep.mpr ⟨hyJ, hyOrd⟩
      have hxyf : pair x y ∈ f := (hMC _ (hrcm.pair_mem hxJ hyJ)).mpr hzA'
      have hyEq : y = η.toZFSet := hCof.1 x hxu y hyα η.toZFSet hζα hxyf hpair
      rw [hyEq] at hyJ hev
      have hIn : η.toZFSet ∈ StrictHullA ρm Am (StrictHullA ρm Am X) :=
        ⟨hyJ, 4, ψ, ![c, a, ∅, x], fun i ↦ by
          match i with
          | 0 => exact ⟨hcH, hc⟩
          | 1 => exact ⟨haH, ha⟩
          | 2 => exact ⟨h0H, hrcm.empty_mem⟩
          | 3 => exact ⟨hxH, hxJ⟩, w, hwJ, hev⟩
      refine ⟨η, hηα, ?_, strictHullA_idem hρm_pos ▸ hIn⟩
      rcases hle with hEq | hLt
      · exact (Ordinal.toZFSet_injective hEq).le
      · exact (Ordinal.toZFSet_mem_toZFSet_iff.mp hLt).le
    · let q : List Ordinal.{u} := qc ++ qa ++ [0, α]
      have hqlt : ∀ o ∈ q, o < Ordinal.omega0 * ρm := by
        intro o ho
        simp only [q, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ho
        rcases ho with (h | h) | rfl | rfl
        · exact hqclt o h
        · exact hqalt o h
        · exact h0lt
        · exact hαLt
      let X : Set ZFSet.{u} := {z | ∃ ζ < Ordinal.omega0 * δ₁, z = ζ.toZFSet} ∪
        {z | ∃ o ∈ q, z = o.toZFSet}
      have hcH : c ∈ StrictHullA ρm Am X :=
        strictHullA_mono (by rintro z ⟨o, ho, rfl⟩; exact Or.inr ⟨o, by simp [q, ho], rfl⟩) hqcHull
      have haH : a ∈ StrictHullA ρm Am X :=
        strictHullA_mono (by rintro z ⟨o, ho, rfl⟩; exact Or.inr ⟨o, by simp [q, ho], rfl⟩) hqaHull
      have h0H : (∅ : ZFSet.{u}) ∈ StrictHullA ρm Am X :=
        subset_strictHullA hρm_pos
          (Or.inr ⟨0, by simp [q], Ordinal.toZFSet_zero.symm⟩)
          (Ordinal.toZFSet_zero ▸ toZFSet_mem_jensen_iff.mpr h0lt)
      have hαJ : α.toZFSet ∈ jensen ρm := toZFSet_mem_jensen_iff.mpr hαLt
      have hαH : α.toZFSet ∈ StrictHullA ρm Am X :=
        subset_strictHullA hρm_pos (Or.inr ⟨α, by simp [q], rfl⟩) hαJ
      let ψ : Delta0A 7 :=
        (Delta0A.mem 5 2).and ((φT.mapVars ![6, 0, 1, 4, 5, 3]).and (Delta0A.pred 6))
      have hψ : ∀ x y z : ZFSet.{u},
          ψ.Eval Am (Fin.snoc (Fin.snoc ![c, a, α.toZFSet, ∅, x] y) z) ↔
            y ∈ α.toZFSet ∧ z = pair c (pair a (pair (pair x y) ∅)) ∧ z ∈ Am := by
        intro x y z
        simp only [ψ, Delta0A.eval_and, Delta0A.eval_mem, Delta0A.mapVars_eval, Delta0A.eval_pred]
        have h2 : Fin.snoc (Fin.snoc ![c, a, α.toZFSet, ∅, x] y) z ∘ ![6, 0, 1, 4, 5, 3] =
            ![z, c, a, x, y, ∅] := funext fun i ↦ by
          match i with | 0 => rfl | 1 => rfl | 2 => rfl | 3 => rfl | 4 => rfl | 5 => rfl
        rw [h2, hφT]
        rfl
      refine ⟨m, Ordinal.omega0 * δ₁, q, hδlt, hqlt, fun ξ hξ ↦ ?_⟩
      obtain ⟨x, hxu, ζ, hζα, hle, hpair⟩ :=
        hCof.2 ξ.toZFSet (Ordinal.toZFSet_mem_toZFSet_iff.mpr hξ)
      obtain ⟨η, hηα, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hζα
      have hxδ₁ : x ∈ jensen δ₁ := (isTransitive_jensen δ₁).mem_trans hxu huδ₁
      have hxJ : x ∈ jensen ρm := jensen_subset_of_le hδ₁leρm hxδ₁
      have hxH : x ∈ StrictHullA ρm Am X :=
        strictHullA_mono Set.subset_union_left
          (jensen_subset_strictHullA_ords hρm_pos hδ₁leρm x hxδ₁)
      have hηJ : η.toZFSet ∈ jensen ρm := toZFSet_mem_jensen_iff.mpr (hηα.trans_le hαle)
      have hpJ : pair x η.toZFSet ∈ jensen ρm := hrcm.pair_mem hxJ hηJ
      have hzJ : pair c (pair a (pair (pair x η.toZFSet) ∅)) ∈ jensen ρm :=
        hrcm.pair_mem hc (hrcm.pair_mem ha (hrcm.pair_mem hpJ hrcm.empty_mem))
      have hzA : pair c (pair a (pair (pair x η.toZFSet) ∅)) ∈ Am := (hMC _ hpJ).mp hpair
      have hex : ∃ y ∈ jensen ρm, ∃ z ∈ jensen ρm,
          ψ.Eval Am (Fin.snoc (Fin.snoc ![c, a, α.toZFSet, ∅, x] y) z) :=
        ⟨η.toZFSet, hηJ, _, hzJ, (hψ _ _ _).mpr ⟨hζα, rfl, hzA⟩⟩
      obtain ⟨y, ⟨hyJ, w, hwJ, hev⟩, _⟩ := unifDelta0A_exists_unique hρm_pos ψ hex
      obtain ⟨z, _, hψz⟩ := unifDelta0A_sound ψ hwJ hev
      obtain ⟨hyα, rfl, hzA'⟩ := (hψ x y z).mp hψz
      have hxyf : pair x y ∈ f := (hMC _ (hrcm.pair_mem hxJ hyJ)).mpr hzA'
      have hyEq : y = η.toZFSet := hCof.1 x hxu y hyα η.toZFSet hζα hxyf hpair
      rw [hyEq] at hyJ hev
      have hIn : η.toZFSet ∈ StrictHullA ρm Am (StrictHullA ρm Am X) :=
        ⟨hyJ, 5, ψ, ![c, a, α.toZFSet, ∅, x], fun i ↦ by
          match i with
          | 0 => exact ⟨hcH, hc⟩
          | 1 => exact ⟨haH, ha⟩
          | 2 => exact ⟨hαH, hαJ⟩
          | 3 => exact ⟨h0H, hrcm.empty_mem⟩
          | 4 => exact ⟨hxH, hxJ⟩, w, hwJ, hev⟩
      refine ⟨η, hηα, ?_, strictHullA_idem hρm_pos ▸ hIn⟩
      rcases hle with hEq | hLt
      · exact (Ordinal.toZFSet_injective hEq).le
      · exact (Ordinal.toZFSet_mem_toZFSet_iff.mp hLt).le

/-- Least reduct index `n` of `reductTower β` at which `α` becomes $\Sigma_1$-singular. -/
noncomputable def singReductOf (β α : Ordinal.{u}) : ℕ := by
  classical
  exact if h : ∃ k : ℕ, IsSigma1SingA (reductTower β k).1 (reductTower β k).2 α
    then Nat.find h else 0

/-- Canonical singularization reduct index `singReduct α := singReductOf (singLevel α) α`. -/
noncomputable def singReduct (α : Ordinal.{u}) : ℕ :=
  singReductOf (singLevel α) α

theorem singReductOf_spec {β α : Ordinal.{u}}
    (hEx : ∃ k : ℕ, IsSigma1SingA (reductTower β k).1 (reductTower β k).2 α) :
    IsSigma1SingA (reductTower β (singReductOf β α)).1
      (reductTower β (singReductOf β α)).2 α ∧
    ∀ j < singReductOf β α,
      ¬ IsSigma1SingA (reductTower β j).1 (reductTower β j).2 α := by
  classical
  simp only [singReductOf, hEx, ↓reduceDIte]
  exact ⟨Nat.find_spec hEx, fun j hj ↦ Nat.find_min hEx hj⟩

/-- **Master Boundedness Lemma**: for every `j < singReductOf β α`, every `δ < α`, and every
finite list `q` of ordinals `< ω * ρ_j`, the hull `StrictHullA ρ_j A_j (δ ∪ q) ∩ α` is bounded
strictly below `α`. -/
theorem master_boundedness {β α : Ordinal.{u}}
    (hEx : ∃ k : ℕ, IsSigma1SingA (reductTower β k).1 (reductTower β k).2 α)
    {j : ℕ} (hj : j < singReductOf β α) {δ : Ordinal.{u}} (hδ : δ < α)
    {q : List Ordinal.{u}} (hq : ∀ o ∈ q, o < Ordinal.omega0 * (reductTower β j).1) :
    ∃ θ < α, ∀ η < α,
      η.toZFSet ∈ StrictHullA (reductTower β j).1 (reductTower β j).2
        ({z : ZFSet.{u} | ∃ ζ < δ, z = ζ.toZFSet} ∪
          {z : ZFSet.{u} | ∃ o ∈ q, z = o.toZFSet}) → η < θ := by
  have hNot := (singReductOf_spec hEx).2 j hj
  by_contra hNo
  push Not at hNo
  exact hNot ⟨δ, q, hδ, hq, fun θ hθ ↦ by
    obtain ⟨η, hη, hIn, hle⟩ := hNo θ hθ
    exact ⟨η, hη, hle, hIn⟩⟩

/-- For every `j ≤ singReductOf β α`, we still have `α ≤ ω * (reductTower β j).1`. -/
theorem le_omega0_mul_reductTower_of_le_singReductOf {β α : Ordinal.{u}}
    (hβ : 0 < β) (hαβ : α ≤ Ordinal.omega0 * β)
    (hEx : ∃ k : ℕ, IsSigma1SingA (reductTower β k).1 (reductTower β k).2 α) :
    ∀ j ≤ singReductOf β α, α ≤ Ordinal.omega0 * (reductTower β j).1 := by
  intro j
  induction j with
  | zero => intro _; simpa [reductTower_zero] using hαβ
  | succ j ih =>
    intro hj1
    have hjlt : j < singReductOf β α := Nat.lt_of_succ_le hj1
    have hαj : α ≤ Ordinal.omega0 * (reductTower β j).1 := ih hjlt.le
    by_contra hDrop
    have hDrop' : Ordinal.omega0 * (reductTower β (j + 1)).1 < α := lt_of_not_ge hDrop
    set ρj := (reductTower β j).1
    set Aj := (reductTower β j).2
    have hρj_pos : 0 < ρj := reductTower_pos hβ j
    have hpSpec := reductParam_spec (reductTower_hasParam hβ j)
    have hSingJ : IsSigma1SingA ρj Aj α := by
      refine ⟨Ordinal.omega0 * reductOrd ρj Aj, reductParam ρj Aj, hDrop', hpSpec.2.1,
        fun ξ hξ ↦ ⟨ξ, hξ, le_rfl, ?_⟩⟩
      have hIn1 := hpSpec.2.2 ξ.toZFSet (toZFSet_mem_jensen_iff.mpr (hξ.trans_le hαj))
      have hSub : ({z | z ∈ jensen (reductOrd ρj Aj)} ∪
          {z | ∃ o ∈ reductParam ρj Aj, z = o.toZFSet}) ⊆
          StrictHullA ρj Aj ({z | ∃ ζ < Ordinal.omega0 * reductOrd ρj Aj, z = ζ.toZFSet} ∪
            {z | ∃ o ∈ reductParam ρj Aj, z = o.toZFSet}) := by
        rintro z (hzJ | ⟨o, ho, rfl⟩)
        · exact strictHullA_mono Set.subset_union_left
            (jensen_subset_strictHullA_ords hρj_pos (reductOrd_le hρj_pos) z hzJ)
        · exact subset_strictHullA hρj_pos (Or.inr ⟨o, ho, rfl⟩)
            (toZFSet_mem_jensen_iff.mpr (hpSpec.2.1 o ho))
      exact strictHullA_idem hρj_pos ▸ strictHullA_mono hSub hIn1
    exact (singReductOf_spec hEx).2 j hjlt hSingJ

/-- **Projectum upper bound**: whenever `α` (`IsMultIndec α`) is regular in `jensen β` and
$\Sigma_1$-singular over `(reductTower β k)`, we have `ω * reductOrd ρ_k A_k ≤ α`. -/
theorem omega0_mul_reductOrd_le_of_isSigma1SingA {α β : Ordinal.{u}}
    (hM : IsMultIndec α) (hβ : 0 < β) (hReg : IsRegularInJensen α β) (k : ℕ)
    (hSing : IsSigma1SingA (reductTower β k).1 (reductTower β k).2 α) :
    Ordinal.omega0 * reductOrd (reductTower β k).1 (reductTower β k).2 ≤ α := by
  set ρ := (reductTower β k).1
  set A := (reductTower β k).2
  have hρpos : 0 < ρ := reductTower_pos hβ k
  have hAam : IsAmenable ρ A := reductTower_amenable hβ k
  have hρleβ : ρ ≤ β := reductTower_le hβ (Nat.zero_le k)
  by_contra hgt
  have hαlt : α < Ordinal.omega0 * reductOrd ρ A := lt_of_not_ge hgt
  have hαltRed : α < reductOrd ρ A := by
    by_contra hge
    have h1 : Ordinal.omega0 * reductOrd ρ A ≤ α :=
      hM.omega0_mul_eq ▸ mul_le_mul_right (not_lt.mp hge) Ordinal.omega0
    exact hαlt.not_ge h1
  obtain ⟨δ, q, hδα, hqlt, hCof⟩ := hSing
  let δ₁ : Ordinal.{u} := δ + 1
  have hδ₁pos : 0 < δ₁ := by
    change 0 < δ + 1; rw [← Order.succ_eq_add_one]; exact Order.bot_lt_succ δ
  have hδ₁α : δ₁ < α := by
    change δ + 1 < α; rw [← Order.succ_eq_add_one]; exact hM.isSuccLimit.succ_lt hδα
  have hδ₁leρ : δ₁ ≤ ρ := (hδ₁α.trans hαltRed).le.trans (reductOrd_le hρpos)
  let u : ZFSet.{u} := jensen δ₁
  have huα : u ∈ jensen α := jensen_mem_of_lt hδ₁α
  have huRed : u ∈ jensen (reductOrd ρ A) := jensen_mem_of_lt (hδ₁α.trans hαltRed)
  have hαRed : α.toZFSet ∈ jensen (reductOrd ρ A) := toZFSet_mem_jensen_iff.mpr hαlt
  have hURed : u.prod α.toZFSet ∈ jensen (reductOrd ρ A) :=
    (isRudClosedSet_jensen_of_pos (reductOrd_pos hρpos)).prod_mem huRed hαRed
  have hqJ : ordListToTuple q ∈ jensen ρ := ordListToTuple_mem_jensen hρpos hqlt
  have hNatMem : ∀ n : ℕ, natZF.{u} n ∈ jensen ρ := fun n ↦
    toZFSet_mem_jensen_iff.mpr
      ((Ordinal.natCast_lt_omega0 n).trans_le
        (le_mul_of_one_le_right zero_le (Order.one_le_iff_pos.mpr hρpos)))
  let ps : Fin 9 → ZFSet.{u} :=
    ![u, α.toZFSet, ordListToTuple q, natZF.{u} 0, natZF.{u} 1, natZF.{u} 2,
      natZF.{u} 3, natZF.{u} 4, natZF.{u} 5]
  have hpsJ : ∀ i : Fin 9, ps i ∈ jensen ρ := fun i ↦ match i with
    | 0 => jensen_subset_of_le (reductOrd_le hρpos) huRed
    | 1 => jensen_subset_of_le (reductOrd_le hρpos) hαRed
    | 2 => hqJ
    | 3 => hNatMem 0
    | 4 => hNatMem 1
    | 5 => hNatMem 2
    | 6 => hNatMem 3
    | 7 => hNatMem 4
    | 8 => hNatMem 5
  let φB : Delta0A 11 :=
    Delta0A.bdEx (0 : Fin 11) (Delta0A.bdEx (1 : Fin 12)
      ((d0AEqPair.mapVars ![(9 : Fin 13), 11, 12]).and
        (reductDecForm.{u}.mapVars ![(2 : Fin 13), 3, 4, 5, 6, 7, 8, 11, 12, 10])))
  have hφB : ∀ p z : ZFSet.{u},
      φB.Eval A (Fin.snoc (Fin.snoc ps p) z) ↔
        ∃ e ∈ u, ∃ y ∈ α.toZFSet, p = pair e y ∧
          reductDecForm.{u}.Eval A (Fin.snoc (Fin.snoc
            ![ordListToTuple q, natZF.{u} 0, natZF.{u} 1, natZF.{u} 2,
              natZF.{u} 3, natZF.{u} 4, natZF.{u} 5, e] y) z) := by
    intro p z
    simp only [φB, Delta0A.eval_bdEx, Delta0A.eval_and, Delta0A.mapVars_eval]
    refine exists_congr fun e ↦ and_congr_right fun _ ↦
      exists_congr fun y ↦ and_congr_right fun _ ↦ ?_
    have h1 : Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc ps p) z) e) y ∘ ![(9 : Fin 13), 11, 12] =
        ![p, e, y] := funext fun i ↦ by match i with | 0 => rfl | 1 => rfl | 2 => rfl
    have h2 : Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc ps p) z) e) y ∘
        ![(2 : Fin 13), 3, 4, 5, 6, 7, 8, 11, 12, 10] =
        Fin.snoc (Fin.snoc ![ordListToTuple q, natZF.{u} 0, natZF.{u} 1, natZF.{u} 2,
          natZF.{u} 3, natZF.{u} 4, natZF.{u} 5, e] y) z := funext fun i ↦ by
      match i with
      | 0 => rfl | 1 => rfl | 2 => rfl | 3 => rfl | 4 => rfl
      | 5 => rfl | 6 => rfl | 7 => rfl | 8 => rfl | 9 => rfl
    rw [h1, h2, eval_d0A_eq_pair]
  let B : Set ZFSet.{u} :=
    {p | p ∈ jensen ρ ∧ ∃ z ∈ jensen ρ, φB.Eval A (Fin.snoc (Fin.snoc ps p) z)}
  have hB : IsSigma1SetA ρ A B :=
    ⟨fun _ h ↦ h.1, 9, φB, ps, hpsJ, fun x hx ↦ ⟨fun h ↦ h.2, fun h ↦ ⟨hx, h⟩⟩⟩
  let g : ZFSet.{u} := (u.prod α.toZFSet).sep (· ∈ B)
  have hgβ : g ∈ jensen β :=
    jensen_subset_of_le hρleβ (sep_sigma1A_mem_jensen_of_mem_reductOrd hρpos hB hURed)
  refine hReg u huα g hgβ ⟨?_, ?_⟩
  · intro x _ y₁ _ y₂ _ h1 h2
    obtain ⟨_, _, z₁, hz₁, hev₁⟩ := mem_sep.mp h1
    obtain ⟨_, _, z₂, hz₂, hev₂⟩ := mem_sep.mp h2
    obtain ⟨e₁, _, w₁, _, hEq₁, hDec₁⟩ := (hφB _ _).mp hev₁
    obtain ⟨e₂, _, w₂, _, hEq₂, hDec₂⟩ := (hφB _ _).mp hev₂
    obtain ⟨rfl, rfl⟩ := pair_inj.mp hEq₁
    obtain ⟨rfl, rfl⟩ := pair_inj.mp hEq₂
    exact reductDecForm_unique hz₁ hz₂ hDec₁ hDec₂
  · intro ξ hξ
    obtain ⟨o, hoα, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hξ
    obtain ⟨η, hηα, hoη, hηHull⟩ := hCof o hoα
    have hηHull' : η.toZFSet ∈
        StrictHullA ρ A ({z | z ∈ jensen δ₁} ∪ {z | ∃ o ∈ q, z = o.toZFSet}) :=
      strictHullA_mono (by
        rintro z (⟨ζ, hζδ, rfl⟩ | hz)
        · exact Or.inl (toZFSet_mem_jensen_iff.mpr
            (hζδ.trans_le ((Order.le_succ δ).trans
              (le_mul_of_one_le_left zero_le
                (by simpa using (Ordinal.natCast_lt_omega0 1).le)))))
        · exact Or.inr hz) hηHull
    obtain ⟨e, heu, z, hzJ, hDec⟩ :=
      exists_reductDecForm_of_mem_strictHullA hρpos hAam hδ₁pos hδ₁leρ hqlt hηHull'
    have hηMem : η.toZFSet ∈ α.toZFSet := Ordinal.toZFSet_mem_toZFSet_iff.mpr hηα
    have hpairU : pair e η.toZFSet ∈ u.prod α.toZFSet := pair_mem_prod.mpr ⟨heu, hηMem⟩
    have hpairJ : pair e η.toZFSet ∈ jensen ρ :=
      (isTransitive_jensen ρ).mem_trans hpairU (jensen_subset_of_le (reductOrd_le hρpos) hURed)
    refine ⟨e, heu, η.toZFSet, hηMem, ?_, mem_sep.mpr ⟨hpairU, hpairJ, z, hzJ,
      (hφB _ _).mpr ⟨e, heu, η.toZFSet, hηMem, rfl, hDec⟩⟩⟩
    rcases hoη.eq_or_lt with rfl | hlt
    · exact Or.inl rfl
    · exact Or.inr (Ordinal.toZFSet_mem_toZFSet_iff.mpr hlt)

/-- Upgrading any cofinal `ℕ`-sequence `< α` (at `IsMultIndecLim α`) to a strictly monotone
cofinal `ℕ`-sequence of `IsMultIndec` ordinals `< α`. -/
theorem exists_strictMono_multIndec_seq_of_cofinal_nat {α : Ordinal.{u}}
    (hML : IsMultIndecLim α) {g : ℕ → Ordinal.{u}}
    (hg_lt : ∀ n, g n < α) (hg_cof : ∀ ξ < α, ∃ n, ξ ≤ g n) :
    ∃ f : ℕ → Ordinal.{u}, StrictMono f ∧
      (∀ n, f n < α ∧ IsMultIndec (f n)) ∧ ∀ ξ < α, ∃ n, ξ ≤ f n := by
  classical
  let step : ∀ ξ : Ordinal.{u}, ξ < α → {η : Ordinal.{u} // η < α ∧ ξ < η ∧ IsMultIndec η} :=
    fun ξ hξ ↦
      ⟨Classical.choose (hML.2 ξ hξ), Classical.choose_spec (hML.2 ξ hξ)⟩
  let F : ℕ → {η : Ordinal.{u} // η < α ∧ IsMultIndec η} :=
    Nat.rec
      (let s := step (g 0) (hg_lt 0); ⟨s.val, s.property.1, s.property.2.2⟩)
      (fun n prev ↦
        let s := step (max prev.val (g (n + 1))) (max_lt prev.property.1 (hg_lt (n + 1)))
        ⟨s.val, s.property.1, s.property.2.2⟩)
  have hStepLt : ∀ n, (F n).val < (F (n + 1)).val := fun n ↦
    (le_max_left (F n).val (g (n + 1))).trans_lt
      (step (max (F n).val (g (n + 1))) (max_lt (F n).property.1 (hg_lt (n + 1)))).property.2.1
  have hGeG : ∀ n, g n ≤ (F n).val := by
    intro n
    cases n with
    | zero => exact (step (g 0) (hg_lt 0)).property.2.1.le
    | succ k =>
      exact (le_max_right (F k).val (g (k + 1))).trans
        (step (max (F k).val (g (k + 1))) (max_lt (F k).property.1 (hg_lt (k + 1)))).property.2.1.le
  refine ⟨fun n ↦ (F n).val, strictMono_nat_of_lt_succ hStepLt, fun n ↦
      (F n).property, fun ξ hξ ↦ ?_⟩
  obtain ⟨n, hn⟩ := hg_cof ξ hξ
  exact ⟨n, hn.trans (hGeG n)⟩

/-- **Branch 0 (Successor Reduct Ordinal)**: if `(ρ, A) = reductTower β k` has `¬ IsSuccLimit ρ`,
`α ≤ ω * ρ`, `IsSigma1SingA ρ A α`, and `IsRegularInJensen α β`, then `α` has a strictly monotone
cofinal `ℕ`-sequence of `IsMultIndec` ordinals `< α`. -/
theorem exists_cofinal_multIndec_seq_of_not_isSuccLimit {α β : Ordinal.{u}}
    (hML : IsMultIndecLim α) (hβ : 0 < β) (hReg : IsRegularInJensen α β) (k : ℕ)
    (hαle : α ≤ Ordinal.omega0 * (reductTower β k).1)
    (hSing : IsSigma1SingA (reductTower β k).1 (reductTower β k).2 α)
    (hNLim : ¬ IsSuccLimit (reductTower β k).1) :
    ∃ f : ℕ → Ordinal.{u}, StrictMono f ∧
      (∀ n, f n < α ∧ IsMultIndec (f n)) ∧ ∀ ξ < α, ∃ n, ξ ≤ f n := by
  classical
  set ρ := (reductTower β k).1
  set A := (reductTower β k).2
  have hρpos : 0 < ρ := reductTower_pos hβ k
  have hAam : IsAmenable ρ A := reductTower_amenable hβ k
  have hρleβ : ρ ≤ β := reductTower_le hβ (Nat.zero_le k)
  obtain ⟨ρ₀, hρEq⟩ : ∃ ρ₀ : Ordinal.{u}, ρ = ρ₀ + 1 := by
    rcases Ordinal.zero_or_succ_or_isSuccLimit ρ with h0 | ⟨ρ₀, h1⟩ | hLim
    · exact False.elim (hρpos.ne' h0)
    · exact ⟨ρ₀, by simpa [Order.succ_eq_add_one] using h1.symm⟩
    · exact False.elim (hNLim hLim)
  have hαleρ₀ : α ≤ Ordinal.omega0 * ρ₀ := by
    by_contra hgt
    have hlt : Ordinal.omega0 * ρ₀ < α := lt_of_not_ge hgt
    have h1 : Ordinal.omega0 * ρ₀ + Ordinal.omega0 < α :=
      hML.1.isPrincipal_add hlt hML.1.1
    rw [← mul_add_one, ← hρEq] at h1
    exact h1.not_ge hαle
  have hαltρ : α < Ordinal.omega0 * ρ :=
    hαleρ₀.trans_lt (mul_lt_mul_of_pos_left (hρEq ▸ lt_add_one ρ₀) Ordinal.omega0_pos)
  have hαleρ₀' : α ≤ ρ₀ := by
    by_contra hgt
    have h1 : Ordinal.omega0 * ρ₀ < α :=
      hML.1.omega0_mul_eq ▸ mul_lt_mul_of_pos_left (lt_of_not_ge hgt) Ordinal.omega0_pos
    exact h1.not_ge hαleρ₀
  obtain ⟨δ, q, hδα, hqlt, hCof⟩ := hSing
  let δ₁ : Ordinal.{u} := δ + 1
  have hδ₁pos : 0 < δ₁ := by
    change 0 < δ + 1; rw [← Order.succ_eq_add_one]; exact Order.bot_lt_succ δ
  have hδ₁α : δ₁ < α := by
    change δ + 1 < α; rw [← Order.succ_eq_add_one]; exact hML.1.isSuccLimit.succ_lt hδα
  have hδ₁ltρ : δ₁ < ρ := lt_trans (lt_of_lt_of_le hδ₁α hαleρ₀') (hρEq ▸ lt_add_one ρ₀)
  let u : ZFSet.{u} := jensen δ₁
  have huα : u ∈ jensen α := jensen_mem_of_lt hδ₁α
  have huρ : u ∈ jensen ρ := jensen_mem_of_lt hδ₁ltρ
  have hαρ : α.toZFSet ∈ jensen ρ := toZFSet_mem_jensen_iff.mpr hαltρ
  have hUρ : u.prod α.toZFSet ∈ jensen ρ := (isRudClosedSet_jensen_of_pos hρpos).prod_mem huρ hαρ
  have hqJ : ordListToTuple q ∈ jensen ρ := ordListToTuple_mem_jensen hρpos hqlt
  have hNatMem : ∀ n : ℕ, natZF.{u} n ∈ jensen ρ := fun n ↦
    toZFSet_mem_jensen_iff.mpr
      ((Ordinal.natCast_lt_omega0 n).trans_le
        (le_mul_of_one_le_right zero_le (Order.one_le_iff_pos.mpr hρpos)))
  let φM : Delta0A 11 :=
    Delta0A.bdEx (0 : Fin 11) (Delta0A.bdEx (1 : Fin 12)
      ((d0AEqPair.mapVars ![(10 : Fin 13), 11, 12]).and
        (Delta0A.bdEx (9 : Fin 13)
          (reductDecForm.{u}.mapVars ![(2 : Fin 14), 3, 4, 5, 6, 7, 8, 11, 12, 13]))))
  have hSlice : ∀ m : ℕ, ∃ θ < α, ∀ e ∈ u, ∀ η < α,
      (∃ z ∈ sStage (Ordinal.omega0 * ρ₀ + (m : Ordinal.{u})),
        reductDecForm.{u}.Eval A (Fin.snoc (Fin.snoc
          ![ordListToTuple q, natZF.{u} 0, natZF.{u} 1, natZF.{u} 2,
            natZF.{u} 3, natZF.{u} 4, natZF.{u} 5, e] η.toZFSet) z)) → η < θ := by
    intro m
    let Sm : ZFSet.{u} := sStage (Ordinal.omega0 * ρ₀ + (m : Ordinal.{u}))
    have hνm : Ordinal.omega0 * ρ₀ + (m : Ordinal.{u}) < Ordinal.omega0 * ρ := by
      rw [hρEq, mul_add_one]
      exact (add_lt_add_iff_left _).mpr (Ordinal.natCast_lt_omega0 m)
    have hSmρ : Sm ∈ jensen ρ := (sStage_sOrder_mem_jensen hνm).1
    let ps : Fin 10 → ZFSet.{u} :=
      ![u, α.toZFSet, ordListToTuple q, natZF.{u} 0, natZF.{u} 1, natZF.{u} 2,
        natZF.{u} 3, natZF.{u} 4, natZF.{u} 5, Sm]
    have hpsρ : ∀ i : Fin 10, ps i ∈ jensen ρ := fun i ↦ match i with
      | 0 => huρ
      | 1 => hαρ
      | 2 => hqJ
      | 3 => hNatMem 0
      | 4 => hNatMem 1
      | 5 => hNatMem 2
      | 6 => hNatMem 3
      | 7 => hNatMem 4
      | 8 => hNatMem 5
      | 9 => hSmρ
    have hφM : ∀ p : ZFSet.{u},
        φM.Eval A (Fin.snoc ps p) ↔
          ∃ e ∈ u, ∃ y ∈ α.toZFSet, p = pair e y ∧
            ∃ z ∈ Sm, reductDecForm.{u}.Eval A (Fin.snoc (Fin.snoc
              ![ordListToTuple q, natZF.{u} 0, natZF.{u} 1, natZF.{u} 2,
                natZF.{u} 3, natZF.{u} 4, natZF.{u} 5, e] y) z) := by
      intro p
      simp only [φM, Delta0A.eval_bdEx, Delta0A.eval_and, Delta0A.mapVars_eval]
      refine exists_congr fun e ↦ and_congr_right fun _ ↦
        exists_congr fun y ↦ and_congr_right fun _ ↦ ?_
      have h1 : Fin.snoc (Fin.snoc (Fin.snoc ps p) e) y ∘ ![(10 : Fin 13), 11, 12] =
          ![p, e, y] := funext fun i ↦ by match i with | 0 => rfl | 1 => rfl | 2 => rfl
      rw [h1, eval_d0A_eq_pair]
      refine and_congr_right fun _ ↦ exists_congr fun z ↦ and_congr_right fun _ ↦ ?_
      have h2 : Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc ps p) e) y) z ∘
          ![(2 : Fin 14), 3, 4, 5, 6, 7, 8, 11, 12, 13] =
          Fin.snoc (Fin.snoc ![ordListToTuple q, natZF.{u} 0, natZF.{u} 1, natZF.{u} 2,
            natZF.{u} 3, natZF.{u} 4, natZF.{u} 5, e] y) z := funext fun i ↦ by
        match i with
        | 0 => rfl | 1 => rfl | 2 => rfl | 3 => rfl | 4 => rfl
        | 5 => rfl | 6 => rfl | 7 => rfl | 8 => rfl | 9 => rfl
      rw [h2]
    let gm : ZFSet.{u} := (u.prod α.toZFSet).sep (fun p ↦ φM.Eval A (Fin.snoc ps p))
    have hgmβ : gm ∈ jensen β :=
      jensen_subset_of_le hρleβ (sep_delta0A_mem_jensen hρpos hAam φM hUρ hpsρ)
    have hSv : ∀ x ∈ u, ∀ y₁ ∈ α.toZFSet, ∀ y₂ ∈ α.toZFSet,
        pair x y₁ ∈ gm → pair x y₂ ∈ gm → y₁ = y₂ := by
      intro x _ y₁ _ y₂ _ h1 h2
      obtain ⟨e₁, _, w₁, _, hEq₁, z₁, hz₁, hDec₁⟩ := (hφM _).mp (mem_sep.mp h1).2
      obtain ⟨e₂, _, w₂, _, hEq₂, z₂, hz₂, hDec₂⟩ := (hφM _).mp (mem_sep.mp h2).2
      obtain ⟨rfl, rfl⟩ := pair_inj.mp hEq₁
      obtain ⟨rfl, rfl⟩ := pair_inj.mp hEq₂
      exact reductDecForm_unique
        ((isTransitive_jensen ρ).mem_trans hz₁ hSmρ)
        ((isTransitive_jensen ρ).mem_trans hz₂ hSmρ) hDec₁ hDec₂
    have hNotCof : ¬ ∀ ξ ∈ α.toZFSet,
        ∃ x ∈ u, ∃ ζ ∈ α.toZFSet, (ξ = ζ ∨ ξ ∈ ζ) ∧ pair x ζ ∈ gm :=
      fun hC ↦ hReg u huα gm hgmβ ⟨hSv, hC⟩
    push Not at hNotCof
    obtain ⟨ξ, hξα, hBound⟩ := hNotCof
    obtain ⟨θ, hθα, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hξα
    refine ⟨θ, hθα, fun e heu η hηα ⟨z, hzSm, hDec⟩ ↦ ?_⟩
    have hηMem : η.toZFSet ∈ α.toZFSet := Ordinal.toZFSet_mem_toZFSet_iff.mpr hηα
    have hpairIn : pair e η.toZFSet ∈ gm :=
      mem_sep.mpr ⟨pair_mem_prod.mpr ⟨heu, hηMem⟩,
        (hφM _).mpr ⟨e, heu, η.toZFSet, hηMem, rfl, z, hzSm, hDec⟩⟩
    by_contra hge
    refine hBound e heu η.toZFSet hηMem ?_ hpairIn
    rcases (not_lt.mp hge).eq_or_lt with hEq | hLt
    · exact Or.inl (congrArg Ordinal.toZFSet hEq)
    · exact Or.inr (Ordinal.toZFSet_mem_toZFSet_iff.mpr hLt)
  choose θ hθlt hθBound using hSlice
  refine exists_strictMono_multIndec_seq_of_cofinal_nat hML hθlt fun ξ hξ ↦ ?_
  obtain ⟨η, hηα, hξη, hηHull⟩ := hCof ξ hξ
  have hηHull' : η.toZFSet ∈
      StrictHullA ρ A ({z | z ∈ jensen δ₁} ∪ {z | ∃ o ∈ q, z = o.toZFSet}) :=
    strictHullA_mono (by
      rintro z (⟨ζ, hζδ, rfl⟩ | hz)
      · exact Or.inl (toZFSet_mem_jensen_iff.mpr (hζδ.trans_le
          ((Order.le_succ δ).trans (le_mul_of_one_le_left zero_le
            (by simpa using (Ordinal.natCast_lt_omega0 1).le)))))
      · exact Or.inr hz) hηHull
  obtain ⟨e, heu, z, hzJ, hDec⟩ :=
    exists_reductDecForm_of_mem_strictHullA hρpos hAam hδ₁pos hδ₁ltρ.le hqlt hηHull'
  obtain ⟨ν, hνρ, hzν⟩ := exists_sStage_of_mem_jensen hρpos hzJ
  have hExM : ∃ m : ℕ, ν ≤ Ordinal.omega0 * ρ₀ + (m : Ordinal.{u}) := by
    by_cases hle : ν ≤ Ordinal.omega0 * ρ₀
    · exact ⟨0, by simpa using hle⟩
    · have hgt : Ordinal.omega0 * ρ₀ < ν := lt_of_not_ge hle
      have h1 : Ordinal.omega0 * ρ₀ + (ν - Ordinal.omega0 * ρ₀) <
          Ordinal.omega0 * ρ₀ + Ordinal.omega0 := by
        rw [Ordinal.add_sub_cancel_of_le hgt.le, ← mul_add_one, ← hρEq]
        exact hνρ
      obtain ⟨m, hm⟩ := Ordinal.lt_omega0.mp ((add_lt_add_iff_left _).mp h1)
      exact ⟨m, by rw [← hm, Ordinal.add_sub_cancel_of_le hgt.le]⟩
  obtain ⟨m, hm⟩ := hExM
  exact ⟨m, hξη.trans (hθBound m e heu η hηα ⟨z, sStage_subset_of_le hm hzν, hDec⟩).le⟩

end ZFSet
