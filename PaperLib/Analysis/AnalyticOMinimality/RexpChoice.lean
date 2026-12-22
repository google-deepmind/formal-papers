module

public import PaperLib.Analysis.AnalyticOMinimality.RexpCarrier
import PaperLib.Analysis.AnalyticOMinimality.RexpClosure
import PaperLib.Analysis.AnalyticOMinimality.RexpCompactify
import PaperLib.Analysis.AnalyticOMinimality.KhovanskiiComponents
import PaperLib.Analysis.AnalyticOMinimality.DefinableMap
import PaperLib.Analysis.AnalyticOMinimality.RestrictedAnalytic

/-!
# Uniform O-Minimality and Definable Choice in Models of $\mathrm{Th}(\mathbb{R}_{\mathrm{rexp}})$

This module establishes the first-order o-minimality and definable choice infrastructure for
arbitrary models `M ⊨ realExpansionTheory rexpFunctionFamily` needed for the valuation property
and definable closure in Wilkie's theorem:

1. **Elementary Embeddings & Substitution**:
   * `Real.rexpElementaryEmbOfEmbedding`: upgrades any `L_rexp`-embedding between models of
     `Th(ℝ_rexp)` to an elementary embedding via `isModelComplete_rexp`.
   * `Real.rexpCarrierHom_realize_iff`: `rexpCarrierHom e` preserves and reflects all
     `L_rexp`-formulas.
   * `Real.substLastFormula`: clean substitution of a term into the last variable of a formula.
2. **Uniform First-Order O-Minimality**:
   * `Real.exists_uniform_partition_rexp`: for any `L_rexp`-formula `φ(a, t)`, there is a uniform
     bound `N` such that in every model `M` and for every `a : Fin k → RexpCarrier M`, `N` points
     partition the line into intervals on which `φ(a, ·)` has constant truth value.
   * `Real.IsMOpenInterval`, `Real.exists_MOpenInterval_const_of_not_mem_range`,
     `Real.exists_MOpenInterval_forall_of_dense_real`: any `t ∈ RexpCarrier K \ range e` lies in an
     open `M`-interval where `φ(e ∘ a, ·)` is constant (and holds everywhere if dense on `ℝ`).
3. **Canonical Definable Choice**:
   * `Real.rexpChoiceFormula`: explicit `L_rexp`-formula selecting a canonical witness from any
     nonempty 1-dimensional definable fiber.
   * `Real.rexpChoiceFormula_sound` and `Real.rexpChoiceFormula_exists_unique`: soundness,
     existence, and uniqueness in every model of `Th(ℝ_rexp)`.
-/

open scoped Topology
open FirstOrder FirstOrder.Language

namespace Real

private noncomputable abbrev Lr : Language := realExpansion rexpFunctionFamily

/-! ### Section 1: Elementary Embeddings and Formula Substitution -/

section FormulaAPI

@[expose] public section

/-- Upgrades any `L_rexp`-embedding between models of `realExpansionTheory rexpFunctionFamily`
to an elementary embedding via model completeness (`isModelComplete_rexp`). -/
noncomputable def rexpElementaryEmbOfEmbedding {M K : Type*}
    [(realExpansion rexpFunctionFamily).Structure M] [M ⊨ realExpansionTheory rexpFunctionFamily]
    [(realExpansion rexpFunctionFamily).Structure K] [K ⊨ realExpansionTheory rexpFunctionFamily]
    (e : M ↪[realExpansion rexpFunctionFamily] K) :
    M ↪ₑ[realExpansion rexpFunctionFamily] K :=
  let hM : Nonempty M := ⟨(0 : RexpCarrier M).val⟩
  let hK : Nonempty K := ⟨(0 : RexpCarrier K).val⟩
  @Theory.IsModelComplete.elementaryEmbeddingOfEmbedding _ _ isModelComplete_rexp
    M K _ _ hM hK _ _ e

/-- Underlying map of `rexpElementaryEmbOfEmbedding`. -/
@[simp] lemma rexpElementaryEmbOfEmbedding_apply {M K : Type*}
    [(realExpansion rexpFunctionFamily).Structure M] [M ⊨ realExpansionTheory rexpFunctionFamily]
    [(realExpansion rexpFunctionFamily).Structure K] [K ⊨ realExpansionTheory rexpFunctionFamily]
    (e : M ↪[realExpansion rexpFunctionFamily] K) (x : M) :
    rexpElementaryEmbOfEmbedding e x = e x := rfl

/-- `rexpCarrierHom e` preserves and reflects all `L_rexp`-formulas. -/
lemma rexpCarrierHom_realize_iff {M K : Type*}
    [(realExpansion rexpFunctionFamily).Structure M] [M ⊨ realExpansionTheory rexpFunctionFamily]
    [(realExpansion rexpFunctionFamily).Structure K] [K ⊨ realExpansionTheory rexpFunctionFamily]
    (e : M ↪[realExpansion rexpFunctionFamily] K) {k : ℕ}
    (φ : (realExpansion rexpFunctionFamily).Formula (Fin k))
    (a : Fin k → RexpCarrier M) :
    φ.Realize (fun i ↦ rexpCarrierHom e (a i)) ↔ φ.Realize a := by
  have h1 : φ.Realize (fun i ↦ rexpCarrierHom e (a i)) ↔
      φ.Realize (fun i ↦ rexpElementaryEmbOfEmbedding e (a i).val) := by
    have hfn : (fun i ↦ rexpCarrierHom e (a i)) =
        (RexpCarrier.equiv K).toElementaryEmbedding ∘
          (fun i ↦ rexpElementaryEmbOfEmbedding e (a i).val) := by
      ext i
      exact rexpCarrierHom_apply_val e (a i)
    rw [hfn]
    exact (RexpCarrier.equiv K).toElementaryEmbedding.map_formula φ _
  have h2 : φ.Realize (fun i ↦ rexpElementaryEmbOfEmbedding e (a i).val) ↔
      φ.Realize (fun i ↦ (a i).val) :=
    (rexpElementaryEmbOfEmbedding e).map_formula φ (fun i ↦ (a i).val)
  have h3 : φ.Realize a ↔ φ.Realize (fun i ↦ (a i).val) := by
    have hfn : a = (RexpCarrier.equiv M).toElementaryEmbedding ∘ (fun i ↦ (a i).val) := rfl
    rw [hfn]
    exact (RexpCarrier.equiv M).toElementaryEmbedding.map_formula φ _
  exact h1.trans (h2.trans h3.symm)

/-- Substitutes a term `t` (with free variables `α` and bound variables `Fin n`) for the last
variable of `φ : L.Formula (Fin (k + 1))`, producing an `L.BoundedFormula α n` when parameters
are mapped by `g : Fin k → L.Term (α ⊕ Fin n)`. -/
def substLastFormula {L : Language} {α : Type*} {k n : ℕ}
    (φ : L.Formula (Fin (k + 1))) (g : Fin k → L.Term (α ⊕ Fin n))
    (t : L.Term (α ⊕ Fin n)) : L.BoundedFormula α n :=
  BoundedFormula.unshiftFormula
    (φ.subst (Fin.lastCases (motive := fun _ ↦ L.Term (α ⊕ Fin n)) t g))

/-- Realization of `substLastFormula`. -/
@[simp] lemma realize_substLastFormula {L : Language} {M : Type*} [L.Structure M]
    {α : Type*} {k n : ℕ} (φ : L.Formula (Fin (k + 1)))
    (g : Fin k → L.Term (α ⊕ Fin n)) (t : L.Term (α ⊕ Fin n))
    (v : α → M) (xs : Fin n → M) :
    (substLastFormula φ g t).Realize v xs ↔
      φ.Realize (Fin.snoc (fun i ↦ (g i).realize (Sum.elim v xs))
        (t.realize (Sum.elim v xs))) := by
  rw [substLastFormula, BoundedFormula.realize_unshiftFormula]
  change (φ.subst (Fin.lastCases (motive := fun _ ↦ L.Term (α ⊕ Fin n)) t g)).Realize
    (Sum.elim v xs) Fin.elim0 ↔ _
  rw [BoundedFormula.realize_subst]
  have hfn : (fun j : Fin (k + 1) ↦
        (Fin.lastCases (motive := fun _ ↦ L.Term (α ⊕ Fin n)) t g j).realize (Sum.elim v xs)) =
      Fin.snoc (fun i ↦ (g i).realize (Sum.elim v xs)) (t.realize (Sum.elim v xs)) := by
    ext j
    cases j using Fin.lastCases with
    | last => simp
    | cast i => simp
  rw [hfn]
  rfl

/-- Existentially quantifies all `m` bound variables of `φ : L.BoundedFormula α m`. -/
def exsFormula {L : Language} {α : Type*} :
    ∀ {m : ℕ}, L.BoundedFormula α m → L.Formula α
  | 0, φ => φ
  | _ + 1, φ => exsFormula φ.ex

/-- Realization of `exsFormula`. -/
lemma realize_exsFormula {L : Language} {M : Type*} [L.Structure M] {α : Type*} :
    ∀ {m : ℕ} (φ : L.BoundedFormula α m) (v : α → M),
      (exsFormula φ).Realize v ↔ ∃ ys : Fin m → M, φ.Realize v ys
  | 0, φ, v => by
    have h0 : ∀ ys : Fin 0 → M, ys = Fin.elim0 := fun ys ↦ funext fun i ↦ i.elim0
    constructor
    · intro h; exact ⟨Fin.elim0, h⟩
    · rintro ⟨ys, h⟩; rwa [h0 ys] at h
  | m + 1, φ, v => by
    rw [exsFormula, realize_exsFormula φ.ex v]
    constructor
    · rintro ⟨ys, h⟩
      rw [BoundedFormula.realize_ex] at h
      rcases h with ⟨a, ha⟩
      exact ⟨Fin.snoc ys a, ha⟩
    · rintro ⟨ys, h⟩
      refine ⟨Fin.init ys, ?_⟩
      rw [BoundedFormula.realize_ex]
      exact ⟨ys (Fin.last m), by simpa only [Fin.snoc_init_self] using h⟩

/-- Finite conjunction over `Fin N` of bounded formulas. -/
def bigAndFin {L : Language} {α : Type*} {n : ℕ} :
    ∀ {N : ℕ}, (Fin N → L.BoundedFormula α n) → L.BoundedFormula α n
  | 0, _ => ⊤
  | _ + 1, f => f 0 ⊓ bigAndFin (fun i ↦ f i.succ)

/-- Realization of `bigAndFin`. -/
@[simp] lemma realize_bigAndFin {L : Language} {M : Type*} [L.Structure M]
    {α : Type*} {n : ℕ} :
    ∀ {N : ℕ} (f : Fin N → L.BoundedFormula α n) (v : α → M) (xs : Fin n → M),
      (bigAndFin f).Realize v xs ↔ ∀ i : Fin N, (f i).Realize v xs
  | 0, _, _, _ => by simp [bigAndFin]
  | _ + 1, f, v, xs => by
    simp only [bigAndFin, BoundedFormula.realize_inf, realize_bigAndFin]
    exact (@Fin.forall_fin_succ _ (fun i ↦ (f i).Realize v xs)).symm

end

end FormulaAPI

/-! ### Section 2: Uniform Connected-Component Partition on `ℝ` and Models -/

section UniformPartition

private lemma totalDegree_eval₂_C_le {σ τ : Type*}
    (f : σ → MvPolynomial τ ℝ) (hf : ∀ v, (f v).totalDegree ≤ 1)
    (P : MvPolynomial σ ℝ) :
    (MvPolynomial.eval₂ MvPolynomial.C f P).totalDegree ≤ P.totalDegree := by
  classical
  conv_lhs => rw [MvPolynomial.as_sum P, MvPolynomial.eval₂_sum]
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans ?_
  rw [Finset.sup_le_iff]
  intro d hd
  rw [MvPolynomial.eval₂_monomial]
  have h1 :
      (MvPolynomial.C (P.coeff d) * ∏ v ∈ d.support, f v ^ d v).totalDegree ≤
      (MvPolynomial.C (P.coeff d)).totalDegree +
        (∏ v ∈ d.support, f v ^ d v).totalDegree :=
    MvPolynomial.totalDegree_mul _ _
  have h2 : (MvPolynomial.C (P.coeff d) : MvPolynomial τ ℝ).totalDegree = 0 :=
    MvPolynomial.totalDegree_C _
  have h3 : (∏ v ∈ d.support, f v ^ d v).totalDegree ≤
      ∑ v ∈ d.support, (f v ^ d v).totalDegree :=
    MvPolynomial.totalDegree_finsetProd _ _
  have h4 : ∑ v ∈ d.support, (f v ^ d v).totalDegree ≤ ∑ v ∈ d.support, d v := by
    refine Finset.sum_le_sum fun v _ ↦ ?_
    calc (f v ^ d v).totalDegree
        ≤ d v * (f v).totalDegree := MvPolynomial.totalDegree_pow _ _
      _ ≤ d v * 1 := Nat.mul_le_mul_left _ (hf v)
      _ = d v := Nat.mul_one _
  have h5 : ∑ v ∈ d.support, d v ≤ P.totalDegree := by
    change d.sum (fun _ e ↦ e) ≤ P.totalDegree
    exact MvPolynomial.le_totalDegree hd
  change (MvPolynomial.C (P.coeff d) * ∏ v ∈ d.support, f v ^ d v).totalDegree ≤ P.totalDegree
  omega

private lemma mem_openUnitCube_iff_one_sub_sq_pos {n : ℕ} {w : Fin n → ℝ} :
    w ∈ wOpenCube n ↔ ∀ r : Fin n, 0 < 1 - (w r) ^ 2 := by
  rw [mem_wUnitCube_iff]
  refine forall_congr' fun r ↦ ?_
  constructor
  · rintro ⟨h1, h2⟩; nlinarith
  · intro h; constructor <;> nlinarith

private lemma exists_slice_component_bound {k m : ℕ}
    {X : Set (Fin (k + 1 + m) → ℝ)} (hX : IsBasicExpOpenCubeSet X) :
    ∃ K : ℕ, ∀ a : Fin k → ℝ,
      let S : Set ℝ :=
        {t : ℝ | ∃ y : Fin m → ℝ,
          Fin.append (Fin.snoc (realToCubeVec a) (realToCube t)) y ∈ X}
      ((fun t ↦ connectedComponentIn S t) '' S).Finite ∧
        ((fun t ↦ connectedComponentIn S t) '' S).ncard ≤ K := by
  rcases hX with ⟨p, q, P, Q, rfl⟩
  let d : ℕ := max 2 (max (Finset.univ.sup fun i : Fin p ↦ (P i).totalDegree)
    (Finset.univ.sup fun j : Fin q ↦ (Q j).totalDegree))
  obtain ⟨K, hK⟩ :=
    exists_khovanskii_basic_component_bound p (q + (m + 1)) (m + 1) (m + 1) d le_rfl
  refine ⟨K, fun a ↦ ?_⟩
  let va : Fin k → ℝ := realToCubeVec a
  have hva : va ∈ wOpenCube k := realToCubeVec_mem_openUnitCube a
  let σ : Fin (k + 1 + m) ⊕ Fin (k + 1 + m) → MvPolynomial (Fin (m + 1) ⊕ Fin (m + 1)) ℝ :=
    Sum.elim
      (Fin.addCases
        (Fin.lastCases (MvPolynomial.X (Sum.inl 0)) (fun i ↦ MvPolynomial.C (va i)))
        (fun j ↦ MvPolynomial.X (Sum.inl j.succ)))
      (Fin.addCases
        (Fin.lastCases (MvPolynomial.X (Sum.inr 0)) (fun i ↦ MvPolynomial.C (Real.exp (va i))))
        (fun j ↦ MvPolynomial.X (Sum.inr j.succ)))
  have hσ_deg : ∀ v, (σ v).totalDegree ≤ 1 := by
    rintro (idx | idx)
    · refine Fin.addCases (fun s ↦ ?_) (fun j ↦ ?_) idx
      · refine Fin.lastCases ?_ (fun i ↦ ?_) s
        · simp [σ, MvPolynomial.totalDegree_X]
        · simp [σ, MvPolynomial.totalDegree_C]
      · simp [σ, MvPolynomial.totalDegree_X]
    · refine Fin.addCases (fun s ↦ ?_) (fun j ↦ ?_) idx
      · refine Fin.lastCases ?_ (fun i ↦ ?_) s
        · simp [σ, MvPolynomial.totalDegree_X]
        · simp [σ, MvPolynomial.totalDegree_C]
      · simp [σ, MvPolynomial.totalDegree_X]
  let P' : Fin p → MvPolynomial (Fin (m + 1) ⊕ Fin (m + 1)) ℝ :=
    fun i ↦ MvPolynomial.eval₂ MvPolynomial.C σ (P i)
  let Q' : Fin (q + (m + 1)) → MvPolynomial (Fin (m + 1) ⊕ Fin (m + 1)) ℝ :=
    Fin.addCases (fun j ↦ MvPolynomial.eval₂ MvPolynomial.C σ (Q j))
      (fun r ↦ 1 - (MvPolynomial.X (Sum.inl r)) ^ 2)
  have hP'_deg : ∀ i, (P' i).totalDegree ≤ d := fun i ↦
    (totalDegree_eval₂_C_le σ hσ_deg (P i)).trans
      (((Finset.le_sup (f := fun i : Fin p ↦ (P i).totalDegree)
        (Finset.mem_univ i)).trans (le_max_left _ _)).trans (le_max_right _ _))
  have hQ'_deg : ∀ j, (Q' j).totalDegree ≤ d := fun j ↦ by
    refine Fin.addCases (fun j₁ ↦ ?_) (fun r ↦ ?_) j
    · simp only [Q', Fin.addCases_left]
      exact (totalDegree_eval₂_C_le σ hσ_deg (Q j₁)).trans
        (((Finset.le_sup (f := fun j : Fin q ↦ (Q j).totalDegree)
          (Finset.mem_univ j₁)).trans (le_max_right _ _)).trans (le_max_right _ _))
    · simp only [Q', Fin.addCases_right]
      have hsq : ((MvPolynomial.X (Sum.inl r) :
          MvPolynomial (Fin (m + 1) ⊕ Fin (m + 1)) ℝ) ^ 2).totalDegree ≤ 2 :=
        (MvPolynomial.totalDegree_pow _ _).trans (by simp [MvPolynomial.totalDegree_X])
      have hneg : (-(MvPolynomial.X (Sum.inl r) :
          MvPolynomial (Fin (m + 1) ⊕ Fin (m + 1)) ℝ) ^ 2).totalDegree ≤ 2 := by
        rw [neg_eq_neg_one_mul, ← map_one MvPolynomial.C, ← map_neg]
        exact (MvPolynomial.totalDegree_mul _ _).trans (by
          rw [MvPolynomial.totalDegree_C, zero_add]; exact hsq)
      rw [sub_eq_add_neg]
      exact ((MvPolynomial.totalDegree_add _ _).trans
        (max_le (by simp [MvPolynomial.totalDegree_one]) hneg)).trans (le_max_left _ _)
  let pack : (Fin (m + 1) → ℝ) → (Fin (k + 1 + m) → ℝ) :=
    fun w ↦ Fin.append (Fin.snoc va (w 0)) (fun j ↦ w j.succ)
  have heval : ∀ (R : MvPolynomial (Fin (k + 1 + m) ⊕ Fin (k + 1 + m)) ℝ)
      (w : Fin (m + 1) → ℝ),
      evalExpPoly le_rfl (MvPolynomial.eval₂ MvPolynomial.C σ R) w =
        evalExpPoly le_rfl R (pack w) := by
    intro R w
    rw [evalExpPoly_def, evalExpPoly_def, MvPolynomial.eval_eval₂]
    have hcomp :
        (MvPolynomial.eval (Sum.elim w fun j : Fin (m + 1) ↦ Real.exp (w j))).comp
          MvPolynomial.C = RingHom.id ℝ := by
      ext r; simp
    rw [hcomp]
    change MvPolynomial.eval₂ (RingHom.id ℝ) _ R = MvPolynomial.eval₂ (RingHom.id ℝ) _ R
    congr 1
    ext (idx | idx)
    · refine Fin.addCases (fun s ↦ ?_) (fun j ↦ ?_) idx
      · refine Fin.lastCases ?_ (fun i ↦ ?_) s
        · simp [σ, pack, MvPolynomial.eval_X]
        · simp [σ, pack, MvPolynomial.eval_C]
      · simp [σ, pack, MvPolynomial.eval_X]
    · refine Fin.addCases (fun s ↦ ?_) (fun j ↦ ?_) idx
      · refine Fin.lastCases ?_ (fun i ↦ ?_) s
        · simp [σ, pack, MvPolynomial.eval_X]
        · simp [σ, pack, MvPolynomial.eval_C]
      · simp [σ, pack, MvPolynomial.eval_X]
  let W : Set (Fin (m + 1) → ℝ) :=
    {w | (∀ i : Fin p, evalExpPoly le_rfl (P' i) w = 0) ∧
      (∀ j : Fin (q + (m + 1)), 0 < evalExpPoly le_rfl (Q' j) w)}
  have hW_iff : ∀ w : Fin (m + 1) → ℝ,
      w ∈ W ↔ pack w ∈ wOpenCube (k + 1 + m) ∧
        (∀ i : Fin p, evalExpPoly le_rfl (P i) (pack w) = 0) ∧
        (∀ j : Fin q, 0 < evalExpPoly le_rfl (Q j) (pack w)) := by
    intro w
    have hcube : pack w ∈ wOpenCube (k + 1 + m) ↔
        ∀ r : Fin (m + 1), 0 < 1 - (w r) ^ 2 := by
      rw [← mem_openUnitCube_iff_one_sub_sq_pos, mem_wUnitCube_iff, mem_wUnitCube_iff]
      constructor
      · intro h r
        refine Fin.cases ?_ (fun j ↦ ?_) r
        · simpa [pack] using h (Fin.castAdd m (Fin.last k))
        · simpa [pack] using h (Fin.natAdd (k + 1) j)
      · intro h idx
        refine Fin.addCases (fun s ↦ ?_) (fun j ↦ ?_) idx
        · refine Fin.lastCases ?_ (fun i ↦ ?_) s
          · simpa [pack] using h 0
          · simpa [pack] using (mem_wUnitCube_iff.mp hva) i
        · simpa [pack] using h j.succ
    have hQ' : (∀ j : Fin (q + (m + 1)), 0 < evalExpPoly le_rfl (Q' j) w) ↔
        (∀ j : Fin q, 0 < evalExpPoly le_rfl (Q j) (pack w)) ∧
          (∀ r : Fin (m + 1), 0 < 1 - (w r) ^ 2) := by
      constructor
      · intro h
        refine ⟨fun j ↦ ?_, fun r ↦ ?_⟩
        · have hj := h (Fin.castAdd (m + 1) j)
          simpa only [Q', Fin.addCases_left, heval] using hj
        · have hr := h (Fin.natAdd q r)
          simpa only [Q', Fin.addCases_right, evalExpPoly_def, map_sub, map_one, map_pow,
            MvPolynomial.eval_X, Sum.elim_inl] using hr
      · rintro ⟨h1, h2⟩ j
        refine Fin.addCases (fun j₁ ↦ ?_) (fun r ↦ ?_) j
        · simpa only [Q', Fin.addCases_left, heval] using h1 j₁
        · simpa only [Q', Fin.addCases_right, evalExpPoly_def, map_sub, map_one, map_pow,
            MvPolynomial.eval_X, Sum.elim_inl] using h2 r
    simp only [W, Set.mem_ofPred_eq, P', heval, hQ', hcube]
    tauto
  have hW_comp := hK P' Q' hP'_deg hQ'_deg
  let f : (Fin (m + 1) → ℝ) → ℝ := fun w ↦ cubeToReal (w 0)
  have hf_cont : ContinuousOn f W :=
    continuousOn_cubeToReal.comp (continuous_apply (0 : Fin (m + 1))).continuousOn
      fun w hw ↦ by
        simpa [pack] using (mem_wUnitCube_iff.mp ((hW_iff w).mp hw).1)
          (Fin.castAdd m (Fin.last k))
  have himg_eq : f '' W =
      {t : ℝ | ∃ y : Fin m → ℝ,
        Fin.append (Fin.snoc (realToCubeVec a) (realToCube t)) y ∈
          {x | x ∈ wOpenCube (k + 1 + m) ∧
            (∀ i : Fin p, evalExpPoly le_rfl (P i) x = 0) ∧
            (∀ j : Fin q, 0 < evalExpPoly le_rfl (Q j) x)}} := by
    ext t
    simp only [Set.mem_image, Set.mem_ofPred_eq, f]
    constructor
    · rintro ⟨w, hwW, rfl⟩
      have hw := (hW_iff w).mp hwW
      have hw0 : w 0 ∈ Set.Ioo (-1 : ℝ) 1 := by
        simpa [pack] using (mem_wUnitCube_iff.mp hw.1) (Fin.castAdd m (Fin.last k))
      refine ⟨fun j ↦ w j.succ, ?_⟩
      simpa only [pack, va, realToCube_cubeToReal hw0] using hw
    · rintro ⟨y, hy⟩
      let w : Fin (m + 1) → ℝ := Fin.cons (realToCube t) y
      have hpack : pack w = Fin.append (Fin.snoc va (realToCube t)) y := by
        ext idx
        refine Fin.addCases (fun s ↦ ?_) (fun j ↦ ?_) idx
        · simp [pack, w]
        · simp [pack, w]
      refine ⟨w, (hW_iff w).mpr (by simpa only [hpack, va] using hy), ?_⟩
      exact cubeToReal_realToCube t
  have himg := ncard_connectedComponentIn_image_le hf_cont hW_comp.1 hW_comp.2
  simpa only [himg_eq] using himg

private lemma exists_fin_partition_of_union_components {L : ℕ} (K : Fin L → ℕ)
    (S : Fin L → Set ℝ)
    (hS : ∀ l : Fin L,
      ((fun t ↦ connectedComponentIn (S l) t) '' S l).Finite ∧
        ((fun t ↦ connectedComponentIn (S l) t) '' S l).ncard ≤ K l) :
    ∃ pts : Fin (2 * ∑ l : Fin L, K l) → ℝ,
      ∀ u v : ℝ, u < v → (∀ i, pts i < u ∨ v < pts i) →
        (u ∈ ⋃ l : Fin L, S l ↔ v ∈ ⋃ l : Fin L, S l) := by
  classical
  let endpts : Set ℝ → Finset ℝ := fun C ↦
    (if C.Nonempty ∧ BddBelow C then {sInf C} else ∅) ∪
      (if C.Nonempty ∧ BddAbove C then {sSup C} else ∅)
  have hend_card : ∀ C : Set ℝ, (endpts C).card ≤ 2 := fun C ↦ by
    refine (Finset.card_union_le _ _).trans ?_
    have h1 : (if C.Nonempty ∧ BddBelow C then ({sInf C} : Finset ℝ) else ∅).card ≤ 1 := by
      split_ifs <;> simp
    have h2 : (if C.Nonempty ∧ BddAbove C then ({sSup C} : Finset ℝ) else ∅).card ≤ 1 := by
      split_ifs <;> simp
    omega
  let comps (l : Fin L) : Finset (Set ℝ) := (hS l).1.toFinset
  let B : Finset ℝ := Finset.univ.biUnion fun l ↦ (comps l).biUnion endpts
  have hB_card : B.card ≤ 2 * ∑ l : Fin L, K l := by
    calc B.card
        ≤ ∑ l : Fin L, ((comps l).biUnion endpts).card := Finset.card_biUnion_le
      _ ≤ ∑ l : Fin L, ∑ C ∈ comps l, (endpts C).card :=
          Finset.sum_le_sum fun l _ ↦ Finset.card_biUnion_le
      _ ≤ ∑ l : Fin L, ∑ _C ∈ comps l, 2 :=
          Finset.sum_le_sum fun l _ ↦ Finset.sum_le_sum fun C _ ↦ hend_card C
      _ = ∑ l : Fin L, (comps l).card * 2 := by simp [Finset.sum_const]
      _ ≤ ∑ l : Fin L, K l * 2 := Finset.sum_le_sum fun l _ ↦ by
          have hc : (comps l).card =
              ((fun t ↦ connectedComponentIn (S l) t) '' S l).ncard := by
            rw [Set.ncard_eq_toFinset_card _ (hS l).1]
          exact Nat.mul_le_mul_right 2 (hc ▸ (hS l).2)
      _ = 2 * ∑ l : Fin L, K l := by rw [← Finset.sum_mul, mul_comm]
  let N : ℕ := 2 * ∑ l : Fin L, K l
  have hpts : ∃ pts : Fin N → ℝ, ∀ b ∈ B, ∃ i : Fin N, pts i = b := by
    by_cases hBne : B.Nonempty
    · obtain ⟨b₀, hb₀⟩ := hBne
      let eB := B.equivFin
      refine ⟨fun i ↦ if h : i.val < B.card then (eB.symm ⟨i.val, h⟩).val else b₀,
        fun b hb ↦ ?_⟩
      let j : Fin B.card := eB ⟨b, hb⟩
      refine ⟨⟨j.val, j.isLt.trans_le hB_card⟩, ?_⟩
      simp only [j.isLt, ↓reduceDIte]
      exact congrArg Subtype.val (eB.symm_apply_apply ⟨b, hb⟩)
    · rw [Finset.not_nonempty_iff_eq_empty] at hBne
      exact ⟨fun _ ↦ 0, fun b hb ↦ by simp [hBne] at hb⟩
  obtain ⟨pts, hpts_cov⟩ := hpts
  refine ⟨pts, fun u v huv hno ↦ ?_⟩
  have hnoB : ∀ b ∈ B, b < u ∨ v < b := fun b hb ↦ by
    obtain ⟨i, rfl⟩ := hpts_cov b hb
    exact hno i
  have hcomp_iff : ∀ (l : Fin L) (C : Set ℝ), C ∈ comps l → (u ∈ C ↔ v ∈ C) := by
    intro l C hC
    have hCmem : C ∈ (fun t ↦ connectedComponentIn (S l) t) '' S l :=
      (hS l).1.mem_toFinset.mp hC
    rcases hCmem with ⟨x₀, hx₀, rfl⟩
    have hord := (isConnected_connectedComponentIn_iff.mpr hx₀).isPreconnected.ordConnected
    have hsub_end : endpts (connectedComponentIn (S l) x₀) ⊆ B := fun b hb ↦
      Finset.mem_biUnion.mpr ⟨l, Finset.mem_univ l, Finset.mem_biUnion.mpr ⟨_, hC, hb⟩⟩
    constructor
    · intro hu
      by_contra hv
      have hbdd : BddAbove (connectedComponentIn (S l) x₀) := ⟨v, fun z hz ↦ by
        by_contra hgt
        exact hv (hord.out hu hz ⟨huv.le, le_of_not_ge hgt⟩)⟩
      have hne : (connectedComponentIn (S l) x₀).Nonempty := ⟨u, hu⟩
      have hsup_mem : sSup (connectedComponentIn (S l) x₀) ∈ B :=
        hsub_end (Finset.mem_union_right _ (by simp [hne, hbdd]))
      have h1 : u ≤ sSup (connectedComponentIn (S l) x₀) := le_csSup hbdd hu
      have h2 : sSup (connectedComponentIn (S l) x₀) ≤ v := csSup_le hne fun z hz ↦ by
        by_contra hgt
        exact hv (hord.out hu hz ⟨huv.le, le_of_not_ge hgt⟩)
      rcases hnoB _ hsup_mem with hlt | hgt <;> linarith
    · intro hv
      by_contra hu
      have hbdd : BddBelow (connectedComponentIn (S l) x₀) := ⟨u, fun z hz ↦ by
        by_contra hlt
        exact hu (hord.out hz hv ⟨le_of_not_ge hlt, huv.le⟩)⟩
      have hne : (connectedComponentIn (S l) x₀).Nonempty := ⟨v, hv⟩
      have hinf_mem : sInf (connectedComponentIn (S l) x₀) ∈ B :=
        hsub_end (Finset.mem_union_left _ (by simp [hne, hbdd]))
      have h1 : u ≤ sInf (connectedComponentIn (S l) x₀) := le_csInf hne fun z hz ↦ by
        by_contra hlt
        exact hu (hord.out hz hv ⟨le_of_not_ge hlt, huv.le⟩)
      have h2 : sInf (connectedComponentIn (S l) x₀) ≤ v := csInf_le hbdd hv
      rcases hnoB _ hinf_mem with hlt | hgt <;> linarith
  simp only [Set.mem_iUnion]
  constructor
  · rintro ⟨l, hu⟩
    have hC : connectedComponentIn (S l) u ∈ comps l :=
      (hS l).1.mem_toFinset.mpr ⟨u, hu, rfl⟩
    have hv := (hcomp_iff l _ hC).mp (mem_connectedComponentIn hu)
    exact ⟨l, connectedComponentIn_subset (S l) u hv⟩
  · rintro ⟨l, hv⟩
    have hC : connectedComponentIn (S l) v ∈ comps l :=
      (hS l).1.mem_toFinset.mpr ⟨v, hv, rfl⟩
    have hu := (hcomp_iff l _ hC).mpr (mem_connectedComponentIn hv)
    exact ⟨l, connectedComponentIn_subset (S l) v hu⟩

private noncomputable def uniformPartFormula {k : ℕ} (φ : Lr.Formula (Fin (k + 1))) (N : ℕ) :
    Lr.Formula (Fin k) :=
  let g : Fin k → Lr.Term (Fin k ⊕ Fin (N + 2)) := fun i ↦ Term.var (Sum.inl i)
  let tu : Lr.Term (Fin k ⊕ Fin (N + 2)) := Term.var (Sum.inr (Fin.castSucc (Fin.last N)))
  let tv : Lr.Term (Fin k ⊕ Fin (N + 2)) := Term.var (Sum.inr (Fin.last (N + 1)))
  let tb (i : Fin N) : Lr.Term (Fin k ⊕ Fin (N + 2)) :=
    Term.var (Sum.inr (Fin.castAdd 2 i))
  let avoid : Lr.BoundedFormula (Fin k) (N + 2) :=
    bigAndFin fun i : Fin N ↦ reLtForm rexpFunctionFamily (tb i) tu ⊔
      reLtForm rexpFunctionFamily tv (tb i)
  let body : Lr.BoundedFormula (Fin k) (N + 2) :=
    reLtForm rexpFunctionFamily tu tv ⟹
      (avoid ⟹ (substLastFormula φ g tu ⇔ substLastFormula φ g tv))
  exsFormula body.all.all

private lemma realize_all2_iff {M : Type*} [Lr.Structure M] {α : Type*} {n : ℕ}
    (φ : Lr.BoundedFormula α (n + 2)) (v : α → M) (xs : Fin n → M) :
    φ.all.all.Realize v xs ↔ ∀ u v' : M, φ.Realize v (Fin.snoc (Fin.snoc xs u) v') := by
  simp only [BoundedFormula.realize_all]

private lemma realize_uniformPartFormula_real {k : ℕ} (φ : Lr.Formula (Fin (k + 1))) (N : ℕ)
    (a : Fin k → ℝ) :
    (uniformPartFormula φ N).Realize a ↔
      ∃ b : Fin N → ℝ, ∀ u v : ℝ, u < v → (∀ i : Fin N, b i < u ∨ v < b i) →
        (φ.Realize (Fin.snoc a u) ↔ φ.Realize (Fin.snoc a v)) := by
  rw [uniformPartFormula, realize_exsFormula]
  refine exists_congr fun b ↦ ?_
  rw [realize_all2_iff]
  refine forall_congr' fun u ↦ forall_congr' fun v ↦ ?_
  simp only [BoundedFormula.realize_imp, BoundedFormula.realize_iff, realize_bigAndFin,
    BoundedFormula.realize_sup, realize_reLtForm, realize_substLastFormula,
    Term.realize_var, Sum.elim_inl, Sum.elim_inr, real_relMap_le, not_le]
  have htu : (Fin.snoc (Fin.snoc b u) v : Fin (N + 2) → ℝ)
      (Fin.castSucc (Fin.last N)) = u := by
    rw [Fin.snoc_castSucc, Fin.snoc_last]
  have htv : (Fin.snoc (Fin.snoc b u) v : Fin (N + 2) → ℝ)
      (Fin.last (N + 1)) = v := Fin.snoc_last _ _
  have htb : ∀ i : Fin N, (Fin.snoc (Fin.snoc b u) v : Fin (N + 2) → ℝ)
      (Fin.castAdd 2 i) = b i := fun i ↦ by
    change (Fin.snoc (Fin.snoc b u) v : Fin (N + 2) → ℝ) i.castSucc.castSucc = b i
    rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
  simp only [htu, htv, htb]

private lemma realize_uniformPartFormula_rc {k : ℕ} (φ : Lr.Formula (Fin (k + 1))) (N : ℕ)
    {M : Type*} [Lr.Structure M] [M ⊨ realExpansionTheory rexpFunctionFamily]
    (a : Fin k → RexpCarrier M) :
    (uniformPartFormula φ N).Realize a ↔
      ∃ b : Fin N → RexpCarrier M, ∀ u v : RexpCarrier M, u < v →
        (∀ i : Fin N, b i < u ∨ v < b i) →
        (φ.Realize (Fin.snoc a u) ↔ φ.Realize (Fin.snoc a v)) := by
  rw [uniformPartFormula, realize_exsFormula]
  refine exists_congr fun b ↦ ?_
  rw [realize_all2_iff]
  refine forall_congr' fun u ↦ forall_congr' fun v ↦ ?_
  simp only [BoundedFormula.realize_imp, BoundedFormula.realize_iff, realize_bigAndFin,
    BoundedFormula.realize_sup, realize_reLtForm, realize_substLastFormula,
    Term.realize_var, Sum.elim_inl, Sum.elim_inr, rc_relMap_le, not_le]
  have htu : (Fin.snoc (Fin.snoc b u) v : Fin (N + 2) → RexpCarrier M)
      (Fin.castSucc (Fin.last N)) = u := by
    rw [Fin.snoc_castSucc, Fin.snoc_last]
  have htv : (Fin.snoc (Fin.snoc b u) v : Fin (N + 2) → RexpCarrier M)
      (Fin.last (N + 1)) = v := Fin.snoc_last _ _
  have htb : ∀ i : Fin N, (Fin.snoc (Fin.snoc b u) v : Fin (N + 2) → RexpCarrier M)
      (Fin.castAdd 2 i) = b i := fun i ↦ by
    change (Fin.snoc (Fin.snoc b u) v : Fin (N + 2) → RexpCarrier M) i.castSucc.castSucc = b i
    rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
  simp only [htu, htv, htb]

private noncomputable def partWitnessFormula {k : ℕ} (φ : Lr.Formula (Fin (k + 1))) (N : ℕ) :
    Lr.Formula (Fin (k + N)) :=
  let tu : Lr.Term (Fin (k + N) ⊕ Fin 2) := Term.var (Sum.inr 0)
  let tv : Lr.Term (Fin (k + N) ⊕ Fin 2) := Term.var (Sum.inr 1)
  let ga : Fin k → Lr.Term (Fin (k + N) ⊕ Fin 2) :=
    fun i ↦ Term.var (Sum.inl (Fin.castAdd N i))
  let tb (i : Fin N) : Lr.Term (Fin (k + N) ⊕ Fin 2) :=
    Term.var (Sum.inl (Fin.natAdd k i))
  let avoid : Lr.BoundedFormula (Fin (k + N)) 2 :=
    bigAndFin fun i : Fin N ↦ reLtForm rexpFunctionFamily (tb i) tu ⊔
      reLtForm rexpFunctionFamily tv (tb i)
  (reLtForm rexpFunctionFamily tu tv ⟹
    (avoid ⟹ (substLastFormula φ ga tu ⇔ substLastFormula φ ga tv))).all.all

private lemma realize_partWitnessFormula_rc {k : ℕ} (φ : Lr.Formula (Fin (k + 1))) (N : ℕ)
    {P : Type*} [Lr.Structure P] [P ⊨ realExpansionTheory rexpFunctionFamily]
    (a' : Fin k → RexpCarrier P) (b' : Fin N → RexpCarrier P) :
    (partWitnessFormula φ N).Realize (Fin.append a' b') ↔
      ∀ u v : RexpCarrier P, u < v → (∀ i : Fin N, b' i < u ∨ v < b' i) →
        (φ.Realize (Fin.snoc a' u) ↔ φ.Realize (Fin.snoc a' v)) := by
  rw [Formula.Realize, partWitnessFormula, realize_all2_iff]
  refine forall_congr' fun u ↦ forall_congr' fun v ↦ ?_
  simp only [BoundedFormula.realize_imp, BoundedFormula.realize_iff, realize_bigAndFin,
    BoundedFormula.realize_sup, realize_reLtForm, realize_substLastFormula,
    Term.realize_var, Sum.elim_inl, Sum.elim_inr, rc_relMap_le, not_le,
    Fin.append_left, Fin.append_right]
  have h0 : ∀ xs : Fin 0 → RexpCarrier P,
      (Fin.snoc (Fin.snoc xs u) v : Fin 2 → RexpCarrier P) 0 = u := fun _ ↦ rfl
  have h1 : ∀ xs : Fin 0 → RexpCarrier P,
      (Fin.snoc (Fin.snoc xs u) v : Fin 2 → RexpCarrier P) 1 = v := fun _ ↦ rfl
  simp only [h0, h1]

@[expose] public section

/-- **Uniform First-Order O-Minimality for `Th(ℝ_rexp)`**: for every `L_rexp`-formula `φ(a, t)`,
there is a uniform `N : ℕ` such that in every model `M ⊨ Th(ℝ_rexp)` and for every parameter
tuple `a : Fin k → RexpCarrier M`, there exist `N` points partitioning the line into intervals
where `φ(a, ·)` has constant truth value. -/
theorem exists_uniform_partition_rexp {k : ℕ}
    (φ : (realExpansion rexpFunctionFamily).Formula (Fin (k + 1))) :
    ∃ N : ℕ, ∀ {M : Type*} [(realExpansion rexpFunctionFamily).Structure M]
      [M ⊨ realExpansionTheory rexpFunctionFamily] (a : Fin k → RexpCarrier M),
      ∃ b : Fin N → RexpCarrier M, ∀ u v : RexpCarrier M, u < v →
        (∀ i : Fin N, b i < u ∨ v < b i) →
        (φ.Realize (Fin.snoc a u) ↔ φ.Realize (Fin.snoc a v)) := by
  let E : Set (Fin (k + 1) → ℝ) := {z | φ.Realize z}
  have hE_def : (Set.univ : Set ℝ).Definable (realExpansion rexpFunctionFamily) E :=
    ⟨((realExpansion rexpFunctionFamily).lhomWithConstants
        (Set.univ : Set ℝ)).onBoundedFormula φ,
      by ext x; simp [E, Formula.Realize, LHom.realize_onBoundedFormula]⟩
  have hE_ex : IsExistentialDefinableIn rexpFunctionFamily E :=
    hasExistentialDefinableElimination_rexp (k + 1) E hE_def
  obtain ⟨L, m, X, hX_basic, hX_eq⟩ :=
    exists_fin_basicExpOpenCube_of_isExistentialDefinableIn_rexp hE_ex
  have hbound : ∀ l : Fin L, ∃ Kl : ℕ, ∀ a : Fin k → ℝ,
      let Sl : Set ℝ :=
        {t : ℝ | ∃ y : Fin (m l) → ℝ,
          Fin.append (Fin.snoc (realToCubeVec a) (realToCube t)) y ∈ X l}
      ((fun t ↦ connectedComponentIn Sl t) '' Sl).Finite ∧
        ((fun t ↦ connectedComponentIn Sl t) '' Sl).ncard ≤ Kl :=
    fun l ↦ exists_slice_component_bound (hX_basic l)
  choose K hK using hbound
  refine ⟨2 * ∑ l : Fin L, K l, fun {M} _ _ a ↦ ?_⟩
  rw [← realize_uniformPartFormula_rc]
  refine realize_realExpansionFormula_of_real (F := rexpFunctionFamily)
    (uniformPartFormula φ (2 * ∑ l : Fin L, K l)) (fun ar ↦ ?_) a
  rw [realize_uniformPartFormula_real]
  let S (l : Fin L) : Set ℝ :=
    {t : ℝ | ∃ y : Fin (m l) → ℝ,
      Fin.append (Fin.snoc (realToCubeVec ar) (realToCube t)) y ∈ X l}
  obtain ⟨pts, hpts⟩ := exists_fin_partition_of_union_components K S (fun l ↦ hK l ar)
  refine ⟨pts, fun u v huv hno ↦ ?_⟩
  have hmem : ∀ t : ℝ, φ.Realize (Fin.snoc ar t) ↔ t ∈ ⋃ l : Fin L, S l := fun t ↦ by
    have hv : Fin.snoc (realToCubeVec ar) (realToCube t) = realToCubeVec (Fin.snoc ar t) := by
      ext i
      cases i using Fin.lastCases with
      | last => simp
      | cast j => simp
    have hcube : realToCubeVec (Fin.snoc ar t) ∈ wOpenCube (k + 1) :=
      realToCubeVec_mem_openUnitCube _
    have heq_t : Fin.snoc ar t ∈ E ↔
        realToCubeVec (Fin.snoc ar t) ∈
          {v : Fin (k + 1) → ℝ | v ∈ wOpenCube (k + 1) ∧ cubeToRealVec v ∈ E} := by
      simp only [Set.mem_ofPred_eq, hcube, true_and, cubeToRealVec_realToCubeVec]
    change Fin.snoc ar t ∈ E ↔ _
    rw [heq_t, hX_eq]
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, S, hv]
  rw [hmem u, hmem v]
  exact hpts u v huv hno

/-- An open interval or ray in `RexpCarrier K` whose endpoints (if any) come from
`rexpCarrierHom e` for an `L_rexp`-embedding `e : M ↪[L_rexp] K`. -/
inductive IsMOpenInterval {M K : Type*}
    [(realExpansion rexpFunctionFamily).Structure M] [M ⊨ realExpansionTheory rexpFunctionFamily]
    [(realExpansion rexpFunctionFamily).Structure K] [K ⊨ realExpansionTheory rexpFunctionFamily]
    (e : M ↪[realExpansion rexpFunctionFamily] K) : Set (RexpCarrier K) → Prop
  | univ : IsMOpenInterval e Set.univ
  | Iio (b : RexpCarrier M) : IsMOpenInterval e (Set.Iio (rexpCarrierHom e b))
  | Ioi (a : RexpCarrier M) : IsMOpenInterval e (Set.Ioi (rexpCarrierHom e a))
  | Ioo (a b : RexpCarrier M) (hab : a < b) :
      IsMOpenInterval e (Set.Ioo (rexpCarrierHom e a) (rexpCarrierHom e b))

/-- Every `IsMOpenInterval` containing `t` contains a nonempty open subinterval around `t`. -/
lemma IsMOpenInterval.exists_Ioo_subset {M K : Type*}
    [(realExpansion rexpFunctionFamily).Structure M] [M ⊨ realExpansionTheory rexpFunctionFamily]
    [(realExpansion rexpFunctionFamily).Structure K] [K ⊨ realExpansionTheory rexpFunctionFamily]
    {e : M ↪[realExpansion rexpFunctionFamily] K} {I : Set (RexpCarrier K)}
    (hI : IsMOpenInterval e I) {t : RexpCarrier K} (ht : t ∈ I) :
    ∃ u v : RexpCarrier K, u < t ∧ t < v ∧ Set.Ioo u v ⊆ I := by
  cases hI with
  | univ => exact ⟨t - 1, t + 1, sub_lt_self t zero_lt_one, lt_add_one t, fun _ _ ↦ trivial⟩
  | Iio b =>
    exact ⟨t - 1, rexpCarrierHom e b, sub_lt_self t zero_lt_one, ht, fun _ hx ↦ hx.2⟩
  | Ioi a =>
    exact ⟨rexpCarrierHom e a, t + 1, ht, lt_add_one t, fun _ hx ↦ hx.1⟩
  | Ioo a b _ =>
    exact ⟨rexpCarrierHom e a, rexpCarrierHom e b, ht.1, ht.2, Set.Subset.rfl⟩

/-- Intersection of two `IsMOpenInterval`s containing a common point `t` is again an
`IsMOpenInterval`. -/
lemma IsMOpenInterval.inter {M K : Type*}
    [(realExpansion rexpFunctionFamily).Structure M] [M ⊨ realExpansionTheory rexpFunctionFamily]
    [(realExpansion rexpFunctionFamily).Structure K] [K ⊨ realExpansionTheory rexpFunctionFamily]
    {e : M ↪[realExpansion rexpFunctionFamily] K} {I₁ I₂ : Set (RexpCarrier K)}
    (h₁ : IsMOpenInterval e I₁) (h₂ : IsMOpenInterval e I₂)
    {t : RexpCarrier K} (ht₁ : t ∈ I₁) (ht₂ : t ∈ I₂) :
    IsMOpenInterval e (I₁ ∩ I₂) := by
  have hmax : ∀ a₁ a₂ : RexpCarrier M,
      rexpCarrierHom e (max a₁ a₂) = max (rexpCarrierHom e a₁) (rexpCarrierHom e a₂) :=
    fun a₁ a₂ ↦ (rexpCarrierHom_strictMono e).monotone.map_max
  have hmin : ∀ b₁ b₂ : RexpCarrier M,
      rexpCarrierHom e (min b₁ b₂) = min (rexpCarrierHom e b₁) (rexpCarrierHom e b₂) :=
    fun b₁ b₂ ↦ (rexpCarrierHom_strictMono e).monotone.map_min
  have hlt_of : ∀ {a b : RexpCarrier M},
      rexpCarrierHom e a < t → t < rexpCarrierHom e b → a < b := fun h1 h2 ↦
    (rexpCarrierHom_strictMono e).lt_iff_lt.mp (h1.trans h2)
  cases h₁ with
  | univ => simpa using h₂
  | Iio b₁ =>
    cases h₂ with
    | univ => simpa using IsMOpenInterval.Iio (e := e) b₁
    | Iio b₂ =>
      have : Set.Iio (rexpCarrierHom e b₁) ∩ Set.Iio (rexpCarrierHom e b₂) =
          Set.Iio (rexpCarrierHom e (min b₁ b₂)) := by rw [Set.Iio_inter_Iio, hmin]
      rw [this]; exact IsMOpenInterval.Iio _
    | Ioi a₂ =>
      rw [Set.inter_comm, Set.Ioi_inter_Iio]
      exact IsMOpenInterval.Ioo a₂ b₁ (hlt_of ht₂ ht₁)
    | Ioo a₂ b₂ _ =>
      have : Set.Iio (rexpCarrierHom e b₁) ∩
          Set.Ioo (rexpCarrierHom e a₂) (rexpCarrierHom e b₂) =
          Set.Ioo (rexpCarrierHom e a₂) (rexpCarrierHom e (min b₁ b₂)) := by
        ext x; simp [hmin]; tauto
      rw [this]
      exact IsMOpenInterval.Ioo a₂ (min b₁ b₂)
        (hlt_of ht₂.1 (by rw [hmin]; exact lt_min ht₁ ht₂.2))
  | Ioi a₁ =>
    cases h₂ with
    | univ => simpa using IsMOpenInterval.Ioi (e := e) a₁
    | Iio b₂ =>
      rw [Set.Ioi_inter_Iio]
      exact IsMOpenInterval.Ioo a₁ b₂ (hlt_of ht₁ ht₂)
    | Ioi a₂ =>
      have : Set.Ioi (rexpCarrierHom e a₁) ∩ Set.Ioi (rexpCarrierHom e a₂) =
          Set.Ioi (rexpCarrierHom e (max a₁ a₂)) := by rw [Set.Ioi_inter_Ioi, hmax]
      rw [this]; exact IsMOpenInterval.Ioi _
    | Ioo a₂ b₂ _ =>
      have : Set.Ioi (rexpCarrierHom e a₁) ∩
          Set.Ioo (rexpCarrierHom e a₂) (rexpCarrierHom e b₂) =
          Set.Ioo (rexpCarrierHom e (max a₁ a₂)) (rexpCarrierHom e b₂) := by
        ext x; simp [hmax]; tauto
      rw [this]
      exact IsMOpenInterval.Ioo (max a₁ a₂) b₂
        (hlt_of (by rw [hmax]; exact max_lt ht₁ ht₂.1) ht₂.2)
  | Ioo a₁ b₁ _ =>
    cases h₂ with
    | univ => simpa using IsMOpenInterval.Ioo (e := e) a₁ b₁ (hlt_of ht₁.1 ht₁.2)
    | Iio b₂ =>
      have : Set.Ioo (rexpCarrierHom e a₁) (rexpCarrierHom e b₁) ∩
          Set.Iio (rexpCarrierHom e b₂) =
          Set.Ioo (rexpCarrierHom e a₁) (rexpCarrierHom e (min b₁ b₂)) := by
        ext x; simp [hmin]; tauto
      rw [this]
      exact IsMOpenInterval.Ioo a₁ (min b₁ b₂)
        (hlt_of ht₁.1 (by rw [hmin]; exact lt_min ht₁.2 ht₂))
    | Ioi a₂ =>
      have : Set.Ioo (rexpCarrierHom e a₁) (rexpCarrierHom e b₁) ∩
          Set.Ioi (rexpCarrierHom e a₂) =
          Set.Ioo (rexpCarrierHom e (max a₁ a₂)) (rexpCarrierHom e b₁) := by
        ext x; simp [hmax]; tauto
      rw [this]
      exact IsMOpenInterval.Ioo (max a₁ a₂) b₁
        (hlt_of (by rw [hmax]; exact max_lt ht₁.1 ht₂) ht₁.2)
    | Ioo a₂ b₂ _ =>
      have : Set.Ioo (rexpCarrierHom e a₁) (rexpCarrierHom e b₁) ∩
          Set.Ioo (rexpCarrierHom e a₂) (rexpCarrierHom e b₂) =
          Set.Ioo (rexpCarrierHom e (max a₁ a₂)) (rexpCarrierHom e (min b₁ b₂)) := by
        rw [Set.Ioo_inter_Ioo, hmax, hmin]
      rw [this]
      exact IsMOpenInterval.Ioo (max a₁ a₂) (min b₁ b₂)
        (hlt_of (by rw [hmax]; exact max_lt ht₁.1 ht₂.1)
          (by rw [hmin]; exact lt_min ht₁.2 ht₂.2))

/-- For any `t ∈ RexpCarrier K \ range (rexpCarrierHom e)` and `L_rexp(M)`-formula
`φ(e ∘ a, ·)`, there exists an `IsMOpenInterval e I` containing `t` on which `φ(e ∘ a, ·)`
has constant truth value. -/
theorem exists_MOpenInterval_const_of_not_mem_range {M K : Type*}
    [(realExpansion rexpFunctionFamily).Structure M] [M ⊨ realExpansionTheory rexpFunctionFamily]
    [(realExpansion rexpFunctionFamily).Structure K] [K ⊨ realExpansionTheory rexpFunctionFamily]
    (e : M ↪[realExpansion rexpFunctionFamily] K) {k : ℕ}
    (φ : (realExpansion rexpFunctionFamily).Formula (Fin (k + 1)))
    (a : Fin k → RexpCarrier M) {t : RexpCarrier K}
    (ht : t ∉ Set.range (rexpCarrierHom e)) :
    ∃ I : Set (RexpCarrier K), IsMOpenInterval e I ∧ t ∈ I ∧
      ∀ s ∈ I, φ.Realize (Fin.snoc (fun i ↦ rexpCarrierHom e (a i)) s) ↔
        φ.Realize (Fin.snoc (fun i ↦ rexpCarrierHom e (a i)) t) := by
  classical
  obtain ⟨N, hN⟩ := exists_uniform_partition_rexp φ
  obtain ⟨b, hb⟩ := hN a
  have hψ_M : (partWitnessFormula φ N).Realize (Fin.append a b) :=
    (realize_partWitnessFormula_rc φ N a b).mpr hb
  have hψ_K : (partWitnessFormula φ N).Realize (Fin.append (fun i ↦ rexpCarrierHom e (a i))
      (fun i ↦ rexpCarrierHom e (b i))) := by
    have heq : Fin.append (fun i ↦ rexpCarrierHom e (a i)) (fun i ↦ rexpCarrierHom e (b i)) =
        fun j ↦ rexpCarrierHom e (Fin.append a b j) := by
      ext j; refine Fin.addCases (fun i ↦ by simp) (fun i ↦ by simp) j
    rw [heq, rexpCarrierHom_realize_iff]
    exact hψ_M
  have hbK := (realize_partWitnessFormula_rc φ N (fun i ↦ rexpCarrierHom e (a i))
    (fun i ↦ rexpCarrierHom e (b i))).mp hψ_K
  have hne_b : ∀ i : Fin N, rexpCarrierHom e (b i) ≠ t := fun i heq ↦ ht ⟨b i, heq⟩
  let lo : Finset (RexpCarrier M) :=
    (Finset.univ.filter fun i : Fin N ↦ rexpCarrierHom e (b i) < t).image b
  let hi : Finset (RexpCarrier M) :=
    (Finset.univ.filter fun i : Fin N ↦ t < rexpCarrierHom e (b i)).image b
  have hconst_of_no_between : ∀ s : RexpCarrier K,
      (∀ i : Fin N, (rexpCarrierHom e (b i) < t → rexpCarrierHom e (b i) < s) ∧
        (t < rexpCarrierHom e (b i) → s < rexpCarrierHom e (b i))) →
      (φ.Realize (Fin.snoc (fun i ↦ rexpCarrierHom e (a i)) s) ↔
        φ.Realize (Fin.snoc (fun i ↦ rexpCarrierHom e (a i)) t)) := by
    intro s hs
    rcases lt_trichotomy s t with hst | rfl | hts
    · refine hbK s t hst fun i ↦ ?_
      rcases lt_or_gt_of_ne (hne_b i) with hlt | hgt
      · exact Or.inl ((hs i).1 hlt)
      · exact Or.inr hgt
    · exact Iff.rfl
    · refine (hbK t s hts fun i ↦ ?_).symm
      rcases lt_or_gt_of_ne (hne_b i) with hlt | hgt
      · exact Or.inl hlt
      · exact Or.inr ((hs i).2 hgt)
  by_cases hlo : lo.Nonempty <;> by_cases hhi : hi.Nonempty
  · let m₁ : RexpCarrier M := lo.max' hlo
    let m₂ : RexpCarrier M := hi.min' hhi
    have hm₁_lt : rexpCarrierHom e m₁ < t := by
      obtain ⟨i, hi_mem, him⟩ := Finset.mem_image.mp (Finset.max'_mem lo hlo)
      change rexpCarrierHom e (lo.max' hlo) < t
      rw [← him]; exact (Finset.mem_filter.mp hi_mem).2
    have ht_lt_m₂ : t < rexpCarrierHom e m₂ := by
      obtain ⟨i, hi_mem, him⟩ := Finset.mem_image.mp (Finset.min'_mem hi hhi)
      change t < rexpCarrierHom e (hi.min' hhi)
      rw [← him]; exact (Finset.mem_filter.mp hi_mem).2
    have hm₁m₂ : m₁ < m₂ :=
      (rexpCarrierHom_strictMono e).lt_iff_lt.mp (hm₁_lt.trans ht_lt_m₂)
    refine ⟨Set.Ioo (rexpCarrierHom e m₁) (rexpCarrierHom e m₂),
      IsMOpenInterval.Ioo m₁ m₂ hm₁m₂, ⟨hm₁_lt, ht_lt_m₂⟩, fun s hs ↦ ?_⟩
    refine hconst_of_no_between s fun i ↦ ⟨fun hlt ↦ ?_, fun hgt ↦ ?_⟩
    · have hle : b i ≤ m₁ := Finset.le_max' lo (b i)
        (Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, rfl⟩)
      exact ((rexpCarrierHom_le_iff e _ _).mpr hle).trans_lt hs.1
    · have hle : m₂ ≤ b i := Finset.min'_le hi (b i)
        (Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩, rfl⟩)
      exact hs.2.trans_le ((rexpCarrierHom_le_iff e _ _).mpr hle)
  · let m₁ : RexpCarrier M := lo.max' hlo
    have hm₁_lt : rexpCarrierHom e m₁ < t := by
      obtain ⟨i, hi_mem, him⟩ := Finset.mem_image.mp (Finset.max'_mem lo hlo)
      change rexpCarrierHom e (lo.max' hlo) < t
      rw [← him]; exact (Finset.mem_filter.mp hi_mem).2
    refine ⟨Set.Ioi (rexpCarrierHom e m₁), IsMOpenInterval.Ioi m₁, hm₁_lt,
      fun s hs ↦ ?_⟩
    refine hconst_of_no_between s fun i ↦ ⟨fun hlt ↦ ?_, fun hgt ↦ ?_⟩
    · have hle : b i ≤ m₁ := Finset.le_max' lo (b i)
        (Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, rfl⟩)
      exact ((rexpCarrierHom_le_iff e _ _).mpr hle).trans_lt hs
    · exact (hhi ⟨b i, Finset.mem_image.mpr
        ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩, rfl⟩⟩).elim
  · let m₂ : RexpCarrier M := hi.min' hhi
    have ht_lt_m₂ : t < rexpCarrierHom e m₂ := by
      obtain ⟨i, hi_mem, him⟩ := Finset.mem_image.mp (Finset.min'_mem hi hhi)
      change t < rexpCarrierHom e (hi.min' hhi)
      rw [← him]; exact (Finset.mem_filter.mp hi_mem).2
    refine ⟨Set.Iio (rexpCarrierHom e m₂), IsMOpenInterval.Iio m₂, ht_lt_m₂,
      fun s hs ↦ ?_⟩
    refine hconst_of_no_between s fun i ↦ ⟨fun hlt ↦ ?_, fun hgt ↦ ?_⟩
    · exact (hlo ⟨b i, Finset.mem_image.mpr
        ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, rfl⟩⟩).elim
    · have hle : m₂ ≤ b i := Finset.min'_le hi (b i)
        (Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩, rfl⟩)
      exact hs.trans_le ((rexpCarrierHom_le_iff e _ _).mpr hle)
  · refine ⟨Set.univ, IsMOpenInterval.univ, trivial, fun s _ ↦ ?_⟩
    refine hconst_of_no_between s fun i ↦ ⟨fun hlt ↦ ?_, fun hgt ↦ ?_⟩
    · exact (hlo ⟨b i, Finset.mem_image.mpr
        ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, rfl⟩⟩).elim
    · exact (hhi ⟨b i, Finset.mem_image.mpr
        ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩, rfl⟩⟩).elim

/-- **Dense-on-`ℝ` Transfer Lemma**: if `φ(a, ·)` holds on a dense set of `ℝ` for every
parameter tuple `a : Fin k → ℝ`, then for any `t ∈ RexpCarrier K \ range (rexpCarrierHom e)`
and `a : Fin k → RexpCarrier M`, `φ(e ∘ a, ·)` holds on an entire `IsMOpenInterval e I`
containing `t`. -/
theorem exists_MOpenInterval_forall_of_dense_real {M K : Type*}
    [(realExpansion rexpFunctionFamily).Structure M] [M ⊨ realExpansionTheory rexpFunctionFamily]
    [(realExpansion rexpFunctionFamily).Structure K] [K ⊨ realExpansionTheory rexpFunctionFamily]
    (e : M ↪[realExpansion rexpFunctionFamily] K) {k : ℕ}
    (φ : (realExpansion rexpFunctionFamily).Formula (Fin (k + 1)))
    (hdense : ∀ (a : Fin k → ℝ) (u v : ℝ), u < v →
      ∃ s : ℝ, u < s ∧ s < v ∧ φ.Realize (Fin.snoc a s))
    (a : Fin k → RexpCarrier M) {t : RexpCarrier K}
    (ht : t ∉ Set.range (rexpCarrierHom e)) :
    ∃ I : Set (RexpCarrier K), IsMOpenInterval e I ∧ t ∈ I ∧
      ∀ s ∈ I, φ.Realize (Fin.snoc (fun i ↦ rexpCarrierHom e (a i)) s) := by
  obtain ⟨I, hI, htI, hconst⟩ := exists_MOpenInterval_const_of_not_mem_range e φ a ht
  obtain ⟨u, v, hut, htv, huvI⟩ := hI.exists_Ioo_subset htI
  let g3 : Fin k → Lr.Term (Fin k ⊕ Fin 3) := fun i ↦ Term.var (Sum.inl i)
  let tu2 : Lr.Term (Fin k ⊕ Fin 2) := Term.var (Sum.inr 0)
  let tv2 : Lr.Term (Fin k ⊕ Fin 2) := Term.var (Sum.inr 1)
  let tu3 : Lr.Term (Fin k ⊕ Fin 3) := Term.var (Sum.inr 0)
  let tv3 : Lr.Term (Fin k ⊕ Fin 3) := Term.var (Sum.inr 1)
  let ts3 : Lr.Term (Fin k ⊕ Fin 3) := Term.var (Sum.inr 2)
  let inner : Lr.BoundedFormula (Fin k) 2 :=
    reLtForm rexpFunctionFamily tu2 tv2 ⟹
      ((reLtForm rexpFunctionFamily tu3 ts3 ⊓ reLtForm rexpFunctionFamily ts3 tv3 ⊓
        substLastFormula φ g3 ts3).ex)
  let denseForm : Lr.Formula (Fin k) := inner.all.all
  have hdense_K := realize_realExpansionFormula_of_real (F := rexpFunctionFamily)
    (M := RexpCarrier K) denseForm (fun ar ↦ by
      change inner.all.all.Realize ar Fin.elim0
      rw [BoundedFormula.realize_all]
      intro u'
      rw [BoundedFormula.realize_all]
      intro v'
      simp only [inner, BoundedFormula.realize_imp, BoundedFormula.realize_ex,
        BoundedFormula.realize_inf, realize_reLtForm, realize_substLastFormula,
        real_relMap_le, not_le]
      intro huv'
      obtain ⟨s', h1, h2, h3⟩ := hdense ar u' v' huv'
      exact ⟨s', ⟨h1, h2⟩, h3⟩) (fun i ↦ rexpCarrierHom e (a i))
  change inner.all.all.Realize (fun i ↦ rexpCarrierHom e (a i)) Fin.elim0 at hdense_K
  rw [BoundedFormula.realize_all] at hdense_K
  have hK_u := hdense_K u
  rw [BoundedFormula.realize_all] at hK_u
  have hK_uv := hK_u v
  simp only [inner, BoundedFormula.realize_imp, BoundedFormula.realize_ex,
    BoundedFormula.realize_inf, realize_reLtForm, realize_substLastFormula,
    rc_relMap_le, not_le] at hK_uv
  obtain ⟨s₀, ⟨hus₀, hs₀v⟩, hs₀φ⟩ := hK_uv (hut.trans htv)
  have htφ : φ.Realize (Fin.snoc (fun i ↦ rexpCarrierHom e (a i)) t) :=
    (hconst s₀ (huvI ⟨hus₀, hs₀v⟩)).mp hs₀φ
  exact ⟨I, hI, htI, fun s hs ↦ (hconst s hs).mpr htφ⟩

end

end UniformPartition

/-! ### Section 3: Canonical Definable Choice in `Th(ℝ_rexp)` -/

section DefinableChoice

private noncomputable def liftChoiceParam {k n : ℕ} (φ : Lr.Formula (Fin (k + 1)))
    (t : Lr.Term (Fin (k + 1) ⊕ Fin n)) : Lr.BoundedFormula (Fin (k + 1)) n :=
  substLastFormula φ (fun i : Fin k ↦ Term.var (Sum.inl i.castSucc)) t

private lemma realize_liftChoiceParam {M : Type*} [Lr.Structure M] {k n : ℕ}
    (φ : Lr.Formula (Fin (k + 1))) (t : Lr.Term (Fin (k + 1) ⊕ Fin n))
    (a : Fin k → M) (y : M) (xs : Fin n → M) :
    (liftChoiceParam φ t).Realize (Fin.snoc a y) xs ↔
      φ.Realize (Fin.snoc a (t.realize (Sum.elim (Fin.snoc a y) xs))) := by
  rw [liftChoiceParam, realize_substLastFormula]
  have hfn : (fun i : Fin k ↦
      (Term.var (Sum.inl i.castSucc) : Lr.Term (Fin (k + 1) ⊕ Fin n)).realize
        (Sum.elim (Fin.snoc a y) xs)) = a := by
    ext i; simp
  rw [hfn]

private noncomputable def choiceIsBddBelow {k : ℕ} (φ : Lr.Formula (Fin (k + 1))) :
    Lr.BoundedFormula (Fin (k + 1)) 0 :=
  ((liftChoiceParam φ (Term.var (Sum.inr 1)) ⟹
    reLeForm rexpFunctionFamily (Term.var (Sum.inr 0)) (Term.var (Sum.inr 1))).all).ex

private noncomputable def choiceIsRayEnd {k : ℕ} (φ : Lr.Formula (Fin (k + 1))) :
    Lr.BoundedFormula (Fin (k + 1)) 1 :=
  ((reLtForm rexpFunctionFamily (Term.var (Sum.inr 1)) (Term.var (Sum.inr 0)) ⟹
      liftChoiceParam φ (Term.var (Sum.inr 1))).all) ⊓
    ((reLtForm rexpFunctionFamily (Term.var (Sum.inr 0)) (Term.var (Sum.inr 1)) ⟹
      ((reLtForm rexpFunctionFamily (Term.var (Sum.inr 2)) (Term.var (Sum.inr 1)) ⊓
        ∼(liftChoiceParam φ (Term.var (Sum.inr 2)))).ex)).all)

private noncomputable def choiceIsInf {k : ℕ} (φ : Lr.Formula (Fin (k + 1))) :
    Lr.BoundedFormula (Fin (k + 1)) 1 :=
  ((liftChoiceParam φ (Term.var (Sum.inr 1)) ⟹
      reLeForm rexpFunctionFamily (Term.var (Sum.inr 0)) (Term.var (Sum.inr 1))).all) ⊓
    ((reLtForm rexpFunctionFamily (Term.var (Sum.inr 0)) (Term.var (Sum.inr 1)) ⟹
      ((liftChoiceParam φ (Term.var (Sum.inr 2)) ⊓
        reLtForm rexpFunctionFamily (Term.var (Sum.inr 2)) (Term.var (Sum.inr 1))).ex)).all)

private noncomputable def choiceIsRightEnd {k : ℕ} (φ : Lr.Formula (Fin (k + 1))) :
    Lr.BoundedFormula (Fin (k + 1)) 2 :=
  reLtForm rexpFunctionFamily (Term.var (Sum.inr 0)) (Term.var (Sum.inr 1)) ⊓
    ((reLtForm rexpFunctionFamily (Term.var (Sum.inr 0)) (Term.var (Sum.inr 2)) ⟹
      (reLtForm rexpFunctionFamily (Term.var (Sum.inr 2)) (Term.var (Sum.inr 1)) ⟹
        liftChoiceParam φ (Term.var (Sum.inr 2)))).all) ⊓
    ((reLtForm rexpFunctionFamily (Term.var (Sum.inr 1)) (Term.var (Sum.inr 2)) ⟹
      ((reLtForm rexpFunctionFamily (Term.var (Sum.inr 0)) (Term.var (Sum.inr 3)) ⊓
        reLtForm rexpFunctionFamily (Term.var (Sum.inr 3)) (Term.var (Sum.inr 2)) ⊓
        ∼(liftChoiceParam φ (Term.var (Sum.inr 3)))).ex)).all)

public section

/-- **Canonical Definable Choice Formula** for `φ(a, t)` in `L_rexp`: selects a unique canonical
witness `y` from `{t | φ(a, t)}` whenever that fiber is nonempty. -/
noncomputable def rexpChoiceFormula {k : ℕ}
    (φ : (realExpansion rexpFunctionFamily).Formula (Fin (k + 1))) :
    (realExpansion rexpFunctionFamily).Formula (Fin (k + 1)) :=
  let vy {n : ℕ} : Lr.Term (Fin (k + 1) ⊕ Fin n) := Term.var (Sum.inl (Fin.last k))
  let c0 {n : ℕ} : Lr.Term (Fin (k + 1) ⊕ Fin n) := reConstTerm rexpFunctionFamily 0
  let c1 {n : ℕ} : Lr.Term (Fin (k + 1) ⊕ Fin n) := reConstTerm rexpFunctionFamily 1
  let c2 {n : ℕ} : Lr.Term (Fin (k + 1) ⊕ Fin n) := reConstTerm rexpFunctionFamily 2
  let bdd := choiceIsBddBelow φ
  let zeroIn := liftChoiceParam φ (c0 (n := 0))
  let cl1 : Lr.Formula (Fin (k + 1)) := (∼bdd) ⊓ zeroIn ⊓ (vy.bdEqual c0)
  let cl2 : Lr.Formula (Fin (k + 1)) :=
    (∼bdd) ⊓ (∼zeroIn) ⊓
      ((choiceIsRayEnd φ ⊓
        (reAddTerm rexpFunctionFamily vy c1).bdEqual (Term.var (Sum.inr 0))).ex)
  let cl3 : Lr.Formula (Fin (k + 1)) :=
    (choiceIsInf φ ⊓ liftChoiceParam φ (Term.var (Sum.inr 0)) ⊓
      (vy.bdEqual (Term.var (Sum.inr 0)))).ex
  let cl4 : Lr.Formula (Fin (k + 1)) :=
    (choiceIsInf φ ⊓ ∼(liftChoiceParam φ (Term.var (Sum.inr 0))) ⊓
      ((reLtForm rexpFunctionFamily (Term.var (Sum.inr 0)) (Term.var (Sum.inr 1)) ⟹
        liftChoiceParam φ (Term.var (Sum.inr 1))).all) ⊓
      (vy.bdEqual (reAddTerm rexpFunctionFamily (Term.var (Sum.inr 0)) c1))).ex
  let cl5 : Lr.Formula (Fin (k + 1)) :=
    (choiceIsInf φ ⊓ ∼(liftChoiceParam φ (Term.var (Sum.inr 0))) ⊓
      ((reLtForm rexpFunctionFamily (Term.var (Sum.inr 0)) (Term.var (Sum.inr 1)) ⊓
        ∼(liftChoiceParam φ (Term.var (Sum.inr 1)))).ex) ⊓
      ((choiceIsRightEnd φ ⊓
        (reMulTerm rexpFunctionFamily c2 vy).bdEqual
          (reAddTerm rexpFunctionFamily (Term.var (Sum.inr 0)) (Term.var (Sum.inr 1)))).ex)).ex
  cl1 ⊔ cl2 ⊔ cl3 ⊔ cl4 ⊔ cl5

end

private def ChoicePredReal (S : Set ℝ) (y : ℝ) : Prop :=
  ((¬ ∃ m : ℝ, ∀ t ∈ S, m ≤ t) ∧ 0 ∈ S ∧ y = 0) ∨
  ((¬ ∃ m : ℝ, ∀ t ∈ S, m ≤ t) ∧ 0 ∉ S ∧
    ∃ u : ℝ, ((∀ t < u, t ∈ S) ∧ ∀ w > u, ∃ t < w, t ∉ S) ∧ y + 1 = u) ∨
  (∃ a₀ : ℝ, ((∀ t ∈ S, a₀ ≤ t) ∧ ∀ w > a₀, ∃ t ∈ S, t < w) ∧
    a₀ ∈ S ∧ y = a₀) ∨
  (∃ a₀ : ℝ, ((∀ t ∈ S, a₀ ≤ t) ∧ ∀ w > a₀, ∃ t ∈ S, t < w) ∧
    a₀ ∉ S ∧ (∀ t > a₀, t ∈ S) ∧ y = a₀ + 1) ∨
  (∃ a₀ : ℝ, ((∀ t ∈ S, a₀ ≤ t) ∧ ∀ w > a₀, ∃ t ∈ S, t < w) ∧
    a₀ ∉ S ∧ (∃ t > a₀, t ∉ S) ∧
    ∃ b : ℝ, (a₀ < b ∧ (∀ t, a₀ < t → t < b → t ∈ S) ∧
      ∀ w > b, ∃ t, a₀ < t ∧ t < w ∧ t ∉ S) ∧ 2 * y = a₀ + b)

private lemma realize_choiceIsBddBelow_real {k : ℕ} (φ : Lr.Formula (Fin (k + 1)))
    (a : Fin k → ℝ) (y : ℝ) (xs : Fin 0 → ℝ) :
    (choiceIsBddBelow φ).Realize (Fin.snoc a y) xs ↔
      ∃ m : ℝ, ∀ t : ℝ, φ.Realize (Fin.snoc a t) → m ≤ t := by
  simp only [choiceIsBddBelow, BoundedFormula.realize_ex, BoundedFormula.realize_all,
    BoundedFormula.realize_imp, realize_liftChoiceParam, realize_reLeForm, Term.realize_var,
    Sum.elim_inr, real_relMap_le]
  have h0 : ∀ x0 x1 : ℝ, (Fin.snoc (Fin.snoc xs x0) x1 : Fin 2 → ℝ) 0 = x0 := fun _ _ ↦ rfl
  have h1 : ∀ x0 x1 : ℝ, (Fin.snoc (Fin.snoc xs x0) x1 : Fin 2 → ℝ) 1 = x1 := fun _ _ ↦ rfl
  simp only [h0, h1]

private lemma realize_choiceIsRayEnd_real {k : ℕ} (φ : Lr.Formula (Fin (k + 1)))
    (a : Fin k → ℝ) (y : ℝ) (xs : Fin 0 → ℝ) (u : ℝ) :
    (choiceIsRayEnd φ).Realize (Fin.snoc a y) (Fin.snoc xs u) ↔
      (∀ t < u, φ.Realize (Fin.snoc a t)) ∧
        ∀ w > u, ∃ t < w, ¬ φ.Realize (Fin.snoc a t) := by
  simp only [choiceIsRayEnd, BoundedFormula.realize_inf, BoundedFormula.realize_all,
    BoundedFormula.realize_imp, BoundedFormula.realize_ex, BoundedFormula.realize_not,
    realize_liftChoiceParam, realize_reLtForm, Term.realize_var, Sum.elim_inr,
    real_relMap_le, not_le]
  have h20 : ∀ x1 : ℝ, (Fin.snoc (Fin.snoc xs u) x1 : Fin 2 → ℝ) 0 = u := fun _ ↦ rfl
  have h21 : ∀ x1 : ℝ, (Fin.snoc (Fin.snoc xs u) x1 : Fin 2 → ℝ) 1 = x1 := fun _ ↦ rfl
  have h31 : ∀ x1 x2 : ℝ,
      (Fin.snoc (Fin.snoc (Fin.snoc xs u) x1) x2 : Fin 3 → ℝ) 1 = x1 := fun _ _ ↦ rfl
  have h32 : ∀ x1 x2 : ℝ,
      (Fin.snoc (Fin.snoc (Fin.snoc xs u) x1) x2 : Fin 3 → ℝ) 2 = x2 := fun _ _ ↦ rfl
  simp only [h20, h21, h31, h32]

private lemma realize_choiceIsInf_real {k : ℕ} (φ : Lr.Formula (Fin (k + 1)))
    (a : Fin k → ℝ) (y : ℝ) (xs : Fin 0 → ℝ) (a₀ : ℝ) :
    (choiceIsInf φ).Realize (Fin.snoc a y) (Fin.snoc xs a₀) ↔
      (∀ t : ℝ, φ.Realize (Fin.snoc a t) → a₀ ≤ t) ∧
        ∀ w > a₀, ∃ t : ℝ, φ.Realize (Fin.snoc a t) ∧ t < w := by
  simp only [choiceIsInf, BoundedFormula.realize_inf, BoundedFormula.realize_all,
    BoundedFormula.realize_imp, BoundedFormula.realize_ex, realize_liftChoiceParam,
    realize_reLeForm, realize_reLtForm, Term.realize_var, Sum.elim_inr,
    real_relMap_le, not_le]
  have h20 : ∀ x1 : ℝ, (Fin.snoc (Fin.snoc xs a₀) x1 : Fin 2 → ℝ) 0 = a₀ := fun _ ↦ rfl
  have h21 : ∀ x1 : ℝ, (Fin.snoc (Fin.snoc xs a₀) x1 : Fin 2 → ℝ) 1 = x1 := fun _ ↦ rfl
  have h31 : ∀ x1 x2 : ℝ,
      (Fin.snoc (Fin.snoc (Fin.snoc xs a₀) x1) x2 : Fin 3 → ℝ) 1 = x1 := fun _ _ ↦ rfl
  have h32 : ∀ x1 x2 : ℝ,
      (Fin.snoc (Fin.snoc (Fin.snoc xs a₀) x1) x2 : Fin 3 → ℝ) 2 = x2 := fun _ _ ↦ rfl
  simp only [h20, h21, h31, h32]

private lemma realize_choiceIsRightEnd_real {k : ℕ} (φ : Lr.Formula (Fin (k + 1)))
    (a : Fin k → ℝ) (y : ℝ) (xs : Fin 0 → ℝ) (a₀ b : ℝ) :
    (choiceIsRightEnd φ).Realize (Fin.snoc a y) (Fin.snoc (Fin.snoc xs a₀) b) ↔
      a₀ < b ∧ (∀ t : ℝ, a₀ < t → t < b → φ.Realize (Fin.snoc a t)) ∧
        ∀ w > b, ∃ t : ℝ, a₀ < t ∧ t < w ∧ ¬ φ.Realize (Fin.snoc a t) := by
  simp only [choiceIsRightEnd, BoundedFormula.realize_inf, BoundedFormula.realize_all,
    BoundedFormula.realize_imp, BoundedFormula.realize_ex, BoundedFormula.realize_not,
    realize_liftChoiceParam, realize_reLtForm, Term.realize_var, Sum.elim_inr,
    real_relMap_le, not_le]
  have h20 : (Fin.snoc (Fin.snoc xs a₀) b : Fin 2 → ℝ) 0 = a₀ := rfl
  have h21 : (Fin.snoc (Fin.snoc xs a₀) b : Fin 2 → ℝ) 1 = b := rfl
  have h30 : ∀ x2 : ℝ,
      (Fin.snoc (Fin.snoc (Fin.snoc xs a₀) b) x2 : Fin 3 → ℝ) 0 = a₀ := fun _ ↦ rfl
  have h31 : ∀ x2 : ℝ,
      (Fin.snoc (Fin.snoc (Fin.snoc xs a₀) b) x2 : Fin 3 → ℝ) 1 = b := fun _ ↦ rfl
  have h32 : ∀ x2 : ℝ,
      (Fin.snoc (Fin.snoc (Fin.snoc xs a₀) b) x2 : Fin 3 → ℝ) 2 = x2 := fun _ ↦ rfl
  have h40 : ∀ x2 x3 : ℝ,
      (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc xs a₀) b) x2) x3 : Fin 4 → ℝ) 0 = a₀ :=
    fun _ _ ↦ rfl
  have h42 : ∀ x2 x3 : ℝ,
      (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc xs a₀) b) x2) x3 : Fin 4 → ℝ) 2 = x2 :=
    fun _ _ ↦ rfl
  have h43 : ∀ x2 x3 : ℝ,
      (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc xs a₀) b) x2) x3 : Fin 4 → ℝ) 3 = x3 :=
    fun _ _ ↦ rfl
  simp only [h20, h21, h30, h31, h32, h40, h42, h43, and_assoc]

private lemma realize_rexpChoiceFormula_real {k : ℕ} (φ : Lr.Formula (Fin (k + 1)))
    (a : Fin k → ℝ) (y : ℝ) :
    (rexpChoiceFormula φ).Realize (Fin.snoc a y) ↔
      ChoicePredReal {t : ℝ | φ.Realize (Fin.snoc a t)} y := by
  rw [Formula.Realize]
  simp only [rexpChoiceFormula, ChoicePredReal, BoundedFormula.realize_sup,
    BoundedFormula.realize_inf, BoundedFormula.realize_not, BoundedFormula.realize_ex,
    BoundedFormula.realize_all, BoundedFormula.realize_imp, BoundedFormula.realize_bdEqual,
    realize_choiceIsBddBelow_real, realize_choiceIsRayEnd_real, realize_choiceIsInf_real,
    realize_choiceIsRightEnd_real, realize_liftChoiceParam, realize_reLtForm,
    realize_reConstTerm, realize_reAddTerm, realize_reMulTerm, Term.realize_var,
    Sum.elim_inl, Sum.elim_inr, Fin.snoc_last, real_funMap_const, real_funMap_add,
    real_funMap_mul, real_relMap_le, not_le, Set.mem_ofPred_eq]
  have h10 : ∀ (xs : Fin 0 → ℝ) (x0 : ℝ), (Fin.snoc xs x0 : Fin 1 → ℝ) 0 = x0 := fun _ _ ↦ rfl
  have h20 : ∀ (xs : Fin 0 → ℝ) (x0 x1 : ℝ),
      (Fin.snoc (Fin.snoc xs x0) x1 : Fin 2 → ℝ) 0 = x0 := fun _ _ _ ↦ rfl
  have h21 : ∀ (xs : Fin 0 → ℝ) (x0 x1 : ℝ),
      (Fin.snoc (Fin.snoc xs x0) x1 : Fin 2 → ℝ) 1 = x1 := fun _ _ _ ↦ rfl
  simp only [h10, h20, h21, and_assoc, or_assoc]

private lemma rexpChoice_sound_real {k : ℕ} (φ : Lr.Formula (Fin (k + 1)))
    (a : Fin k → ℝ) (y : ℝ) (hy : (rexpChoiceFormula φ).Realize (Fin.snoc a y)) :
    φ.Realize (Fin.snoc a y) := by
  rw [realize_rexpChoiceFormula_real] at hy
  rcases hy with ⟨_, h0, rfl⟩ | ⟨_, _, u, ⟨hu1, _⟩, hyu⟩ | ⟨a₀, _, ha₀, rfl⟩ |
    ⟨a₀, _, _, hall, rfl⟩ | ⟨a₀, _, _, _, b, ⟨hab, hbt, _⟩, hmid⟩
  · exact h0
  · exact hu1 y (by linarith)
  · exact ha₀
  · exact hall (a₀ + 1) (lt_add_one a₀)
  · exact hbt y (by linarith) (by linarith)

private lemma exists_left_ray_of_not_bddBelow_fupi {S : Set ℝ}
    (hS : S.IsFiniteUnionOfPointsAndIntervals) (hnb : ¬ ∃ m : ℝ, ∀ t ∈ S, m ≤ t) :
    ∃ m : ℝ, ∀ t < m, t ∈ S := by
  obtain ⟨m, hm⟩ := hS.finite_frontier_real.bddBelow
  refine ⟨m, fun t ht ↦ ?_⟩
  have hcov : Set.Iio m ⊆ interior S ∪ interior Sᶜ := fun x hx ↦ by
    by_contra hnot
    rw [Set.mem_union, not_or] at hnot
    have hfr : x ∈ frontier S :=
      ⟨by rw [closure_eq_compl_interior_compl]; exact hnot.2, hnot.1⟩
    exact not_lt.mpr (hm hfr) hx
  have hdisj : Disjoint (interior S) (interior Sᶜ) :=
    Set.disjoint_iff.mpr fun x ⟨h1, h2⟩ ↦ interior_subset h2 (interior_subset h1)
  rcases isPreconnected_Iio.subset_or_subset isOpen_interior isOpen_interior hdisj hcov with
    hsub | hsub
  · exact interior_subset (hsub ht)
  · exfalso
    apply hnb
    refine ⟨m, fun x hx ↦ by_contra fun hlt ↦ ?_⟩
    exact interior_subset (hsub (not_le.mp hlt)) hx

private lemma rexpChoice_exists_unique_real {k : ℕ} (φ : Lr.Formula (Fin (k + 1)))
    (a : Fin k → ℝ) (hne : ∃ t : ℝ, φ.Realize (Fin.snoc a t)) :
    ∃! y : ℝ, (rexpChoiceFormula φ).Realize (Fin.snoc a y) := by
  let S : Set ℝ := {t : ℝ | φ.Realize (Fin.snoc a t)}
  have hS_fupi : S.IsFiniteUnionOfPointsAndIntervals := by
    let ψ₁ : Lr.Formula (Fin 1) :=
      φ.subst (Fin.lastCases (motive := fun _ ↦ Lr.Term (Fin 1)) (Term.var (0 : Fin 1))
        (fun i : Fin k ↦ reConstTerm rexpFunctionFamily (a i)))
    have hdef : (Set.univ : Set ℝ).Definable₁ (realExpansion rexpFunctionFamily) S := by
      refine ⟨((realExpansion rexpFunctionFamily).lhomWithConstants
        (Set.univ : Set ℝ)).onBoundedFormula ψ₁, ?_⟩
      ext t
      simp only [Set.mem_ofPred_eq, Formula.Realize, LHom.realize_onBoundedFormula, S, ψ₁]
      rw [BoundedFormula.realize_subst]
      have hfn : (fun j : Fin (k + 1) ↦
          (Fin.lastCases (motive := fun _ ↦ Lr.Term (Fin 1)) (Term.var (0 : Fin 1))
            (fun i : Fin k ↦ reConstTerm rexpFunctionFamily (a i)) j).realize t) =
          Fin.snoc a (t 0) := by
        ext j
        cases j using Fin.lastCases with
        | last => simp
        | cast i => simp
      rw [hfn]
    exact isOMinimal_realExpansion_rexp.isFiniteUnionOfPointsAndIntervals_of_definable₁ hdef
  have hS_ne : S.Nonempty := hne
  have hInf_uniq : ∀ a₁ a₂ : ℝ,
      ((∀ t ∈ S, a₁ ≤ t) ∧ ∀ w > a₁, ∃ t ∈ S, t < w) →
      ((∀ t ∈ S, a₂ ≤ t) ∧ ∀ w > a₂, ∃ t ∈ S, t < w) → a₁ = a₂ := by
    intro a₁ a₂ h1 h2
    refine le_antisymm ?_ ?_
    · by_contra hgt
      obtain ⟨t, htS, htlt⟩ := h2.2 a₁ (not_le.mp hgt)
      exact not_lt_of_ge (h1.1 t htS) htlt
    · by_contra hgt
      obtain ⟨t, htS, htlt⟩ := h1.2 a₂ (not_le.mp hgt)
      exact not_lt_of_ge (h2.1 t htS) htlt
  by_cases hbdd : ∃ m : ℝ, ∀ t ∈ S, m ≤ t
  · have hS_bdd : BddBelow S := hbdd
    let a₀ : ℝ := sInf S
    have ha₀ : (∀ t ∈ S, a₀ ≤ t) ∧ ∀ w > a₀, ∃ t ∈ S, t < w :=
      ⟨fun t ht ↦ csInf_le hS_bdd ht, fun w hw ↦ exists_lt_of_csInf_lt hS_ne hw⟩
    by_cases ha₀S : a₀ ∈ S
    · refine ⟨a₀, (realize_rexpChoiceFormula_real φ a a₀).mpr
        (Or.inr (Or.inr (Or.inl ⟨a₀, ha₀, ha₀S, rfl⟩))), fun y hy ↦ ?_⟩
      dsimp only at hy
      rw [realize_rexpChoiceFormula_real] at hy
      rcases hy with ⟨hnb, _⟩ | ⟨hnb, _⟩ | ⟨a₁, ha₁, _, rfl⟩ |
        ⟨a₁, ha₁, hna₁, _⟩ | ⟨a₁, ha₁, hna₁, _⟩
      · exact (hnb hbdd).elim
      · exact (hnb hbdd).elim
      · exact hInf_uniq y a₀ ha₁ ha₀
      · exact (hna₁ (hInf_uniq a₁ a₀ ha₁ ha₀ ▸ ha₀S)).elim
      · exact (hna₁ (hInf_uniq a₁ a₀ ha₁ ha₀ ▸ ha₀S)).elim
    · by_cases hall : ∀ t > a₀, t ∈ S
      · refine ⟨a₀ + 1, (realize_rexpChoiceFormula_real φ a (a₀ + 1)).mpr
          (Or.inr (Or.inr (Or.inr (Or.inl ⟨a₀, ha₀, ha₀S, hall, rfl⟩)))),
          fun y hy ↦ ?_⟩
        dsimp only at hy
        rw [realize_rexpChoiceFormula_real] at hy
        rcases hy with ⟨hnb, _⟩ | ⟨hnb, _⟩ | ⟨a₁, ha₁, ha₁S, _⟩ |
          ⟨a₁, ha₁, _, _, rfl⟩ | ⟨a₁, ha₁, _, ⟨t, ht1, ht2⟩, _⟩
        · exact (hnb hbdd).elim
        · exact (hnb hbdd).elim
        · exact (ha₀S (hInf_uniq a₁ a₀ ha₁ ha₀ ▸ ha₁S)).elim
        · rw [hInf_uniq a₁ a₀ ha₁ ha₀]
        · rw [hInf_uniq a₁ a₀ ha₁ ha₀] at ht1
          exact (ht2 (hall t ht1)).elim
      · push Not at hall
        obtain ⟨t₁, ht₁_gt, ht₁_nS⟩ := hall
        obtain ⟨v', hv'_mem, hv'_cases⟩ :=
          hS_fupi.exists_Ioc_subset_or_disjoint_Ioo (lt_add_one a₀)
        have hv'_sub : Set.Ioo a₀ v' ⊆ S := by
          rcases hv'_cases with hsub | hdisj
          · exact hsub
          · exfalso
            obtain ⟨t, htS, htv'⟩ := ha₀.2 v' hv'_mem.1
            have hta₀ : a₀ < t := lt_of_le_of_ne (ha₀.1 t htS) (fun h ↦ ha₀S (h ▸ htS))
            exact Set.disjoint_left.mp hdisj ⟨hta₀, htv'⟩ htS
        let U : Set ℝ := {u : ℝ | a₀ < u ∧ ∀ t, a₀ < t → t < u → t ∈ S}
        have hv'U : v' ∈ U := ⟨hv'_mem.1, fun t h1 h2 ↦ hv'_sub ⟨h1, h2⟩⟩
        have hU_ne : U.Nonempty := ⟨v', hv'U⟩
        have hU_bdd : BddAbove U := ⟨t₁, fun u hu ↦ by_contra fun hgt ↦
          ht₁_nS (hu.2 t₁ ht₁_gt (not_le.mp hgt))⟩
        let b : ℝ := sSup U
        have ha₀b : a₀ < b := hv'_mem.1.trans_le (le_csSup hU_bdd hv'U)
        have hb_prop : a₀ < b ∧ (∀ t, a₀ < t → t < b → t ∈ S) ∧
            ∀ w > b, ∃ t, a₀ < t ∧ t < w ∧ t ∉ S := by
          refine ⟨ha₀b, fun t h1 h2 ↦ ?_, fun w hw ↦ ?_⟩
          · obtain ⟨u, huU, htu⟩ := exists_lt_of_lt_csSup hU_ne h2
            exact huU.2 t h1 htu
          · by_contra hno
            push Not at hno
            have hwU : w ∈ U := ⟨ha₀b.trans hw, hno⟩
            exact not_lt_of_ge (le_csSup hU_bdd hwU) hw
        have hb_uniq : ∀ b₁ : ℝ,
            (a₀ < b₁ ∧ (∀ t, a₀ < t → t < b₁ → t ∈ S) ∧
              ∀ w > b₁, ∃ t, a₀ < t ∧ t < w ∧ t ∉ S) → b₁ = b := by
          intro b₁ hb₁
          refine le_antisymm ?_ ?_
          · by_contra hgt
            obtain ⟨t, h1, h2, h3⟩ := hb_prop.2.2 b₁ (not_le.mp hgt)
            exact h3 (hb₁.2.1 t h1 h2)
          · by_contra hgt
            obtain ⟨t, h1, h2, h3⟩ := hb₁.2.2 b (not_le.mp hgt)
            exact h3 (hb_prop.2.1 t h1 h2)
        refine ⟨(a₀ + b) / 2, (realize_rexpChoiceFormula_real φ a ((a₀ + b) / 2)).mpr
          (Or.inr (Or.inr (Or.inr (Or.inr
            ⟨a₀, ha₀, ha₀S, ⟨t₁, ht₁_gt, ht₁_nS⟩, b, hb_prop, by ring⟩)))),
          fun y hy ↦ ?_⟩
        dsimp only at hy
        rw [realize_rexpChoiceFormula_real] at hy
        rcases hy with ⟨hnb, _⟩ | ⟨hnb, _⟩ | ⟨a₁, ha₁, ha₁S, _⟩ |
          ⟨a₁, ha₁, _, hall₁, _⟩ | ⟨a₁, ha₁, _, _, b₁, hb₁, hmid⟩
        · exact (hnb hbdd).elim
        · exact (hnb hbdd).elim
        · exact (ha₀S (hInf_uniq a₁ a₀ ha₁ ha₀ ▸ ha₁S)).elim
        · rw [hInf_uniq a₁ a₀ ha₁ ha₀] at hall₁
          exact (ht₁_nS (hall₁ t₁ ht₁_gt)).elim
        · have haeq := hInf_uniq a₁ a₀ ha₁ ha₀
          subst haeq
          have hbeq := hb_uniq b₁ hb₁
          linarith
  · by_cases h0S : (0 : ℝ) ∈ S
    · refine ⟨0, (realize_rexpChoiceFormula_real φ a 0).mpr (Or.inl ⟨hbdd, h0S, rfl⟩),
        fun y hy ↦ ?_⟩
      dsimp only at hy
      rw [realize_rexpChoiceFormula_real] at hy
      rcases hy with ⟨_, _, rfl⟩ | ⟨_, hn0, _⟩ | ⟨a₁, ha₁, _⟩ |
        ⟨a₁, ha₁, _⟩ | ⟨a₁, ha₁, _⟩
      · rfl
      · exact (hn0 h0S).elim
      · exact (hbdd ⟨a₁, ha₁.1⟩).elim
      · exact (hbdd ⟨a₁, ha₁.1⟩).elim
      · exact (hbdd ⟨a₁, ha₁.1⟩).elim
    · obtain ⟨m, hm⟩ := exists_left_ray_of_not_bddBelow_fupi hS_fupi hbdd
      let R : Set ℝ := {u : ℝ | ∀ t < u, t ∈ S}
      have hR_ne : R.Nonempty := ⟨m, hm⟩
      have hR_bdd : BddAbove R := ⟨0, fun u hu ↦ by_contra fun hgt ↦
        h0S (hu 0 (not_le.mp hgt))⟩
      let u₀ : ℝ := sSup R
      have hu₀ : (∀ t < u₀, t ∈ S) ∧ ∀ w > u₀, ∃ t < w, t ∉ S := by
        refine ⟨fun t ht ↦ ?_, fun w hw ↦ ?_⟩
        · obtain ⟨u, huR, htu⟩ := exists_lt_of_lt_csSup hR_ne ht
          exact huR t htu
        · by_contra hno
          push Not at hno
          exact not_lt_of_ge (le_csSup hR_bdd hno) hw
      have hu_uniq : ∀ u₁ : ℝ,
          ((∀ t < u₁, t ∈ S) ∧ ∀ w > u₁, ∃ t < w, t ∉ S) → u₁ = u₀ := by
        intro u₁ hu₁
        refine le_antisymm ?_ ?_
        · by_contra hgt
          obtain ⟨t, ht1, ht2⟩ := hu₀.2 u₁ (not_le.mp hgt)
          exact ht2 (hu₁.1 t ht1)
        · by_contra hgt
          obtain ⟨t, ht1, ht2⟩ := hu₁.2 u₀ (not_le.mp hgt)
          exact ht2 (hu₀.1 t ht1)
      refine ⟨u₀ - 1, (realize_rexpChoiceFormula_real φ a (u₀ - 1)).mpr
        (Or.inr (Or.inl ⟨hbdd, h0S, u₀, hu₀, by ring⟩)), fun y hy ↦ ?_⟩
      dsimp only at hy
      rw [realize_rexpChoiceFormula_real] at hy
      rcases hy with ⟨_, h0, _⟩ | ⟨_, _, u₁, hu₁, hyu⟩ | ⟨a₁, ha₁, _⟩ |
        ⟨a₁, ha₁, _⟩ | ⟨a₁, ha₁, _⟩
      · exact (h0S h0).elim
      · have := hu_uniq u₁ hu₁; linarith
      · exact (hbdd ⟨a₁, ha₁.1⟩).elim
      · exact (hbdd ⟨a₁, ha₁.1⟩).elim
      · exact (hbdd ⟨a₁, ha₁.1⟩).elim

@[expose] public section

/-- **Soundness of Definable Choice**: in any model `M ⊨ Th(ℝ_rexp)`, any witness selected by
`rexpChoiceFormula φ` satisfies `φ`. -/
theorem rexpChoiceFormula_sound {M : Type*} [(realExpansion rexpFunctionFamily).Structure M]
    [M ⊨ realExpansionTheory rexpFunctionFamily] {k : ℕ}
    (φ : (realExpansion rexpFunctionFamily).Formula (Fin (k + 1)))
    (a : Fin k → M) (y : M)
    (hy : (rexpChoiceFormula φ).Realize (Fin.snoc a y)) :
    φ.Realize (Fin.snoc a y) := by
  have h := realize_realExpansionFormula_of_real (F := rexpFunctionFamily) (M := M)
    (rexpChoiceFormula φ ⟹ φ) (fun z ↦ by
      rw [Formula.realize_imp]
      intro hz
      have hsnoc : Fin.snoc (Fin.init z) (z (Fin.last k)) = z := Fin.snoc_init_self z
      rw [← hsnoc] at hz ⊢
      exact rexpChoice_sound_real φ (Fin.init z) (z (Fin.last k)) hz)
    (Fin.snoc a y)
  exact (Formula.realize_imp.mp h) hy

/-- **Existence and Uniqueness of Definable Choice**: in any model `M ⊨ Th(ℝ_rexp)`, if
`∃ t, φ(a, t)`, then there is a UNIQUE `y : M` satisfying `rexpChoiceFormula φ (a, y)`. -/
theorem rexpChoiceFormula_exists_unique {M : Type*}
    [(realExpansion rexpFunctionFamily).Structure M] [M ⊨ realExpansionTheory rexpFunctionFamily]
    {k : ℕ} (φ : (realExpansion rexpFunctionFamily).Formula (Fin (k + 1)))
    (a : Fin k → M) (hne : ∃ t : M, φ.Realize (Fin.snoc a t)) :
    ∃! y : M, (rexpChoiceFormula φ).Realize (Fin.snoc a y) := by
  let g1 : Fin k → Lr.Term (Fin k ⊕ Fin 1) := fun i ↦ Term.var (Sum.inl i)
  let g2 : Fin k → Lr.Term (Fin k ⊕ Fin 2) := fun i ↦ Term.var (Sum.inl i)
  let exForm : Lr.Formula (Fin k) :=
    (substLastFormula φ g1 (Term.var (Sum.inr 0))).ex ⟹
      (substLastFormula (rexpChoiceFormula φ) g1 (Term.var (Sum.inr 0)) ⊓
        ((substLastFormula (rexpChoiceFormula φ) g2 (Term.var (Sum.inr 1)) ⟹
          (Term.var (Sum.inr 1) : Lr.Term (Fin k ⊕ Fin 2)).bdEqual
            (Term.var (Sum.inr 0))).all)).ex
  have hreal : ∀ ar : Fin k → ℝ, exForm.Realize ar := fun ar ↦ by
    change ((substLastFormula φ g1 _).ex ⟹ _).Realize ar Fin.elim0
    simp only [BoundedFormula.realize_imp, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
      BoundedFormula.realize_all, BoundedFormula.realize_bdEqual, realize_substLastFormula,
      Term.realize_var, Sum.elim_inr]
    intro hne_r
    obtain ⟨y, hy, huniq⟩ := rexpChoice_exists_unique_real φ ar hne_r
    exact ⟨y, hy, fun z hz ↦ huniq z hz⟩
  have hM := realize_realExpansionFormula_of_real (F := rexpFunctionFamily) (M := M)
    exForm hreal a
  change ((substLastFormula φ g1 _).ex ⟹ _).Realize a Fin.elim0 at hM
  simp only [BoundedFormula.realize_imp, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
    BoundedFormula.realize_all, BoundedFormula.realize_bdEqual, realize_substLastFormula,
    Term.realize_var, Sum.elim_inr] at hM
  obtain ⟨y, hy, huniq⟩ := hM hne
  exact ⟨y, hy, fun z hz ↦ huniq z hz⟩

end

end DefinableChoice

end Real
