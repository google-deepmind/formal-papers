module

public import PaperLib.Analysis.AnalyticOMinimality.AnalyticGermRing
public import PaperLib.Analysis.AnalyticOMinimality.DenefDriesTheory

import Mathlib.Analysis.Analytic.ChangeOrigin
import Mathlib.Analysis.Analytic.Composition
import Mathlib.Analysis.Analytic.Constructions
import TauCeti.Analysis.Analytic.Complexification.Weierstrass

/-!
# Basic Analytic Cube Projection Elimination: Weierstrass Step

Foundational analytic-cube infrastructure and the local Weierstrass preparation + RCF step for
the Denef–van den Dries quantifier elimination proof:

1. `evalAn`, `InUnitCubeM`, `InClosedBoxM`, `rescalePair`, and universal transfer helpers for
   evaluation of restricted analytic functions, polynomial compositions, and finite box covers.
2. `HasCubeElim m` and its base case `hasCubeElim_zero`.
3. `exists_qf_weierstrass_step`: given analytic functions with nonzero vertical germs at
   `(w₀, 0)`, common nonsingular linear change of coordinates + real Weierstrass preparation +
   RCF elimination reduces `m + 1` cube variables to `m` cube variables near `(w₀, 0)`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language Filter Topology

namespace FirstOrder.Language

section CubeBasics

attribute [local instance] anDivInvField anDivInvLinearOrder

/-- Evaluate a function `g` analytic on `Real.unitCube k` at `v : Fin k → M` inside a model `M`
of `anDivInvLang`. -/
noncomputable def evalAn (M : Type*) [anDivInvLang.Structure M] {k : ℕ}
    (g : (Fin k → ℝ) → ℝ) (hg : AnalyticOnNhd ℝ g (Real.unitCube k))
    (v : Fin k → M) : M :=
  Structure.funMap (L := anDivInvLang)
    (RealExpansionFunc.familySym ((Real.unitCube k).indicator g)
      (Real.indicator_unitCube_mem_anDivInvFamily hg)) v

lemma realize_anAnalyticFun_model (M : Type*) [anDivInvLang.Structure M] {γ : Type*} {k : ℕ}
    (g : (Fin k → ℝ) → ℝ) (hg : AnalyticOnNhd ℝ g (Real.unitCube k))
    (ts : Fin k → anDivInvLang.Term γ) (v : γ → M) :
    (anAnalyticFun g hg ts).realize v = evalAn M g hg (fun i ↦ (ts i).realize v) := rfl

lemma evalAn_real {k : ℕ} (g : (Fin k → ℝ) → ℝ)
    (hg : AnalyticOnNhd ℝ g (Real.unitCube k))
    {x : Fin k → ℝ} (hx : x ∈ Real.unitCube k) :
    evalAn ℝ g hg x = g x := by
  change (Real.unitCube k).indicator g x = g x
  exact Set.indicator_of_mem hx g

lemma isQF_equal {L : Language} {α : Type*} {n : ℕ} (t₁ t₂ : L.Term (α ⊕ Fin n)) :
    (t₁ =' t₂).IsQF :=
  (BoundedFormula.IsAtomic.equal t₁ t₂).isQF

lemma isQF_iff {L : Language} {α : Type*} {n : ℕ} {φ ψ : L.BoundedFormula α n}
    (hφ : φ.IsQF) (hψ : ψ.IsQF) : (φ ⇔ ψ).IsQF :=
  BoundedFormula.IsQF.inf (BoundedFormula.IsQF.imp hφ hψ) (BoundedFormula.IsQF.imp hψ hφ)

lemma anConstHom_mono (M : Type*) [anDivInvLang.Structure M] [M ⊨ anDivInvTheory]
    {a b : ℝ} (h : a ≤ b) : anConstHom M a ≤ anConstHom M b :=
  OrderHomClass.monotone (anConstHom M) h

lemma anConstHom_pos (M : Type*) [anDivInvLang.Structure M] [M ⊨ anDivInvTheory]
    {a : ℝ} (ha : 0 < a) : (0 : M) < anConstHom M a := by
  have _ : IsStrictOrderedRing M := anDivInvIsStrictOrderedRing M
  have hle : (0 : M) ≤ anConstHom M a := by
    simpa only [map_zero] using anConstHom_mono M ha.le
  refine lt_of_le_of_ne hle (Ne.symm ?_)
  intro h0
  have h1 : anConstHom M a * anConstHom M a⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel₀ ha.ne', map_one]
  rw [h0, zero_mul] at h1
  exact zero_ne_one h1

/-- Membership of `x : Fin n → M` in the unit cube $[-1, 1]^n$ inside a model of
`anDivInvTheory`. -/
def InUnitCubeM (M : Type*) [anDivInvLang.Structure M] [M ⊨ anDivInvTheory]
    {n : ℕ} (x : Fin n → M) : Prop :=
  ∀ i, -(1 : M) ≤ x i ∧ x i ≤ 1

/-- Membership of `x : Fin n → M` in the closed box $\prod_i [c_i - \rho, c_i + \rho]$ inside a
model of `anDivInvTheory`. -/
def InClosedBoxM (M : Type*) [anDivInvLang.Structure M] [M ⊨ anDivInvTheory]
    {n : ℕ} (c : Fin n → ℝ) (ρ : ℝ) (x : Fin n → M) : Prop :=
  ∀ i, anConstHom M (c i - ρ) ≤ x i ∧ x i ≤ anConstHom M (c i + ρ)

/-- Quantifier-free formula asserting `InClosedBoxM M c ρ (fun i ↦ (ts i).realize v)`. -/
noncomputable def anInClosedBox {α : Type*} {n k : ℕ} (c : Fin k → ℝ) (ρ : ℝ)
    (ts : Fin k → anDivInvLang.Term (α ⊕ Fin n)) : anDivInvLang.BoundedFormula α n :=
  BoundedFormula.listInf ((List.finRange k).map fun i ↦
    anLe (anConst (c i - ρ)) (ts i) ⊓ anLe (ts i) (anConst (c i + ρ)))

lemma isQF_anInClosedBox {α : Type*} {n k : ℕ} (c : Fin k → ℝ) (ρ : ℝ)
    (ts : Fin k → anDivInvLang.Term (α ⊕ Fin n)) : (anInClosedBox c ρ ts).IsQF := by
  refine isQF_listInf fun φ hφ ↦ ?_
  rcases List.mem_map.mp hφ with ⟨i, _, rfl⟩
  exact BoundedFormula.IsQF.inf (isQF_anLe _ _) (isQF_anLe _ _)

lemma realize_anInClosedBox_real {α : Type*} {n k : ℕ} (c : Fin k → ℝ) (ρ : ℝ)
    (ts : Fin k → anDivInvLang.Term (α ⊕ Fin n)) (v : α → ℝ) (xs : Fin n → ℝ) :
    (anInClosedBox c ρ ts).Realize v xs ↔
      ∀ i, c i - ρ ≤ (ts i).realize (Sum.elim v xs) ∧
        (ts i).realize (Sum.elim v xs) ≤ c i + ρ := by
  simp [anInClosedBox, realize_anLe_real]

lemma anDivInv_realize_anInClosedBox (M : Type*) [anDivInvLang.Structure M] [M ⊨ anDivInvTheory]
    {α : Type*} {n k : ℕ} (c : Fin k → ℝ) (ρ : ℝ)
    (ts : Fin k → anDivInvLang.Term (α ⊕ Fin n)) (v : α → M) (xs : Fin n → M) :
    (anInClosedBox c ρ ts).Realize v xs ↔
      InClosedBoxM M c ρ (fun i ↦ (ts i).realize (Sum.elim v xs)) := by
  simp [anInClosedBox, InClosedBoxM, anDivInv_realize_anLe, anDivInv_realize_anConst]

@[simp]
lemma inUnitCubeM_append {M : Type*} [anDivInvLang.Structure M] [M ⊨ anDivInvTheory]
    {n m : ℕ} {x : Fin n → M} {y : Fin m → M} :
    InUnitCubeM M (Fin.append x y) ↔ InUnitCubeM M x ∧ InUnitCubeM M y := by
  constructor
  · intro h
    refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
    · simpa only [Fin.append_left] using h (Fin.castAdd m i)
    · simpa only [Fin.append_right] using h (Fin.natAdd n j)
  · rintro ⟨hx, hy⟩ k
    refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
    · simpa only [Fin.append_left] using hx i
    · simpa only [Fin.append_right] using hy j

lemma mem_closedBall_pi_iff {n : ℕ} {c x : Fin n → ℝ} {ρ : ℝ} (hρ : 0 ≤ ρ) :
    x ∈ Metric.closedBall c ρ ↔ ∀ i, c i - ρ ≤ x i ∧ x i ≤ c i + ρ := by
  rw [Metric.mem_closedBall, dist_pi_le_iff hρ]
  refine forall_congr' fun i ↦ ?_
  rw [Real.dist_eq, abs_le]
  constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith

lemma mem_unitCube_of_closedBox_affine {M : Type*} [anDivInvLang.Structure M]
    [M ⊨ anDivInvTheory] {n : ℕ} {c : Fin n → ℝ} {ρ : ℝ} (hρ : 0 < ρ) {x : Fin n → M}
    (hx : InClosedBoxM M c ρ x) :
    InUnitCubeM M (fun i ↦ anConstHom M ρ⁻¹ * (x i - anConstHom M (c i))) := by
  have _ : IsStrictOrderedRing M := anDivInvIsStrictOrderedRing M
  have hinv_pos : (0 : M) < anConstHom M ρ⁻¹ := anConstHom_pos M (inv_pos.mpr hρ)
  have hinv_mul : anConstHom M ρ⁻¹ * anConstHom M ρ = 1 := by
    rw [← map_mul, inv_mul_cancel₀ hρ.ne', map_one]
  intro i
  obtain ⟨hlo, hhi⟩ := hx i
  rw [map_sub] at hlo
  rw [map_add] at hhi
  constructor
  · have h1 : -anConstHom M ρ ≤ x i - anConstHom M (c i) := by linarith
    simpa only [mul_neg, hinv_mul] using mul_le_mul_of_nonneg_left h1 hinv_pos.le
  · have h1 : x i - anConstHom M (c i) ≤ anConstHom M ρ := by linarith
    simpa only [hinv_mul] using mul_le_mul_of_nonneg_left h1 hinv_pos.le

lemma inClosedBoxM_of_unitCube_affine {M : Type*} [anDivInvLang.Structure M]
    [M ⊨ anDivInvTheory] {n : ℕ} {c : Fin n → ℝ} {ρ : ℝ} (hρ : 0 < ρ) {u : Fin n → M}
    (hu : InUnitCubeM M u) :
    InClosedBoxM M c ρ (fun i ↦ anConstHom M (c i) + anConstHom M ρ * u i) := by
  have _ : IsStrictOrderedRing M := anDivInvIsStrictOrderedRing M
  have hρM : (0 : M) < anConstHom M ρ := anConstHom_pos M hρ
  intro i
  obtain ⟨hlo, hhi⟩ := hu i
  rw [map_sub, map_add]
  have h1 : -anConstHom M ρ ≤ anConstHom M ρ * u i := by
    simpa only [mul_neg, mul_one] using mul_le_mul_of_nonneg_left hlo hρM.le
  have h2 : anConstHom M ρ * u i ≤ anConstHom M ρ := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hhi hρM.le
  exact ⟨by linarith, by linarith⟩

/-- Rescale a function `F : (Fin N → ℝ) × (Fin m → ℝ) → ℝ` onto `unitCube (N + m)` via
`(u, v) ↦ (w₀ + η • u, y₀ + ε • v)`. -/
def rescalePair {N m : ℕ} (w₀ : Fin N → ℝ) (y₀ : Fin m → ℝ) (η ε : ℝ)
    (F : (Fin N → ℝ) × (Fin m → ℝ) → ℝ) : (Fin (N + m) → ℝ) → ℝ :=
  fun p ↦ F (fun i ↦ w₀ i + η * p (Fin.castAdd m i),
             fun j ↦ y₀ j + ε * p (Fin.natAdd N j))

lemma rescalePair_apply {N m : ℕ} (w₀ : Fin N → ℝ) (y₀ : Fin m → ℝ) (η ε : ℝ)
    (F : (Fin N → ℝ) × (Fin m → ℝ) → ℝ) (p : Fin (N + m) → ℝ) :
    rescalePair w₀ y₀ η ε F p =
      F (fun i ↦ w₀ i + η * p (Fin.castAdd m i),
         fun j ↦ y₀ j + ε * p (Fin.natAdd N j)) := rfl

lemma analyticOnNhd_rescalePair {N m : ℕ} {w₀ : Fin N → ℝ} {y₀ : Fin m → ℝ}
    {η ε : ℝ} (hη : 0 ≤ η) (hε : 0 ≤ ε) {F : (Fin N → ℝ) × (Fin m → ℝ) → ℝ}
    (hF : AnalyticOnNhd ℝ F (Metric.closedBall w₀ η ×ˢ Metric.closedBall y₀ ε)) :
    AnalyticOnNhd ℝ (rescalePair w₀ y₀ η ε F) (Real.unitCube (N + m)) := by
  intro p hp
  rw [Real.mem_unitCube_iff] at hp
  have hmap : AnalyticAt ℝ (fun q : Fin (N + m) → ℝ ↦
      ((fun i ↦ w₀ i + η * q (Fin.castAdd m i)),
       (fun j ↦ y₀ j + ε * q (Fin.natAdd N j)))) p := by
    refine AnalyticAt.prod ?_ ?_
    · rw [analyticAt_pi_iff]
      intro i
      exact analyticAt_const.add (analyticAt_const.mul
        ((ContinuousLinearMap.proj (R := ℝ) (Fin.castAdd m i)).analyticAt p))
    · rw [analyticAt_pi_iff]
      intro j
      exact analyticAt_const.add (analyticAt_const.mul
        ((ContinuousLinearMap.proj (R := ℝ) (Fin.natAdd N j)).analyticAt p))
  have hmem : ((fun i ↦ w₀ i + η * p (Fin.castAdd m i)),
      (fun j ↦ y₀ j + ε * p (Fin.natAdd N j))) ∈
      Metric.closedBall w₀ η ×ˢ Metric.closedBall y₀ ε := by
    refine ⟨(mem_closedBall_pi_iff hη).mpr fun i ↦ ?_,
            (mem_closedBall_pi_iff hε).mpr fun j ↦ ?_⟩
    · obtain ⟨h1, h2⟩ := hp (Fin.castAdd m i)
      exact ⟨by nlinarith, by nlinarith⟩
    · obtain ⟨h1, h2⟩ := hp (Fin.natAdd N j)
      exact ⟨by nlinarith, by nlinarith⟩
  exact AnalyticAt.comp (g := F) (hF _ hmem) hmap

/-- Congruence of `evalAn` across all models of `anDivInvTheory`: two functions analytic on
`unitCube k` that agree on `unitCube k` evaluate identically on `InUnitCubeM M`. -/
lemma evalAn_congr_of_eqOn {k : ℕ} {g₁ g₂ : (Fin k → ℝ) → ℝ}
    (hg₁ : AnalyticOnNhd ℝ g₁ (Real.unitCube k))
    (hg₂ : AnalyticOnNhd ℝ g₂ (Real.unitCube k))
    (heq : Set.EqOn g₁ g₂ (Real.unitCube k))
    (M : Type*) [anDivInvLang.Structure M] [M ⊨ anDivInvTheory]
    {x : Fin k → M} (hx : InUnitCubeM M x) :
    evalAn M g₁ hg₁ x = evalAn M g₂ hg₂ x := by
  let vars : Fin k → anDivInvLang.Term (Fin k ⊕ Fin 0) := fun i ↦ Term.var (Sum.inl i)
  let φ : anDivInvLang.Formula (Fin k) :=
    anInCube vars ⟹ (anAnalyticFun g₁ hg₁ vars =' anAnalyticFun g₂ hg₂ vars)
  have hqf : φ.IsQF := BoundedFormula.IsQF.imp (isQF_anInCube vars) (isQF_equal _ _)
  have hR : ∀ y : Fin k → ℝ, Formula.Realize φ y := fun y ↦ by
    simp only [φ, Formula.Realize, BoundedFormula.realize_imp, realize_anInCube_real,
      BoundedFormula.realize_bdEqual, realize_anAnalyticFun_real, vars, Term.realize,
      Sum.elim_inl]
    intro hy
    rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy]
    exact heq hy
  have hM := realize_formula_of_realize_real_of_isQF hqf hR M x
  simp only [φ, Formula.Realize, BoundedFormula.realize_imp, anDivInv_realize_anInCube,
    BoundedFormula.realize_bdEqual, realize_anAnalyticFun_model, vars, Term.realize,
    Sum.elim_inl] at hM
  exact hM hx

/-- Universal transfer for evaluating a constant analytic function on `InUnitCubeM M`. -/
lemma evalAn_const {k : ℕ} (r : ℝ)
    (hr : AnalyticOnNhd ℝ (fun _ : Fin k → ℝ ↦ r) (Real.unitCube k))
    (M : Type*) [anDivInvLang.Structure M] [M ⊨ anDivInvTheory]
    {x : Fin k → M} (hx : InUnitCubeM M x) :
    evalAn M (fun _ ↦ r) hr x = anConstHom M r := by
  let vars : Fin k → anDivInvLang.Term (Fin k ⊕ Fin 0) := fun i ↦ Term.var (Sum.inl i)
  let φ : anDivInvLang.Formula (Fin k) :=
    anInCube vars ⟹ (anAnalyticFun (fun _ ↦ r) hr vars =' anConst r)
  have hqf : φ.IsQF := BoundedFormula.IsQF.imp (isQF_anInCube vars) (isQF_equal _ _)
  have hR : ∀ y : Fin k → ℝ, Formula.Realize φ y := fun y ↦ by
    simp only [φ, Formula.Realize, BoundedFormula.realize_imp, realize_anInCube_real,
      BoundedFormula.realize_bdEqual, realize_anAnalyticFun_real, realize_anConst_real,
      vars, Term.realize, Sum.elim_inl]
    intro hy
    rw [Set.indicator_of_mem hy]
  have hM := realize_formula_of_realize_real_of_isQF hqf hR M x
  simp only [φ, Formula.Realize, BoundedFormula.realize_imp, anDivInv_realize_anInCube,
    BoundedFormula.realize_bdEqual, realize_anAnalyticFun_model, anDivInv_realize_anConst,
    vars, Term.realize, Sum.elim_inl] at hM
  exact hM hx

/-- Universal transfer for evaluating a multivariate integer polynomial on analytic functions. -/
lemma evalAn_aeval_mvPolynomial {k m : ℕ} {w : Fin k → (Fin m → ℝ) → ℝ}
    (hw : ∀ i, AnalyticOnNhd ℝ (w i) (Real.unitCube m)) (p : MvPolynomial (Fin k) ℤ)
    (M : Type*) [anDivInvLang.Structure M] [M ⊨ anDivInvTheory]
    {x : Fin m → M} (hx : InUnitCubeM M x) :
    evalAn M (fun y ↦ MvPolynomial.aeval (fun i ↦ w i y) p)
      (analyticOnNhd_aeval_mvPolynomial hw p) x =
      MvPolynomial.aeval (fun i ↦ evalAn M (w i) (hw i) x) p := by
  let vars : Fin m → anDivInvLang.Term (Fin m ⊕ Fin 0) := fun i ↦ Term.var (Sum.inl i)
  let ts : Fin k → anDivInvLang.Term (Fin m ⊕ Fin 0) :=
    fun i ↦ anAnalyticFun (w i) (hw i) vars
  let g : (Fin m → ℝ) → ℝ := fun y ↦ MvPolynomial.aeval (fun i ↦ w i y) p
  let hg : AnalyticOnNhd ℝ g (Real.unitCube m) := analyticOnNhd_aeval_mvPolynomial hw p
  let φ : anDivInvLang.Formula (Fin m) :=
    anInCube vars ⟹ (anAnalyticFun g hg vars =' mvPolyAnTerm p ts)
  have hqf : φ.IsQF := BoundedFormula.IsQF.imp (isQF_anInCube vars) (isQF_equal _ _)
  have hR : ∀ y : Fin m → ℝ, Formula.Realize φ y := fun y ↦ by
    simp only [φ, Formula.Realize, BoundedFormula.realize_imp, realize_anInCube_real,
      BoundedFormula.realize_bdEqual, realize_anAnalyticFun_real, realize_mvPolyAnTerm_real,
      ts, vars, Term.realize, Sum.elim_inl]
    intro hy
    simp only [Set.indicator_of_mem hy, g]
  have hM := realize_formula_of_realize_real_of_isQF hqf hR M x
  simp only [φ, Formula.Realize, BoundedFormula.realize_imp, anDivInv_realize_anInCube,
    BoundedFormula.realize_bdEqual, realize_anAnalyticFun_model, realize_mvPolyAnTerm_model,
    ts, vars, Term.realize, Sum.elim_inl] at hM
  exact hM hx

/-- Any neighborhood of `x` in a metric space contains a closed ball of positive radius. -/
lemma exists_closedBall_subset_of_mem_nhds {E : Type*} [PseudoMetricSpace E] {x : E} {s : Set E}
    (hs : s ∈ 𝓝 x) : ∃ r > 0, Metric.closedBall x r ⊆ s := by
  obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhds_iff.mp hs
  exact ⟨ε / 2, half_pos hε, (Metric.closedBall_subset_ball (half_lt_self hε)).trans hsub⟩

/-- A finite family of `AnalyticAt` functions is simultaneously `AnalyticOnNhd` on a common
positive-radius closed ball. -/
lemma exists_closedBall_analyticOnNhd_fin {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type*} [Finite ι] {x : E} {f : ι → E → ℝ} (hf : ∀ i, AnalyticAt ℝ (f i) x) :
    ∃ r > 0, ∀ i, AnalyticOnNhd ℝ (f i) (Metric.closedBall x r) := by
  have hall : ∀ᶠ y in 𝓝 x, ∀ i, AnalyticAt ℝ (f i) y :=
    Filter.eventually_all.mpr fun i ↦ (hf i).eventually_analyticAt
  obtain ⟨r, hr, hsub⟩ := exists_closedBall_subset_of_mem_nhds hall
  exact ⟨r, hr, fun i y hy ↦ hsub hy i⟩

/-- Compactness of `Real.unitCube n`. -/
lemma isCompact_unitCube (n : ℕ) : IsCompact (Real.unitCube n) :=
  isCompact_univ_pi fun _ ↦ isCompact_Icc

/-- Universal transfer of a finite closed-box covering of `Real.unitCube n` to all models of
`anDivInvTheory`. -/
lemma inClosedBoxM_cover_of_real_cover {n k : ℕ}
    {c : Fin k → Fin n → ℝ} {ρ : Fin k → ℝ}
    (hcover : ∀ x ∈ Real.unitCube n,
      ∃ i : Fin k, ∀ j, c i j - ρ i ≤ x j ∧ x j ≤ c i j + ρ i)
    (M : Type*) [anDivInvLang.Structure M] [M ⊨ anDivInvTheory]
    {x : Fin n → M} (hx : InUnitCubeM M x) :
    ∃ i : Fin k, InClosedBoxM M (c i) (ρ i) x := by
  let vars : Fin n → anDivInvLang.Term (Fin n ⊕ Fin 0) := fun j ↦ Term.var (Sum.inl j)
  let φ : anDivInvLang.Formula (Fin n) :=
    anInCube vars ⟹
      BoundedFormula.listSup ((List.finRange k).map fun i ↦ anInClosedBox (c i) (ρ i) vars)
  have hqf : φ.IsQF := BoundedFormula.IsQF.imp (isQF_anInCube vars) <|
    isQF_listSup fun ψ hψ ↦ by
      rcases List.mem_map.mp hψ with ⟨i, _, rfl⟩
      exact isQF_anInClosedBox _ _ _
  have hR : ∀ y : Fin n → ℝ, Formula.Realize φ y := fun y ↦ by
    simp only [φ, Formula.Realize, BoundedFormula.realize_imp, realize_anInCube_real,
      BoundedFormula.realize_listSup, List.mem_map, List.mem_finRange, true_and,
      exists_exists_eq_and, realize_anInClosedBox_real, vars, Term.realize, Sum.elim_inl]
    intro hy
    exact hcover y hy
  have hM := realize_formula_of_realize_real_of_isQF hqf hR M x
  simp only [φ, Formula.Realize, BoundedFormula.realize_imp, anDivInv_realize_anInCube,
    BoundedFormula.realize_listSup, List.mem_map, List.mem_finRange, true_and,
    exists_exists_eq_and, anDivInv_realize_anInClosedBox, vars, Term.realize,
    Sum.elim_inl] at hM
  exact hM hx

/-- Folding `min` over a finite set of positive reals with initial value `1` stays positive. -/
lemma finset_fold_min_pos {ι : Type*} (s : Finset ι) {f : ι → ℝ}
    (hf : ∀ a ∈ s, 0 < f a) : 0 < s.fold min (1 : ℝ) f := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.fold_insert ha]
    exact lt_min (hf a (Finset.mem_insert_self a t))
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

/-- Folding `min` over a finite set is bounded above by every element's value. -/
lemma finset_fold_min_le {ι : Type*} (s : Finset ι) (f : ι → ℝ) {a : ι}
    (ha : a ∈ s) : s.fold min (1 : ℝ) f ≤ f a := by
  classical
  induction s using Finset.induction with
  | empty => exact (Finset.notMem_empty _ ha).elim
  | insert b t hb ih =>
    rw [Finset.fold_insert hb]
    rcases Finset.mem_insert.mp ha with rfl | ht
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (ih ht)

end CubeBasics

/-! ### 2. The Inductive Cube-Elimination Predicate and Base Case `m = 0` -/

section CubeElimDef

attribute [local instance] anDivInvField anDivInvLinearOrder

/-- Inductive predicate `HasCubeElim m`: every finite system of analytic equalities and strict
positivity inequalities on `unitCube (n + m)` admits a quantifier-free `anDivInvLang`-formula
eliminating the `m` existentially quantified cube variables uniformly across all models of
`anDivInvTheory`. -/
def HasCubeElim (m : ℕ) : Prop :=
  ∀ (n k₁ k₂ : ℕ)
    (eqs : Fin k₁ → (Fin (n + m) → ℝ) → ℝ)
    (pos : Fin k₂ → (Fin (n + m) → ℝ) → ℝ)
    (heqs : ∀ α, AnalyticOnNhd ℝ (eqs α) (Real.unitCube (n + m)))
    (hpos : ∀ β, AnalyticOnNhd ℝ (pos β) (Real.unitCube (n + m))),
    ∃ ψ : anDivInvLang.Formula (Fin n), ψ.IsQF ∧
      ∀ (M : Type) [anDivInvLang.Structure M] [M ⊨ anDivInvTheory] (x : Fin n → M),
        InUnitCubeM M x →
        (Formula.Realize ψ x ↔
          ∃ y : Fin m → M, InUnitCubeM M y ∧
            (∀ α, evalAn M (eqs α) (heqs α) (Fin.append x y) = 0) ∧
            (∀ β, 0 < evalAn M (pos β) (hpos β) (Fin.append x y)))

/-- Base case `m = 0`: there are no quantified variables to eliminate. -/
theorem hasCubeElim_zero : HasCubeElim 0 := by
  intro n k₁ k₂ eqs pos heqs hpos
  let vars : Fin (n + 0) → anDivInvLang.Term (Fin n ⊕ Fin 0) := fun i ↦ Term.var (Sum.inl i)
  let ψEq : anDivInvLang.Formula (Fin n) :=
    BoundedFormula.listInf ((List.finRange k₁).map fun α ↦
      anAnalyticFun (eqs α) (heqs α) vars =' anConst 0)
  let ψPos : anDivInvLang.Formula (Fin n) :=
    BoundedFormula.listInf ((List.finRange k₂).map fun β ↦
      anLt (anConst 0) (anAnalyticFun (pos β) (hpos β) vars))
  refine ⟨ψEq ⊓ ψPos, BoundedFormula.IsQF.inf ?_ ?_, fun M _ _ x _ ↦ ?_⟩
  · refine isQF_listInf fun φ hφ ↦ ?_
    rcases List.mem_map.mp hφ with ⟨α, _, rfl⟩
    exact isQF_equal _ _
  · refine isQF_listInf fun φ hφ ↦ ?_
    rcases List.mem_map.mp hφ with ⟨β, _, rfl⟩
    exact isQF_anLt _ _
  · have happ : ∀ y : Fin 0 → M, Fin.append x y = x := fun y ↦ by
      ext i; exact Fin.append_left x y i
    simp only [Formula.Realize, BoundedFormula.realize_inf, ψEq, ψPos,
      BoundedFormula.realize_listInf, List.mem_map, List.mem_finRange, true_and,
      forall_exists_index, forall_apply_eq_imp_iff, BoundedFormula.realize_bdEqual,
      realize_anAnalyticFun_model, anDivInv_realize_anConst_zero, anDivInv_realize_anLt,
      vars, Term.realize, Sum.elim_inl]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨Fin.elim0, fun i ↦ Fin.elim0 i, fun α ↦ by simpa [happ] using h1 α,
        fun β ↦ by simpa [happ] using h2 β⟩
    · rintro ⟨y, _, h1, h2⟩
      exact ⟨fun α ↦ by simpa [happ] using h1 α, fun β ↦ by simpa [happ] using h2 β⟩

end CubeElimDef

/-! ### 3. Sub-lemma A: Local Weierstrass Preparation + RCF Step -/

section WeierstrassStep

attribute [local instance] anDivInvField anDivInvLinearOrder

/-- Parameter index set for the RCF elimination formula in `exists_qf_weierstrass_step`. -/
private abbrev WeierIdx (m : ℕ) {r₁ r₂ : ℕ}
    (d_eq : Fin r₁ → ℕ) (d_pos : Fin r₂ → ℕ) : Type :=
  (Fin 2 ⊕ (Fin (m + 1) ⊕ Fin (m + 1))) ⊕
    ((Σ α : Fin r₁, Fin (d_eq α)) ⊕ (Σ β : Fin r₂, Fin (d_pos β)))

/-- The `(Language.ring.sum Language.order)`-formula expressing existence of $t \in [-\delta,
\delta]$ satisfying $-\varepsilon \le L_i + a_i t \le \varepsilon$, $P_\alpha(t) = 0$, and
$\mathrm{sgn}_\beta P_\beta(t) > 0$. -/
private noncomputable def weierstrassRCFFormula (m : ℕ) {r₁ r₂ : ℕ}
    (d_eq : Fin r₁ → ℕ) (d_pos : Fin r₂ → ℕ) (sgn_pos : Fin r₂ → Bool) :
    (Language.ring.sum Language.order).Formula (Fin (Fintype.card (WeierIdx m d_eq d_pos))) :=
  let eW := Fintype.equivFin (WeierIdx m d_eq d_pos)
  let K := Fintype.card (WeierIdx m d_eq d_pos)
  let vDelta : (Language.ring.sum Language.order).Term (Fin K ⊕ Fin 1) :=
    Term.var (Sum.inl (eW (Sum.inl (Sum.inl 0))))
  let vEps : (Language.ring.sum Language.order).Term (Fin K ⊕ Fin 1) :=
    Term.var (Sum.inl (eW (Sum.inl (Sum.inl 1))))
  let vALast : Fin (m + 1) → (Language.ring.sum Language.order).Term (Fin K ⊕ Fin 1) :=
    fun i ↦ Term.var (Sum.inl (eW (Sum.inl (Sum.inr (Sum.inl i)))))
  let vLin : Fin (m + 1) → (Language.ring.sum Language.order).Term (Fin K ⊕ Fin 1) :=
    fun i ↦ Term.var (Sum.inl (eW (Sum.inl (Sum.inr (Sum.inr i)))))
  let vCEq : (α : Fin r₁) → Fin (d_eq α) →
      (Language.ring.sum Language.order).Term (Fin K ⊕ Fin 1) :=
    fun α k ↦ Term.var (Sum.inl (eW (Sum.inr (Sum.inl ⟨α, k⟩))))
  let vCPos : (β : Fin r₂) → Fin (d_pos β) →
      (Language.ring.sum Language.order).Term (Fin K ⊕ Fin 1) :=
    fun β k ↦ Term.var (Sum.inl (eW (Sum.inr (Sum.inr ⟨β, k⟩))))
  let vT : (Language.ring.sum Language.order).Term (Fin K ⊕ Fin 1) := Term.var (Sum.inr 0)
  let boxT := orLe (orNeg vDelta) vT ⊓ orLe vT vDelta
  let boxA := BoundedFormula.listInf ((List.finRange (m + 1)).map fun i ↦
    let linT := orAdd (vLin i) (orMul (vALast i) vT)
    orLe (orNeg vEps) linT ⊓ orLe linT vEps)
  let eqP := BoundedFormula.listInf ((List.finRange r₁).map fun α ↦
    orMonicPoly (vCEq α) vT =' orZero)
  let posP := BoundedFormula.listInf ((List.finRange r₂).map fun β ↦
    if sgn_pos β then orLt orZero (orMonicPoly (vCPos β) vT)
    else orLt (orMonicPoly (vCPos β) vT) orZero)
  BoundedFormula.ex (boxT ⊓ (boxA ⊓ (eqP ⊓ posP)))

private lemma realize_translate_weierstrassRCFFormula {m r₁ r₂ : ℕ}
    (d_eq : Fin r₁ → ℕ) (d_pos : Fin r₂ → ℕ) (sgn_pos : Fin r₂ → Bool)
    (M : Type*) [anDivInvLang.Structure M] [M ⊨ anDivInvTheory]
    (w : Fin (Fintype.card (WeierIdx m d_eq d_pos)) → M) :
    Formula.Realize (translateOrderRingFormula (weierstrassRCFFormula m d_eq d_pos sgn_pos)) w ↔
      ∃ t : M,
        (-(w (Fintype.equivFin (WeierIdx m d_eq d_pos) (Sum.inl (Sum.inl 0)))) ≤ t ∧
          t ≤ w (Fintype.equivFin (WeierIdx m d_eq d_pos) (Sum.inl (Sum.inl 0)))) ∧
        (∀ i : Fin (m + 1),
          -(w (Fintype.equivFin (WeierIdx m d_eq d_pos) (Sum.inl (Sum.inl 1)))) ≤
            w (Fintype.equivFin (WeierIdx m d_eq d_pos) (Sum.inl (Sum.inr (Sum.inr i)))) +
              w (Fintype.equivFin (WeierIdx m d_eq d_pos) (Sum.inl (Sum.inr (Sum.inl i)))) * t ∧
          w (Fintype.equivFin (WeierIdx m d_eq d_pos) (Sum.inl (Sum.inr (Sum.inr i)))) +
              w (Fintype.equivFin (WeierIdx m d_eq d_pos) (Sum.inl (Sum.inr (Sum.inl i)))) * t ≤
            w (Fintype.equivFin (WeierIdx m d_eq d_pos) (Sum.inl (Sum.inl 1)))) ∧
        (∀ α : Fin r₁,
          t ^ d_eq α + ∑ k : Fin (d_eq α),
            w (Fintype.equivFin (WeierIdx m d_eq d_pos) (Sum.inr (Sum.inl ⟨α, k⟩))) *
              t ^ (k : ℕ) = 0) ∧
        (∀ β : Fin r₂,
          if sgn_pos β then
            0 < t ^ d_pos β + ∑ k : Fin (d_pos β),
              w (Fintype.equivFin (WeierIdx m d_eq d_pos) (Sum.inr (Sum.inr ⟨β, k⟩))) *
                t ^ (k : ℕ)
          else
            t ^ d_pos β + ∑ k : Fin (d_pos β),
              w (Fintype.equivFin (WeierIdx m d_eq d_pos) (Sum.inr (Sum.inr ⟨β, k⟩))) *
                t ^ (k : ℕ) < 0) := by
  have hex : ∀ (φ : (Language.ring.sum Language.order).BoundedFormula _ 1),
      Formula.Realize (translateOrderRingFormula φ.ex) w ↔
        ∃ t : M, (translateOrderRingFormula φ).Realize w (Fin.snoc default t) := fun φ ↦ by
    rw [Formula.Realize, realize_translateOrderRingFormula,
      @BoundedFormula.realize_ex _ M (orderRingStructureOfAnDivInv M)]
    exact exists_congr fun t ↦ (realize_translateOrderRingFormula φ w _).symm
  have hinf : ∀ (φ ψ : (Language.ring.sum Language.order).BoundedFormula _ 1)
      (xs : Fin 1 → M),
      (translateOrderRingFormula (φ ⊓ ψ)).Realize w xs ↔
        (translateOrderRingFormula φ).Realize w xs ∧
        (translateOrderRingFormula ψ).Realize w xs := fun φ ψ xs ↦ by
    rw [realize_translateOrderRingFormula,
      @BoundedFormula.realize_inf _ M (orderRingStructureOfAnDivInv M),
      ← realize_translateOrderRingFormula, ← realize_translateOrderRingFormula]
  have hlistInf : ∀ (l : List ((Language.ring.sum Language.order).BoundedFormula _ 1))
      (xs : Fin 1 → M),
      (translateOrderRingFormula (BoundedFormula.listInf l)).Realize w xs ↔
        ∀ φ ∈ l, (translateOrderRingFormula φ).Realize w xs := fun l xs ↦ by
    rw [realize_translateOrderRingFormula,
      @BoundedFormula.realize_listInf _ M (orderRingStructureOfAnDivInv M)]
    exact forall_congr' fun φ ↦ imp_congr_right fun _ ↦
      (realize_translateOrderRingFormula φ w xs).symm
  have heq_tr : ∀ (t₁ t₂ : (Language.ring.sum Language.order).Term (_ ⊕ Fin 1))
      (xs : Fin 1 → M),
      (translateOrderRingFormula (t₁ =' t₂)).Realize w xs ↔
        (translateOrderRingTerm t₁).realize (Sum.elim w xs) =
        (translateOrderRingTerm t₂).realize (Sum.elim w xs) := fun _ _ _ ↦ Iff.rfl
  rw [weierstrassRCFFormula, hex]
  refine exists_congr fun t ↦ ?_
  have h0 : ∀ (xs : Fin 0 → M) (a : Fin (Fintype.card (WeierIdx m d_eq d_pos))),
      (translateOrderRingTerm (Term.var (Sum.inl a : _ ⊕ Fin 1))).realize
        (Sum.elim w (Fin.snoc xs t)) = w a := fun _ _ ↦ rfl
  have ht : ∀ (xs : Fin 0 → M),
      (translateOrderRingTerm (Term.var (Sum.inr (0 : Fin 1)))).realize
        (Sum.elim w (Fin.snoc xs t)) = t := fun xs ↦
    Fin.snoc_last (α := fun _ ↦ M) t xs
  simp only [hinf, hlistInf, heq_tr, List.mem_map, List.mem_finRange, true_and,
    forall_exists_index, forall_apply_eq_imp_iff, realize_translate_orLe, realize_translate_orNeg,
    realize_translate_orAdd, realize_translate_orMul, realize_translate_orMonicPoly,
    realize_translate_orZero, h0, ht]
  refine and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl ?_))
  refine forall_congr' fun β ↦ ?_
  cases h : sgn_pos β <;>
    simp [realize_translate_orLt, realize_translate_orMonicPoly, realize_translate_orZero, h0, ht]

/-- Helper: realize a monic polynomial term in `anDivInvLang`. -/
private noncomputable def anMonicPoly {γ : Type*} {d : ℕ}
    (cs : Fin d → anDivInvLang.Term γ) (t : anDivInvLang.Term γ) : anDivInvLang.Term γ :=
  (List.finRange d).foldr (fun k acc ↦ anAdd (anMul (cs k) (anPow t k)) acc) (anPow t d)

private lemma realize_anMonicPoly_real {γ : Type*} {d : ℕ}
    (cs : Fin d → anDivInvLang.Term γ) (t : anDivInvLang.Term γ) (v : γ → ℝ) :
    (anMonicPoly cs t).realize v =
      (t.realize v) ^ d + ∑ k : Fin d, (cs k).realize v * (t.realize v) ^ (k : ℕ) := by
  have hfold : ∀ (l : List (Fin d)) (acc : anDivInvLang.Term γ),
      (l.foldr (fun k a ↦ anAdd (anMul (cs k) (anPow t k)) a) acc).realize v =
        (l.map fun k ↦ (cs k).realize v * (t.realize v) ^ (k : ℕ)).sum + acc.realize v := by
    intro l acc
    induction l with
    | nil => simp
    | cons k ls ih => simp [ih, add_assoc]
  rw [anMonicPoly, hfold, realize_anPow_real, add_comm]
  simp [Fin.sum_univ_def]

private lemma realize_anMonicPoly_model {γ : Type*} {d : ℕ}
    (cs : Fin d → anDivInvLang.Term γ) (t : anDivInvLang.Term γ)
    (M : Type*) [anDivInvLang.Structure M] [M ⊨ anDivInvTheory] (v : γ → M) :
    (anMonicPoly cs t).realize v =
      (t.realize v) ^ d + ∑ k : Fin d, (cs k).realize v * (t.realize v) ^ (k : ℕ) := by
  have hfold : ∀ (l : List (Fin d)) (acc : anDivInvLang.Term γ),
      (l.foldr (fun k a ↦ anAdd (anMul (cs k) (anPow t k)) a) acc).realize v =
        (l.map fun k ↦ (cs k).realize v * (t.realize v) ^ (k : ℕ)).sum + acc.realize v := by
    intro l acc
    induction l with
    | nil => simp
    | cons k ls ih =>
      simp only [List.foldr_cons, List.map_cons, List.sum_cons, anDivInv_realize_anAdd,
        anDivInv_realize_anMul, anDivInv_realize_anPow, ih, add_assoc]
  rw [anMonicPoly, hfold, anDivInv_realize_anPow, add_comm]
  simp [Fin.sum_univ_def]

/-- Helper: linear combination term $\sum_{j < k} c_j t_j$ in `anDivInvLang`. -/
private noncomputable def anLinComb {γ : Type*} {k : ℕ}
    (c : Fin k → ℝ) (ts : Fin k → anDivInvLang.Term γ) : anDivInvLang.Term γ :=
  (List.finRange k).foldr (fun j acc ↦ anAdd (anMul (anConst (c j)) (ts j)) acc) (anConst 0)

private lemma realize_anLinComb_real {γ : Type*} {k : ℕ}
    (c : Fin k → ℝ) (ts : Fin k → anDivInvLang.Term γ) (v : γ → ℝ) :
    (anLinComb c ts).realize v = ∑ j : Fin k, c j * (ts j).realize v := by
  have hfold : ∀ (l : List (Fin k)),
      (l.foldr (fun j a ↦ anAdd (anMul (anConst (c j)) (ts j)) a) (anConst 0)).realize v =
        (l.map fun j ↦ c j * (ts j).realize v).sum := by
    intro l
    induction l with
    | nil => simp
    | cons j ls ih => simp [ih]
  rw [anLinComb, hfold, Fin.sum_univ_def]

private lemma realize_anLinComb_model {γ : Type*} {k : ℕ}
    (c : Fin k → ℝ) (ts : Fin k → anDivInvLang.Term γ)
    (M : Type*) [anDivInvLang.Structure M] [M ⊨ anDivInvTheory] (v : γ → M) :
    (anLinComb c ts).realize v = ∑ j : Fin k, anConstHom M (c j) * (ts j).realize v := by
  have hfold : ∀ (l : List (Fin k)),
      (l.foldr (fun j a ↦ anAdd (anMul (anConst (c j)) (ts j)) a) (anConst 0)).realize v =
        (l.map fun j ↦ anConstHom M (c j) * (ts j).realize v).sum := by
    intro l
    induction l with
    | nil => exact anDivInv_realize_anConst_zero M v
    | cons j ls ih =>
      simp only [List.foldr_cons, List.map_cons, List.sum_cons, anDivInv_realize_anAdd,
        anDivInv_realize_anMul, anDivInv_realize_anConst, ih]
  rw [anLinComb, hfold, Fin.sum_univ_def]

/-- Matrix representation of a continuous linear map on `Fin k → ℝ`. -/
private lemma clm_pi_apply {k : ℕ} (L : (Fin k → ℝ) →L[ℝ] (Fin k → ℝ))
    (y : Fin k → ℝ) (i : Fin k) :
    L y i = ∑ j : Fin k, L (Pi.single j 1) i * y j := by
  have hy : y = ∑ j : Fin k, y j • Pi.single j (1 : ℝ) := by
    ext j; simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hy]
  simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

/-- **Sub-lemma A (Local Weierstrass Preparation + RCF Step)**:
Assuming `HasCubeElim m`, any finite family of analytic functions at `(w₀, 0)` whose vertical
slices `y ↦ H (w₀, y)` do not vanish identically near `0` admits radii `η > 0`, `ε₀ > 0` so
for every `ε ∈ (0, ε₀]`, projecting out `v ∈ [-1, 1]^{m+1}` (scaling `y = ε • v`) over
`u ∈ [-1, 1]^N` (scaling `w = w₀ + η • u`) is uniformly equivalent to a quantifier-free
`anDivInvLang`-formula across all models of `anDivInvTheory`. -/
theorem exists_qf_weierstrass_step {m : ℕ} (ih : HasCubeElim m)
    {N r₁ r₂ : ℕ} (w₀ : Fin N → ℝ)
    (H_eq : Fin r₁ → (Fin N → ℝ) × (Fin (m + 1) → ℝ) → ℝ)
    (H_pos : Fin r₂ → (Fin N → ℝ) × (Fin (m + 1) → ℝ) → ℝ)
    (h_eq_an : ∀ α, AnalyticAt ℝ (H_eq α) (w₀, 0))
    (h_pos_an : ∀ β, AnalyticAt ℝ (H_pos β) (w₀, 0))
    (h_eq_nz : ∀ α, ¬ (fun y ↦ H_eq α (w₀, y)) =ᶠ[𝓝 (0 : Fin (m + 1) → ℝ)] 0)
    (h_pos_nz : ∀ β, ¬ (fun y ↦ H_pos β (w₀, y)) =ᶠ[𝓝 (0 : Fin (m + 1) → ℝ)] 0) :
    ∃ (η : ℝ) (_ : 0 < η) (ε₀ : ℝ) (_ : 0 < ε₀)
      (h_eq_on : ∀ α, AnalyticOnNhd ℝ (H_eq α)
        (Metric.closedBall w₀ η ×ˢ Metric.closedBall 0 ε₀))
      (h_pos_on : ∀ β, AnalyticOnNhd ℝ (H_pos β)
        (Metric.closedBall w₀ η ×ˢ Metric.closedBall 0 ε₀)),
      ∀ (ε : ℝ) (hε : 0 < ε) (hε_le : ε ≤ ε₀),
        ∃ ψ : anDivInvLang.Formula (Fin N), ψ.IsQF ∧
          ∀ (M : Type) [anDivInvLang.Structure M] [M ⊨ anDivInvTheory] (u : Fin N → M),
            InUnitCubeM M u →
            (Formula.Realize ψ u ↔
              ∃ v : Fin (m + 1) → M, InUnitCubeM M v ∧
                (∀ α, evalAn M (rescalePair w₀ 0 η ε (H_eq α))
                  (analyticOnNhd_rescalePair (by linarith) hε.le
                    ((h_eq_on α).mono (Set.prod_mono le_rfl
                      (Metric.closedBall_subset_closedBall hε_le))))
                  (Fin.append u v) = 0) ∧
                (∀ β, 0 < evalAn M (rescalePair w₀ 0 η ε (H_pos β))
                  (analyticOnNhd_rescalePair (by linarith) hε.le
                    ((h_pos_on β).mono (Set.prod_mono le_rfl
                      (Metric.closedBall_subset_closedBall hε_le))))
                  (Fin.append u v))) := by
  classical
  -- Step 1: Common nonsingular linear automorphism A of Fin (m + 1) → ℝ
  let sliceAll : Fin r₁ ⊕ Fin r₂ → (Fin (m + 1) → ℝ) → ℝ :=
    Sum.elim (fun α y ↦ H_eq α (w₀, y)) (fun β y ↦ H_pos β (w₀, y))
  have hslice_an : ∀ γ, AnalyticAt ℝ (sliceAll γ) 0 := by
    rintro (α | β)
    · exact (h_eq_an α).comp_of_eq (analyticAt_const.prod analyticAt_id) rfl
    · exact (h_pos_an β).comp_of_eq (analyticAt_const.prod analyticAt_id) rfl
  have hslice_nz : ∀ γ, ¬ sliceAll γ =ᶠ[𝓝 (0 : Fin (m + 1) → ℝ)] 0 := by
    rintro (α | β)
    · exact h_eq_nz α
    · exact h_pos_nz β
  obtain ⟨A, hA_ord⟩ := Real.exists_common_nonsingular_equiv hslice_an hslice_nz
  choose d_eq hd_eq using fun α ↦ hA_ord (Sum.inl α)
  choose d_pos hd_pos using fun β ↦ hA_ord (Sum.inr β)
  let aMat : Fin (m + 1) → Fin (m + 1) → ℝ := fun i j ↦ A (Pi.single j 1) i
  let bMat : Fin (m + 1) → Fin (m + 1) → ℝ := fun i j ↦ A.symm (Pi.single j 1) i
  have hA_eq : ∀ y i, A y i = ∑ j : Fin (m + 1), aMat i j * y j :=
    fun y i ↦ clm_pi_apply A.toContinuousLinearMap y i
  have hB_eq : ∀ y i, A.symm y i = ∑ j : Fin (m + 1), bMat i j * y j :=
    fun y i ↦ clm_pi_apply A.symm.toContinuousLinearMap y i
  -- Step 2: Real Weierstrass preparation for G_eq α and G_pos β
  let splitMap : (Fin (N + m) → ℝ) × ℝ → (Fin N → ℝ) × (Fin (m + 1) → ℝ) :=
    fun p ↦ (fun i ↦ p.1 (Fin.castAdd m i),
             A (Fin.snoc (fun j ↦ p.1 (Fin.natAdd N j)) p.2))
  have hsplit_an : ∀ q, AnalyticAt ℝ splitMap q := fun q ↦ by
    refine AnalyticAt.prod ?_ ?_
    · rw [analyticAt_pi_iff]
      intro i
      exact ((ContinuousLinearMap.proj (R := ℝ) (Fin.castAdd m i)).analyticAt q.1).comp
        analyticAt_fst
    · refine (A.analyticAt _).comp ?_
      rw [analyticAt_pi_iff]
      intro j
      refine Fin.lastCases ?_ (fun j' ↦ ?_) j
      · simpa only [Fin.snoc_last] using analyticAt_snd
      · simp only [Fin.snoc_castSucc]
        exact ((ContinuousLinearMap.proj (R := ℝ) (Fin.natAdd N j')).analyticAt q.1).comp
          analyticAt_fst
  let p₀ : (Fin (N + m) → ℝ) × ℝ := (Fin.append w₀ 0, 0)
  have hsplit_p₀ : splitMap p₀ = (w₀, 0) := by
    refine Prod.ext (funext fun i ↦ by simp [splitMap, p₀]) ?_
    change A (Fin.snoc (α := fun _ ↦ ℝ)
      (fun j : Fin m ↦ (Fin.append w₀ (0 : Fin m → ℝ)) (Fin.natAdd N j)) (0 : ℝ)) = 0
    have hsn : Fin.snoc (α := fun _ ↦ ℝ)
        (fun j : Fin m ↦ (Fin.append w₀ (0 : Fin m → ℝ)) (Fin.natAdd N j))
        (0 : ℝ) = 0 := by
      ext j
      refine Fin.lastCases (by simp) (fun j' ↦ by simp) j
    rw [hsn, map_zero]
  let G_eq : Fin r₁ → (Fin (N + m) → ℝ) × ℝ → ℝ := fun α p ↦ H_eq α (splitMap p)
  let G_pos : Fin r₂ → (Fin (N + m) → ℝ) × ℝ → ℝ :=
    fun β p ↦ H_pos β (splitMap p)
  have hG_eq_an : ∀ α, AnalyticAt ℝ (G_eq α) p₀ := fun α ↦
    (h_eq_an α).comp_of_eq (hsplit_an p₀) hsplit_p₀
  have hG_pos_an : ∀ β, AnalyticAt ℝ (G_pos β) p₀ := fun β ↦
    (h_pos_an β).comp_of_eq (hsplit_an p₀) hsplit_p₀
  have hwp_eq : ∀ α, ∃ (c : Fin (d_eq α) → (Fin (N + m) → ℝ) → ℝ)
      (u : (Fin (N + m) → ℝ) × ℝ → ℝ),
      (∀ k, AnalyticAt ℝ (c k) p₀.1) ∧ AnalyticAt ℝ u p₀ ∧ u p₀ ≠ 0 ∧
      G_eq α =ᶠ[𝓝 p₀] fun p ↦
        (TauCeti.Polynomial.monicOfCoeff (fun k ↦ c k p.1)).eval p.2 * u p := fun α ↦ by
    have hord : analyticOrderAt (fun t ↦ G_eq α (p₀.1, t)) 0 = d_eq α := by
      have hfun : (fun t ↦ G_eq α (p₀.1, t)) = fun t ↦ H_eq α (w₀, A (Fin.snoc 0 t)) := by
        ext t
        simp only [G_eq, splitMap, p₀, Fin.append_left, Fin.append_right]
      rw [hfun]
      exact hd_eq α
    obtain ⟨c, u, hc, _, hu, hu0, hfeq⟩ :=
      (hG_eq_an α).exists_weierstrassPreparation_real hord
    exact ⟨c, u, hc, hu, hu0, by simpa only [sub_zero] using hfeq⟩
  have hwp_pos : ∀ β, ∃ (c : Fin (d_pos β) → (Fin (N + m) → ℝ) → ℝ)
      (u : (Fin (N + m) → ℝ) × ℝ → ℝ),
      (∀ k, AnalyticAt ℝ (c k) p₀.1) ∧ AnalyticAt ℝ u p₀ ∧ u p₀ ≠ 0 ∧
      G_pos β =ᶠ[𝓝 p₀] fun p ↦
        (TauCeti.Polynomial.monicOfCoeff (fun k ↦ c k p.1)).eval p.2 * u p := fun β ↦ by
    have hord : analyticOrderAt (fun t ↦ G_pos β (p₀.1, t)) 0 = d_pos β := by
      have hfun : (fun t ↦ G_pos β (p₀.1, t)) =
          fun t ↦ H_pos β (w₀, A (Fin.snoc 0 t)) := by
        ext t
        simp only [G_pos, splitMap, p₀, Fin.append_left, Fin.append_right]
      rw [hfun]
      exact hd_pos β
    obtain ⟨c, u, hc, _, hu, hu0, hfeq⟩ :=
      (hG_pos_an β).exists_weierstrassPreparation_real hord
    exact ⟨c, u, hc, hu, hu0, by simpa only [sub_zero] using hfeq⟩
  choose c_eq u_eq hc_eq_an hu_eq_an hu_eq_ne hG_eq_fac using hwp_eq
  choose c_pos u_pos hc_pos_an hu_pos_an hu_pos_ne hG_pos_fac using hwp_pos
  let sgn_pos : Fin r₂ → Bool := fun β ↦ decide (0 < u_pos β p₀)
  -- Step 3: Choose common radii η > 0, δ > 0, ε₀ > 0
  have hnhds_p₀ : ∀ᶠ p in 𝓝 p₀,
      (∀ α k, AnalyticAt ℝ (c_eq α k) p.1) ∧
      (∀ β k, AnalyticAt ℝ (c_pos β k) p.1) ∧
      (∀ α, u_eq α p ≠ 0 ∧ G_eq α p =
        (TauCeti.Polynomial.monicOfCoeff (fun k ↦ c_eq α k p.1)).eval p.2 * u_eq α p) ∧
      (∀ β, (if sgn_pos β then 0 < u_pos β p else u_pos β p < 0) ∧ G_pos β p =
        (TauCeti.Polynomial.monicOfCoeff (fun k ↦ c_pos β k p.1)).eval p.2 * u_pos β p) := by
    refine Filter.Eventually.and ?_ (Filter.Eventually.and ?_ (Filter.Eventually.and ?_ ?_))
    · refine Filter.eventually_all.mpr fun α ↦ Filter.eventually_all.mpr fun k ↦ ?_
      exact continuous_fst.continuousAt.eventually ((hc_eq_an α k).eventually_analyticAt)
    · refine Filter.eventually_all.mpr fun β ↦ Filter.eventually_all.mpr fun k ↦ ?_
      exact continuous_fst.continuousAt.eventually ((hc_pos_an β k).eventually_analyticAt)
    · refine Filter.eventually_all.mpr fun α ↦ Filter.Eventually.and ?_ (hG_eq_fac α)
      exact (hu_eq_an α).continuousAt.eventually_ne (hu_eq_ne α)
    · refine Filter.eventually_all.mpr fun β ↦ Filter.Eventually.and ?_ (hG_pos_fac β)
      cases hs : sgn_pos β
      · have hlt : u_pos β p₀ < 0 := by
          have hnot : ¬ (0 < u_pos β p₀) := by simpa [sgn_pos] using hs
          exact lt_of_le_of_ne (not_lt.mp hnot) (hu_pos_ne β)
        simpa [hs] using (hu_pos_an β).continuousAt.eventually (gt_mem_nhds hlt)
      · have hgt : 0 < u_pos β p₀ := by simpa [sgn_pos] using hs
        simpa [hs] using (hu_pos_an β).continuousAt.eventually (lt_mem_nhds hgt)
  obtain ⟨r₁_rad, hr₁_rad, hsub₁⟩ := exists_closedBall_subset_of_mem_nhds hnhds_p₀
  have hnhds_H : ∀ᶠ q in 𝓝 (w₀, (0 : Fin (m + 1) → ℝ)),
      (∀ α, AnalyticAt ℝ (H_eq α) q) ∧ (∀ β, AnalyticAt ℝ (H_pos β) q) :=
    Filter.Eventually.and
      (Filter.eventually_all.mpr fun α ↦ (h_eq_an α).eventually_analyticAt)
      (Filter.eventually_all.mpr fun β ↦ (h_pos_an β).eventually_analyticAt)
  obtain ⟨r₂_rad, hr₂_rad, hsub₂⟩ := exists_closedBall_subset_of_mem_nhds hnhds_H
  let η : ℝ := min r₁_rad r₂_rad
  have hη : 0 < η := lt_min hr₁_rad hr₂_rad
  let δ : ℝ := r₁_rad
  have hδ : 0 < δ := hr₁_rad
  let Bsum : ℝ := 1 + ∑ k : Fin (m + 1), ∑ i : Fin (m + 1), |bMat k i|
  have hBsum_pos : 0 < Bsum := by
    have : 0 ≤ ∑ k : Fin (m + 1), ∑ i : Fin (m + 1), |bMat k i| :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    linarith
  let ε₀ : ℝ := min r₂_rad (δ / Bsum)
  have hε₀ : 0 < ε₀ := lt_min hr₂_rad (div_pos hδ hBsum_pos)
  have h_eq_on : ∀ α, AnalyticOnNhd ℝ (H_eq α)
      (Metric.closedBall w₀ η ×ˢ Metric.closedBall 0 ε₀) := fun α q hq ↦ by
    have hq' : q ∈ Metric.closedBall (w₀, (0 : Fin (m + 1) → ℝ)) r₂_rad := by
      rw [← closedBall_prod_same]
      exact ⟨Metric.closedBall_subset_closedBall (min_le_right _ _) hq.1,
             Metric.closedBall_subset_closedBall (min_le_left _ _) hq.2⟩
    exact (hsub₂ hq').1 α
  have h_pos_on : ∀ β, AnalyticOnNhd ℝ (H_pos β)
      (Metric.closedBall w₀ η ×ˢ Metric.closedBall 0 ε₀) := fun β q hq ↦ by
    have hq' : q ∈ Metric.closedBall (w₀, (0 : Fin (m + 1) → ℝ)) r₂_rad := by
      rw [← closedBall_prod_same]
      exact ⟨Metric.closedBall_subset_closedBall (min_le_right _ _) hq.1,
             Metric.closedBall_subset_closedBall (min_le_left _ _) hq.2⟩
    exact (hsub₂ hq').2 β
  refine ⟨η, hη, ε₀, hε₀, h_eq_on, h_pos_on, ?_⟩
  -- Step 4: Fix any ε ∈ (0, ε₀] and build the QF formula via RCF + HasCubeElim m
  intro ε hε hε_le
  have hB_bound : ∀ k : Fin (m + 1), (∑ i : Fin (m + 1), |bMat k i|) * ε ≤ δ := fun k ↦ by
    have h1 : ∑ i : Fin (m + 1), |bMat k i| ≤ Bsum := by
      have hsingle : ∑ i : Fin (m + 1), |bMat k i| ≤
          ∑ k' : Fin (m + 1), ∑ i : Fin (m + 1), |bMat k' i| :=
        Finset.single_le_sum (f := fun k' ↦ ∑ i : Fin (m + 1), |bMat k' i|)
          (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ k)
      linarith
    have h2 : ε ≤ δ / Bsum := hε_le.trans (min_le_right _ _)
    have h3 : Bsum * ε ≤ δ := by rwa [le_div_iff₀' hBsum_pos] at h2
    exact (mul_le_mul_of_nonneg_right h1 hε.le).trans h3
  have h_eq_res_an : ∀ α, AnalyticOnNhd ℝ (rescalePair w₀ 0 η ε (H_eq α))
      (Real.unitCube (N + (m + 1))) := fun α ↦
    analyticOnNhd_rescalePair hη.le hε.le
      ((h_eq_on α).mono (Set.prod_mono le_rfl (Metric.closedBall_subset_closedBall hε_le)))
  have h_pos_res_an : ∀ β, AnalyticOnNhd ℝ (rescalePair w₀ 0 η ε (H_pos β))
      (Real.unitCube (N + (m + 1))) := fun β ↦
    analyticOnNhd_rescalePair hη.le hε.le
      ((h_pos_on β).mono (Set.prod_mono le_rfl (Metric.closedBall_subset_closedBall hε_le)))
  -- Rescaled Weierstrass coefficients on unitCube (N + m)
  let cEqRes : (α : Fin r₁) → Fin (d_eq α) → (Fin (N + m) → ℝ) → ℝ :=
    fun α k p ↦ c_eq α k (Fin.append (fun i ↦ w₀ i + η * p (Fin.castAdd m i))
      (fun j ↦ δ * p (Fin.natAdd N j)))
  let cPosRes : (β : Fin r₂) → Fin (d_pos β) → (Fin (N + m) → ℝ) → ℝ :=
    fun β k p ↦ c_pos β k (Fin.append (fun i ↦ w₀ i + η * p (Fin.castAdd m i))
      (fun j ↦ δ * p (Fin.natAdd N j)))
  have hmap_base_an : ∀ p, AnalyticAt ℝ (fun q : Fin (N + m) → ℝ ↦
      Fin.append (fun i ↦ w₀ i + η * q (Fin.castAdd m i))
        (fun j ↦ δ * q (Fin.natAdd N j))) p := fun p ↦ by
    rw [analyticAt_pi_iff]
    intro idx
    refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) idx
    · simp only [Fin.append_left]
      exact analyticAt_const.add (analyticAt_const.mul
        ((ContinuousLinearMap.proj (R := ℝ) (Fin.castAdd m i)).analyticAt p))
    · simp only [Fin.append_right]
      exact analyticAt_const.mul
        ((ContinuousLinearMap.proj (R := ℝ) (Fin.natAdd N j)).analyticAt p)
  have hmap_base_mem : ∀ p ∈ Real.unitCube (N + m),
      (Fin.append (fun i ↦ w₀ i + η * p (Fin.castAdd m i))
        (fun j ↦ δ * p (Fin.natAdd N j)), (0 : ℝ)) ∈ Metric.closedBall p₀ r₁_rad := by
    intro p hp
    rw [Real.mem_unitCube_iff] at hp
    rw [← closedBall_prod_same]
    refine ⟨(mem_closedBall_pi_iff hr₁_rad.le).mpr fun idx ↦ ?_,
            Metric.mem_closedBall_self hr₁_rad.le⟩
    refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) idx
    · simp only [Fin.append_left]
      obtain ⟨h1, h2⟩ := hp (Fin.castAdd m i)
      have hηr : η ≤ r₁_rad := min_le_left _ _
      exact ⟨by nlinarith, by nlinarith⟩
    · simp only [Fin.append_right, Pi.zero_apply]
      obtain ⟨h1, h2⟩ := hp (Fin.natAdd N j)
      exact ⟨by nlinarith, by nlinarith⟩
  have hcEqRes_an : ∀ α k, AnalyticOnNhd ℝ (cEqRes α k) (Real.unitCube (N + m)) :=
    fun α k p hp ↦ ((hsub₁ (hmap_base_mem p hp)).1 α k).comp_of_eq (hmap_base_an p) rfl
  have hcPosRes_an : ∀ β k, AnalyticOnNhd ℝ (cPosRes β k) (Real.unitCube (N + m)) :=
    fun β k p hp ↦ ((hsub₁ (hmap_base_mem p hp)).2.1 β k).comp_of_eq (hmap_base_an p) rfl
  -- Analytic parameter tuple W : Fin K → (Fin (N + m) → ℝ) → ℝ on unitCube (N + m)
  let eW := Fintype.equivFin (WeierIdx m d_eq d_pos)
  let K := Fintype.card (WeierIdx m d_eq d_pos)
  let W_raw : WeierIdx m d_eq d_pos → (Fin (N + m) → ℝ) → ℝ
    | Sum.inl (Sum.inl 0) => fun _ ↦ δ
    | Sum.inl (Sum.inl 1) => fun _ ↦ ε
    | Sum.inl (Sum.inr (Sum.inl i)) => fun _ ↦ aMat i (Fin.last m)
    | Sum.inl (Sum.inr (Sum.inr i)) =>
        fun p ↦ ∑ j : Fin m, aMat i j.castSucc * (δ * p (Fin.natAdd N j))
    | Sum.inr (Sum.inl ⟨α, k⟩) => cEqRes α k
    | Sum.inr (Sum.inr ⟨β, k⟩) => cPosRes β k
  let W : Fin K → (Fin (N + m) → ℝ) → ℝ := fun idx ↦ W_raw (eW.symm idx)
  have hW_eW : ∀ x, W (eW x) = W_raw x := fun x ↦ congrArg W_raw (eW.symm_apply_apply x)
  have hW_an : ∀ idx, AnalyticOnNhd ℝ (W idx) (Real.unitCube (N + m)) := fun idx ↦ by
    dsimp only [W]
    rcases eW.symm idx with ((i | (i | i)) | (⟨α, k⟩ | ⟨β, k⟩))
    · fin_cases i
      · exact fun _ _ ↦ analyticAt_const
      · exact fun _ _ ↦ analyticAt_const
    · exact fun _ _ ↦ analyticAt_const
    · intro p _
      exact Finset.univ.analyticAt_fun_sum fun j _ ↦
        analyticAt_const.mul (analyticAt_const.mul
          ((ContinuousLinearMap.proj (R := ℝ) (Fin.natAdd N j)).analyticAt p))
    · exact hcEqRes_an α k
    · exact hcPosRes_an β k
  -- Apply RCF DNF elimination to weierstrassRCFFormula
  obtain ⟨clauses, hclauses⟩ :=
    exists_mvPoly_dnf_of_orderRing_formula (weierstrassRCFFormula m d_eq d_pos sgn_pos)
  -- Apply HasCubeElim m to each clause
  have hclause_qf : ∀ c ∈ clauses, ∃ ψc : anDivInvLang.Formula (Fin N), ψc.IsQF ∧
      ∀ (M : Type) [anDivInvLang.Structure M] [M ⊨ anDivInvTheory] (u : Fin N → M),
        InUnitCubeM M u →
        (Formula.Realize ψc u ↔
          ∃ z : Fin m → M, InUnitCubeM M z ∧
            (∀ p ∈ c.1, MvPolynomial.aeval
              (fun idx ↦ evalAn M (W idx) (hW_an idx) (Fin.append u z)) p = 0) ∧
            (∀ q ∈ c.2, 0 < MvPolynomial.aeval
              (fun idx ↦ evalAn M (W idx) (hW_an idx) (Fin.append u z)) q)) := by
    intro c _
    let eqs_c : Fin c.1.length → (Fin (N + m) → ℝ) → ℝ :=
      fun i p ↦ MvPolynomial.aeval (fun idx ↦ W idx p) (c.1.get i)
    let pos_c : Fin c.2.length → (Fin (N + m) → ℝ) → ℝ :=
      fun i p ↦ MvPolynomial.aeval (fun idx ↦ W idx p) (c.2.get i)
    have heqs_c : ∀ i, AnalyticOnNhd ℝ (eqs_c i) (Real.unitCube (N + m)) :=
      fun i ↦ analyticOnNhd_aeval_mvPolynomial hW_an (c.1.get i)
    have hpos_c : ∀ i, AnalyticOnNhd ℝ (pos_c i) (Real.unitCube (N + m)) :=
      fun i ↦ analyticOnNhd_aeval_mvPolynomial hW_an (c.2.get i)
    obtain ⟨ψc, hψc_qf, hψc_iff⟩ := ih N c.1.length c.2.length eqs_c pos_c heqs_c hpos_c
    refine ⟨ψc, hψc_qf, fun M _ _ u hu ↦ (hψc_iff M u hu).trans ?_⟩
    refine exists_congr fun z ↦ and_congr_right fun hz ↦ ?_
    have huz : InUnitCubeM M (Fin.append u z) := inUnitCubeM_append.mpr ⟨hu, hz⟩
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨fun p hp ↦ ?_, fun q hq ↦ ?_⟩
      · obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hp
        rw [← evalAn_aeval_mvPolynomial hW_an (c.1.get i) M huz]
        exact h1 i
      · obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hq
        rw [← evalAn_aeval_mvPolynomial hW_an (c.2.get i) M huz]
        exact h2 i
    · rintro ⟨h1, h2⟩
      refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
      · rw [evalAn_aeval_mvPolynomial hW_an (c.1.get i) M huz]
        exact h1 _ (List.get_mem _ _)
      · rw [evalAn_aeval_mvPolynomial hW_an (c.2.get i) M huz]
        exact h2 _ (List.get_mem _ _)
  choose ψ_of hψ_of_qf hψ_of_iff using fun c : {x // x ∈ clauses} ↦ hclause_qf c.val c.property
  let ψ : anDivInvLang.Formula (Fin N) :=
    BoundedFormula.listSup (clauses.attach.map ψ_of)
  have hψ_qf : ψ.IsQF := isQF_listSup fun φ hφ ↦ by
    rcases List.mem_map.mp hφ with ⟨c, _, rfl⟩
    exact hψ_of_qf c
  refine ⟨ψ, hψ_qf, fun M _ _ u hu ↦ ?_⟩
  have _ : IsStrictOrderedRing M := anDivInvIsStrictOrderedRing M
  -- Evaluate linear component of W in M on (u, z)
  have hW_lin : ∀ (i : Fin (m + 1)) (z : Fin m → M), InUnitCubeM M z →
      evalAn M (W (eW (Sum.inl (Sum.inr (Sum.inr i)))))
        (hW_an (eW (Sum.inl (Sum.inr (Sum.inr i))))) (Fin.append u z) =
      ∑ j : Fin m, anConstHom M (aMat i j.castSucc) * (anConstHom M δ * z j) := by
    intro i z hz
    have huz : InUnitCubeM M (Fin.append u z) := inUnitCubeM_append.mpr ⟨hu, hz⟩
    let vars : Fin (N + m) → anDivInvLang.Term (Fin (N + m) ⊕ Fin 0) :=
      fun k ↦ Term.var (Sum.inl k)
    let linT : anDivInvLang.Term (Fin (N + m) ⊕ Fin 0) :=
      anLinComb (fun j : Fin m ↦ aMat i j.castSucc * δ)
        (fun j ↦ Term.var (Sum.inl (Fin.natAdd N j)))
    let φl : anDivInvLang.Formula (Fin (N + m)) :=
      anInCube vars ⟹
        (anAnalyticFun (W (eW (Sum.inl (Sum.inr (Sum.inr i)))))
          (hW_an (eW (Sum.inl (Sum.inr (Sum.inr i))))) vars =' linT)
    have hqf : φl.IsQF := BoundedFormula.IsQF.imp (isQF_anInCube vars) (isQF_equal _ _)
    have hR : ∀ y : Fin (N + m) → ℝ, Formula.Realize φl y := fun y ↦ by
      simp only [φl, Formula.Realize, BoundedFormula.realize_imp, realize_anInCube_real,
        BoundedFormula.realize_bdEqual, realize_anAnalyticFun_real, linT, realize_anLinComb_real,
        vars, Term.realize, Sum.elim_inl]
      intro hy
      rw [Set.indicator_of_mem hy, hW_eW]
      dsimp only [W_raw]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    have hM := realize_formula_of_realize_real_of_isQF hqf hR M (Fin.append u z)
    simp only [φl, Formula.Realize, BoundedFormula.realize_imp, anDivInv_realize_anInCube,
      BoundedFormula.realize_bdEqual, realize_anAnalyticFun_model, linT,
      realize_anLinComb_model, vars, Term.realize, Sum.elim_inl] at hM
    rw [hM huz]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Fin.append_right, map_mul]
    ring
  -- Transfer Weierstrass sign equivalence to M
  have hWeier_sign : ∀ (z : Fin m → M) (t : M),
      InUnitCubeM M z → -(anConstHom M δ) ≤ t → t ≤ anConstHom M δ →
      let v : Fin (m + 1) → M := fun i ↦
        anConstHom M ε⁻¹ *
          ((∑ j : Fin m, anConstHom M (aMat i j.castSucc) * (anConstHom M δ * z j)) +
            anConstHom M (aMat i (Fin.last m)) * t)
      InUnitCubeM M v →
      (∀ α, evalAn M (rescalePair w₀ 0 η ε (H_eq α)) (h_eq_res_an α)
          (Fin.append u v) = 0 ↔
        t ^ d_eq α + ∑ k : Fin (d_eq α),
          evalAn M (cEqRes α k) (hcEqRes_an α k) (Fin.append u z) * t ^ (k : ℕ) = 0) ∧
      (∀ β, 0 < evalAn M (rescalePair w₀ 0 η ε (H_pos β)) (h_pos_res_an β)
          (Fin.append u v) ↔
        if sgn_pos β then
          0 < t ^ d_pos β + ∑ k : Fin (d_pos β),
            evalAn M (cPosRes β k) (hcPosRes_an β k) (Fin.append u z) * t ^ (k : ℕ)
        else
          t ^ d_pos β + ∑ k : Fin (d_pos β),
            evalAn M (cPosRes β k) (hcPosRes_an β k) (Fin.append u z) * t ^ (k : ℕ) < 0) := by
    intro z t hz ht_lo ht_hi v hv
    let t' : M := anConstHom M δ⁻¹ * t
    have ht'_cube : -(1 : M) ≤ t' ∧ t' ≤ 1 := by
      have hinv_pos : (0 : M) < anConstHom M δ⁻¹ := anConstHom_pos M (inv_pos.mpr hδ)
      have hinv_mul : anConstHom M δ⁻¹ * anConstHom M δ = 1 := by
        rw [← map_mul, inv_mul_cancel₀ hδ.ne', map_one]
      constructor
      · simpa only [mul_neg, hinv_mul] using mul_le_mul_of_nonneg_left ht_lo hinv_pos.le
      · simpa only [hinv_mul] using mul_le_mul_of_nonneg_left ht_hi hinv_pos.le
    have ht_eq : anConstHom M δ * t' = t := by
      dsimp only [t']
      rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ hδ.ne', map_one, one_mul]
    let pM : Fin (N + m + 1) → M := Fin.snoc (Fin.append u z) t'
    have hpM_cube : InUnitCubeM M pM := fun idx ↦ by
      refine Fin.lastCases ?_ (fun idx' ↦ ?_) idx
      · simpa only [pM, Fin.snoc_last] using ht'_cube
      · simpa only [pM, Fin.snoc_castSucc] using (inUnitCubeM_append.mpr ⟨hu, hz⟩) idx'
    let varsAll : Fin (N + m + 1) → anDivInvLang.Term (Fin (N + m + 1) ⊕ Fin 0) :=
      fun idx ↦ Term.var (Sum.inl idx)
    let varsBase : Fin (N + m) → anDivInvLang.Term (Fin (N + m + 1) ⊕ Fin 0) :=
      fun idx ↦ Term.var (Sum.inl idx.castSucc)
    let varT' : anDivInvLang.Term (Fin (N + m + 1) ⊕ Fin 0) :=
      Term.var (Sum.inl (Fin.last (N + m)))
    let tTerm : anDivInvLang.Term (Fin (N + m + 1) ⊕ Fin 0) := anMul (anConst δ) varT'
    let vTerms : Fin (m + 1) → anDivInvLang.Term (Fin (N + m + 1) ⊕ Fin 0) := fun i ↦
      anMul (anConst ε⁻¹)
        (anAdd (anLinComb (fun j : Fin m ↦ aMat i j.castSucc * δ)
            (fun j ↦ Term.var (Sum.inl (Fin.natAdd N j).castSucc)))
          (anMul (anConst (aMat i (Fin.last m))) tTerm))
    let uvTerms : Fin (N + (m + 1)) → anDivInvLang.Term (Fin (N + m + 1) ⊕ Fin 0) :=
      Fin.append (fun i : Fin N ↦ Term.var (Sum.inl (Fin.castAdd m i).castSucc)) vTerms
    have hvarsBase_M : ∀ xs : Fin 0 → M,
        (fun idx ↦ (varsBase idx).realize (Sum.elim pM xs)) = Fin.append u z := fun _ ↦ by
      ext idx; simp [varsBase, pM]
    have htTerm_M : ∀ xs : Fin 0 → M, tTerm.realize (Sum.elim pM xs) = t := fun _ ↦ by
      simp only [tTerm, varT', anDivInv_realize_anMul, anDivInv_realize_anConst, Term.realize,
        Sum.elim_inl, pM, Fin.snoc_last]
      exact ht_eq
    have hvTerms_M : ∀ (xs : Fin 0 → M) (i : Fin (m + 1)),
        (vTerms i).realize (Sum.elim pM xs) = v i := fun xs i ↦ by
      simp only [vTerms, anDivInv_realize_anMul, anDivInv_realize_anConst, anDivInv_realize_anAdd,
        realize_anLinComb_model, htTerm_M xs, v]
      congr 1; congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [Term.realize, Sum.elim_inl, pM, Fin.snoc_castSucc, Fin.append_right, map_mul]
      ring
    have huvTerms_M : ∀ xs : Fin 0 → M,
        (fun idx ↦ (uvTerms idx).realize (Sum.elim pM xs)) = Fin.append u v := fun xs ↦ by
      ext idx
      refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) idx
      · simp [uvTerms, pM]
      · simp only [uvTerms, Fin.append_right]
        exact hvTerms_M xs j
    -- Real-valued helper for the point pR
    have hreal_pt : ∀ (pR : Fin (N + m + 1) → ℝ),
        pR ∈ Real.unitCube (N + m + 1) →
        let uR : Fin N → ℝ := fun i ↦ pR (Fin.castAdd m i).castSucc
        let zR : Fin m → ℝ := fun j ↦ pR (Fin.natAdd N j).castSucc
        let tR : ℝ := δ * pR (Fin.last (N + m))
        let baseR : Fin (N + m) → ℝ := fun idx ↦ pR idx.castSucc
        let pWeier : (Fin (N + m) → ℝ) × ℝ :=
          (Fin.append (fun i ↦ w₀ i + η * uR i) (fun j ↦ δ * zR j), tR)
        pWeier ∈ Metric.closedBall p₀ r₁_rad ∧
        (∀ xs : Fin 0 → ℝ, (fun i ↦ (vTerms i).realize (Sum.elim pR xs)) =
          fun i ↦ ε⁻¹ * A (Fin.snoc (fun j ↦ δ * zR j) tR) i) ∧
        (∀ xs : Fin 0 → ℝ, (fun idx ↦ (uvTerms idx).realize (Sum.elim pR xs)) =
          Fin.append uR (fun i ↦ ε⁻¹ * A (Fin.snoc (fun j ↦ δ * zR j) tR) i)) ∧
        (∀ xs : Fin 0 → ℝ,
          (fun idx ↦ (varsBase idx).realize (Sum.elim pR xs)) = baseR) := by
      intro pR hpR
      rw [Real.mem_unitCube_iff] at hpR
      have hmemW : (Fin.append (fun i ↦ w₀ i + η * pR (Fin.castAdd m i).castSucc)
          (fun j ↦ δ * pR (Fin.natAdd N j).castSucc), δ * pR (Fin.last (N + m))) ∈
          Metric.closedBall p₀ r₁_rad := by
        rw [← closedBall_prod_same]
        refine ⟨(mem_closedBall_pi_iff hr₁_rad.le).mpr fun idx ↦ ?_, ?_⟩
        · refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) idx
          · simp only [Fin.append_left]
            obtain ⟨h1, h2⟩ := hpR (Fin.castAdd m i).castSucc
            have hηr : η ≤ r₁_rad := min_le_left _ _
            exact ⟨by nlinarith, by nlinarith⟩
          · simp only [Fin.append_right, Pi.zero_apply]
            obtain ⟨h1, h2⟩ := hpR (Fin.natAdd N j).castSucc
            exact ⟨by nlinarith, by nlinarith⟩
        · rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]
          obtain ⟨h1, h2⟩ := hpR (Fin.last (N + m))
          rw [abs_le]
          exact ⟨by nlinarith, by nlinarith⟩
      have hvR : ∀ xs : Fin 0 → ℝ, (fun i ↦ (vTerms i).realize (Sum.elim pR xs)) =
          fun i ↦ ε⁻¹ * A (Fin.snoc (fun j ↦ δ * pR (Fin.natAdd N j).castSucc)
            (δ * pR (Fin.last (N + m)))) i := fun xs ↦ by
        ext i
        rw [hA_eq, Fin.sum_univ_castSucc]
        simp only [vTerms, tTerm, varT', realize_anMul_real, realize_anConst_real,
          realize_anAdd_real, realize_anLinComb_real, Term.realize, Sum.elim_inl,
          Fin.snoc_castSucc, Fin.snoc_last]
        congr 1; congr 1
        refine Finset.sum_congr rfl fun j _ ↦ by ring
      refine ⟨hmemW, hvR, fun xs ↦ ?_, fun _ ↦ rfl⟩
      ext idx
      refine Fin.addCases (fun i ↦ by simp [uvTerms]) (fun j ↦ ?_) idx
      simp only [uvTerms, Fin.append_right]
      exact congrFun (hvR xs) j
    constructor
    · intro α
      let polyT :=
        anMonicPoly (fun k ↦ anAnalyticFun (cEqRes α k) (hcEqRes_an α k) varsBase) tTerm
      let φeq : anDivInvLang.Formula (Fin (N + m + 1)) :=
        (anInCube varsAll ⊓ anInCube vTerms) ⟹
          ((anAnalyticFun (rescalePair w₀ 0 η ε (H_eq α)) (h_eq_res_an α) uvTerms ='
              anConst 0) ⇔
            (polyT =' anConst 0))
      have hqf : φeq.IsQF := BoundedFormula.IsQF.imp
        (BoundedFormula.IsQF.inf (isQF_anInCube _) (isQF_anInCube _))
        (isQF_iff (isQF_equal _ _) (isQF_equal _ _))
      have hR : ∀ pR : Fin (N + m + 1) → ℝ, Formula.Realize φeq pR := fun pR ↦ by
        simp only [φeq, Formula.Realize, BoundedFormula.realize_imp, BoundedFormula.realize_inf,
          realize_anInCube_real, BoundedFormula.realize_iff, BoundedFormula.realize_bdEqual,
          realize_anAnalyticFun_real, realize_anConst_real, polyT, realize_anMonicPoly_real]
        rintro ⟨hpR_in, hvR_in⟩
        have hpR_cube : pR ∈ Real.unitCube (N + m + 1) := by simpa [varsAll] using hpR_in
        obtain ⟨hmemW, hvR, huvR, hbaseR⟩ := hreal_pt pR hpR_cube
        rw [hvR] at hvR_in
        have hbase_cube : (fun idx : Fin (N + m) ↦ pR idx.castSucc) ∈ Real.unitCube (N + m) :=
          Real.mem_unitCube_iff.mpr fun idx ↦ (Real.mem_unitCube_iff.mp hpR_cube) idx.castSucc
        have huv_cube : Fin.append (fun i ↦ pR (Fin.castAdd m i).castSucc)
            (fun i ↦ ε⁻¹ * A (Fin.snoc (fun j ↦ δ * pR (Fin.natAdd N j).castSucc)
              (δ * pR (Fin.last (N + m)))) i) ∈ Real.unitCube (N + (m + 1)) := by
          rw [Real.mem_unitCube_iff]
          intro idx
          refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) idx
          · simpa only [Fin.append_left] using
              (Real.mem_unitCube_iff.mp hpR_cube) (Fin.castAdd m i).castSucc
          · simpa only [Fin.append_right] using (Real.mem_unitCube_iff.mp hvR_in) j
        rw [huvR, Set.indicator_of_mem huv_cube, hbaseR]
        simp only [Set.indicator_of_mem hbase_cube]
        have hrescale_eq : rescalePair w₀ 0 η ε (H_eq α)
            (Fin.append (fun i ↦ pR (Fin.castAdd m i).castSucc)
              (fun i ↦ ε⁻¹ * A (Fin.snoc (fun j ↦ δ * pR (Fin.natAdd N j).castSucc)
                (δ * pR (Fin.last (N + m)))) i)) =
            G_eq α (Fin.append (fun i ↦ w₀ i + η * pR (Fin.castAdd m i).castSucc)
              (fun j ↦ δ * pR (Fin.natAdd N j).castSucc), δ * pR (Fin.last (N + m))) := by
          simp only [rescalePair, G_eq, splitMap, Fin.append_left, Fin.append_right]
          congr 1
          exact Prod.ext rfl (funext fun i ↦ by
            dsimp only
            rw [Pi.zero_apply, zero_add, ← mul_assoc, mul_inv_cancel₀ hε.ne', one_mul])
        rw [hrescale_eq]
        obtain ⟨hu_ne, hfac⟩ := (hsub₁ hmemW).2.2.1 α
        rw [hfac, mul_eq_zero, or_iff_left hu_ne, TauCeti.Polynomial.eval_monicOfCoeff]
        have htR : ∀ xs : Fin 0 → ℝ, tTerm.realize (Sum.elim pR xs) =
            δ * pR (Fin.last (N + m)) := fun _ ↦ by simp [tTerm, varT']
        rw [htR]
      have hM := realize_formula_of_realize_real_of_isQF hqf hR M pM
      simp only [φeq, Formula.Realize, BoundedFormula.realize_imp, BoundedFormula.realize_inf,
        anDivInv_realize_anInCube, BoundedFormula.realize_iff, BoundedFormula.realize_bdEqual,
        realize_anAnalyticFun_model, anDivInv_realize_anConst_zero, polyT,
        realize_anMonicPoly_model, htTerm_M, hvarsBase_M, huvTerms_M, hvTerms_M, varsAll,
        Term.realize, Sum.elim_inl] at hM
      exact hM ⟨hpM_cube, hv⟩
    · intro β
      let polyT :=
        anMonicPoly (fun k ↦ anAnalyticFun (cPosRes β k) (hcPosRes_an β k) varsBase) tTerm
      let rhsF := if sgn_pos β then anLt (anConst 0) polyT else anLt polyT (anConst 0)
      let φpos : anDivInvLang.Formula (Fin (N + m + 1)) :=
        (anInCube varsAll ⊓ anInCube vTerms) ⟹
          (anLt (anConst 0)
            (anAnalyticFun (rescalePair w₀ 0 η ε (H_pos β)) (h_pos_res_an β) uvTerms) ⇔
            rhsF)
      have hqf : φpos.IsQF := BoundedFormula.IsQF.imp
        (BoundedFormula.IsQF.inf (isQF_anInCube _) (isQF_anInCube _))
        (isQF_iff (isQF_anLt _ _) (by dsimp only [rhsF]; split_ifs <;> exact isQF_anLt _ _))
      have hR : ∀ pR : Fin (N + m + 1) → ℝ, Formula.Realize φpos pR := fun pR ↦ by
        simp only [φpos, Formula.Realize, BoundedFormula.realize_imp, BoundedFormula.realize_inf,
          realize_anInCube_real, BoundedFormula.realize_iff, realize_anLt_real,
          realize_anAnalyticFun_real, realize_anConst_real]
        rintro ⟨hpR_in, hvR_in⟩
        have hpR_cube : pR ∈ Real.unitCube (N + m + 1) := by simpa [varsAll] using hpR_in
        obtain ⟨hmemW, hvR, huvR, _⟩ := hreal_pt pR hpR_cube
        rw [hvR] at hvR_in
        have hbase_cube : (fun idx : Fin (N + m) ↦ pR idx.castSucc) ∈ Real.unitCube (N + m) :=
          Real.mem_unitCube_iff.mpr fun idx ↦ (Real.mem_unitCube_iff.mp hpR_cube) idx.castSucc
        have huv_cube : Fin.append (fun i ↦ pR (Fin.castAdd m i).castSucc)
            (fun i ↦ ε⁻¹ * A (Fin.snoc (fun j ↦ δ * pR (Fin.natAdd N j).castSucc)
              (δ * pR (Fin.last (N + m)))) i) ∈ Real.unitCube (N + (m + 1)) := by
          rw [Real.mem_unitCube_iff]
          intro idx
          refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) idx
          · simpa only [Fin.append_left] using
              (Real.mem_unitCube_iff.mp hpR_cube) (Fin.castAdd m i).castSucc
          · simpa only [Fin.append_right] using (Real.mem_unitCube_iff.mp hvR_in) j
        rw [huvR, Set.indicator_of_mem huv_cube]
        have hrescale_eq : rescalePair w₀ 0 η ε (H_pos β)
            (Fin.append (fun i ↦ pR (Fin.castAdd m i).castSucc)
              (fun i ↦ ε⁻¹ * A (Fin.snoc (fun j ↦ δ * pR (Fin.natAdd N j).castSucc)
                (δ * pR (Fin.last (N + m)))) i)) =
            G_pos β (Fin.append (fun i ↦ w₀ i + η * pR (Fin.castAdd m i).castSucc)
              (fun j ↦ δ * pR (Fin.natAdd N j).castSucc), δ * pR (Fin.last (N + m))) := by
          simp only [rescalePair, G_pos, splitMap, Fin.append_left, Fin.append_right]
          congr 1
          exact Prod.ext rfl (funext fun i ↦ by
            dsimp only
            rw [Pi.zero_apply, zero_add, ← mul_assoc, mul_inv_cancel₀ hε.ne', one_mul])
        rw [hrescale_eq]
        obtain ⟨hu_sgn, hfac⟩ := (hsub₁ hmemW).2.2.2 β
        rw [hfac, TauCeti.Polynomial.eval_monicOfCoeff]
        have hpoly_val : ∀ xs : Fin 0 → ℝ, polyT.realize (Sum.elim pR xs) =
            (δ * pR (Fin.last (N + m))) ^ d_pos β +
              ∑ k : Fin (d_pos β),
                c_pos β k (Fin.append (fun i ↦ w₀ i + η * pR (Fin.castAdd m i).castSucc)
                  (fun j ↦ δ * pR (Fin.natAdd N j).castSucc)) *
                  (δ * pR (Fin.last (N + m))) ^ (k : ℕ) := fun xs ↦ by
          have hbaseR' : (fun idx ↦ (varsBase idx).realize (Sum.elim pR xs)) =
              fun idx ↦ pR idx.castSucc := rfl
          simp only [polyT, realize_anMonicPoly_real, realize_anAnalyticFun_real, hbaseR',
            Set.indicator_of_mem hbase_cube, cPosRes]
          have htR : tTerm.realize (Sum.elim pR xs) =
              δ * pR (Fin.last (N + m)) := by simp [tTerm, varT']
          rw [htR]
        dsimp only [rhsF]
        cases hs : sgn_pos β
        · simp only [hs, Bool.false_eq_true, ↓reduceIte, realize_anLt_real,
            realize_anConst_real, hpoly_val] at hu_sgn ⊢
          constructor <;> intro h <;> nlinarith
        · simp only [hs, ↓reduceIte, realize_anLt_real, realize_anConst_real,
            hpoly_val] at hu_sgn ⊢
          exact mul_pos_iff_of_pos_right hu_sgn
      have hM := realize_formula_of_realize_real_of_isQF hqf hR M pM
      simp only [φpos, Formula.Realize, BoundedFormula.realize_imp, BoundedFormula.realize_inf,
        anDivInv_realize_anInCube, BoundedFormula.realize_iff, anDivInv_realize_anLt,
        realize_anAnalyticFun_model, anDivInv_realize_anConst_zero, huvTerms_M, hvTerms_M,
        varsAll, Term.realize, Sum.elim_inl] at hM
      have hiff := hM ⟨hpM_cube, hv⟩
      dsimp only [rhsF] at hiff
      cases hs : sgn_pos β
      · simp only [hs, Bool.false_eq_true, ↓reduceIte, anDivInv_realize_anLt,
          anDivInv_realize_anConst_zero, polyT, realize_anMonicPoly_model,
          realize_anAnalyticFun_model, hvarsBase_M, htTerm_M] at hiff ⊢
        exact hiff
      · simp only [hs, ↓reduceIte, anDivInv_realize_anLt, anDivInv_realize_anConst_zero,
          polyT, realize_anMonicPoly_model, realize_anAnalyticFun_model, hvarsBase_M,
          htTerm_M] at hiff ⊢
        exact hiff
  -- Matrix inverse identity lifted to M
  have hab_M : ∀ i j : Fin (m + 1),
      ∑ k : Fin (m + 1), anConstHom M (aMat i k) * anConstHom M (bMat k j) =
        if i = j then 1 else 0 := fun i j ↦ by
    have hR : ∑ k : Fin (m + 1), aMat i k * bMat k j = if i = j then 1 else 0 := by
      have h := hA_eq (A.symm (Pi.single j 1)) i
      rw [A.apply_symm_apply, Pi.single_apply] at h
      simpa only [bMat] using h.symm
    have hM := congrArg (anConstHom M) hR
    simp only [map_sum, map_mul] at hM
    rw [hM]; split_ifs <;> simp
  -- Assemble the equivalence: ψ u ↔ ∃ c, ... ↔ ∃ z, RCF(u, z) ↔ ∃ v, H(u, v)
  have hψ_iff_RCF : Formula.Realize ψ u ↔
      ∃ z : Fin m → M, InUnitCubeM M z ∧
        Formula.Realize (translateOrderRingFormula (weierstrassRCFFormula m d_eq d_pos sgn_pos))
          (fun idx ↦ evalAn M (W idx) (hW_an idx) (Fin.append u z)) := by
    simp only [ψ, Formula.Realize, BoundedFormula.realize_listSup, List.mem_map,
      List.mem_attach, true_and, Subtype.exists]
    constructor
    · rintro ⟨_, ⟨c, hc, rfl⟩, hreal⟩
      obtain ⟨z, hz, h1, h2⟩ := (hψ_of_iff ⟨c, hc⟩ M u hu).mp hreal
      exact ⟨z, hz, (hclauses M _).mpr ⟨c, hc, h1, h2⟩⟩
    · rintro ⟨z, hz, hrcf⟩
      obtain ⟨c, hc, h1, h2⟩ := (hclauses M _).mp hrcf
      exact ⟨ψ_of ⟨c, hc⟩, ⟨c, hc, rfl⟩,
        (hψ_of_iff ⟨c, hc⟩ M u hu).mpr ⟨z, hz, h1, h2⟩⟩
  rw [hψ_iff_RCF]
  have hεM_pos : (0 : M) < anConstHom M ε := anConstHom_pos M hε
  have hεinv_mul : anConstHom M ε⁻¹ * anConstHom M ε = 1 := by
    rw [← map_mul, inv_mul_cancel₀ hε.ne', map_one]
  have hδinv_mul : anConstHom M δ⁻¹ * anConstHom M δ = 1 := by
    rw [← map_mul, inv_mul_cancel₀ hδ.ne', map_one]
  have hδmul_inv : anConstHom M δ * anConstHom M δ⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel₀ hδ.ne', map_one]
  have hdelta_eq : ∀ z : Fin m → M, InUnitCubeM M z →
      evalAn M (W (eW (Sum.inl (Sum.inl 0)))) (hW_an _) (Fin.append u z) =
        anConstHom M δ := fun z hz ↦ by
    have huz : InUnitCubeM M (Fin.append u z) := inUnitCubeM_append.mpr ⟨hu, hz⟩
    rw [evalAn_congr_of_eqOn _ (fun _ _ ↦ analyticAt_const)
      (fun _ _ ↦ by rw [hW_eW]) M huz]
    exact evalAn_const δ (fun _ _ ↦ analyticAt_const) M huz
  have heps_eq : ∀ z : Fin m → M, InUnitCubeM M z →
      evalAn M (W (eW (Sum.inl (Sum.inl 1)))) (hW_an _) (Fin.append u z) =
        anConstHom M ε := fun z hz ↦ by
    have huz : InUnitCubeM M (Fin.append u z) := inUnitCubeM_append.mpr ⟨hu, hz⟩
    rw [evalAn_congr_of_eqOn _ (fun _ _ ↦ analyticAt_const)
      (fun _ _ ↦ by rw [hW_eW]) M huz]
    exact evalAn_const ε (fun _ _ ↦ analyticAt_const) M huz
  have haLast_eq : ∀ (z : Fin m → M) (_ : InUnitCubeM M z) (i : Fin (m + 1)),
      evalAn M (W (eW (Sum.inl (Sum.inr (Sum.inl i))))) (hW_an _) (Fin.append u z) =
        anConstHom M (aMat i (Fin.last m)) := fun z hz i ↦ by
    have huz : InUnitCubeM M (Fin.append u z) := inUnitCubeM_append.mpr ⟨hu, hz⟩
    rw [evalAn_congr_of_eqOn _ (fun _ _ ↦ analyticAt_const)
      (fun _ _ ↦ by rw [hW_eW]) M huz]
    exact evalAn_const (aMat i (Fin.last m)) (fun _ _ ↦ analyticAt_const) M huz
  constructor
  · rintro ⟨z, hz, hrcf⟩
    rw [realize_translate_weierstrassRCFFormula] at hrcf
    have huz : InUnitCubeM M (Fin.append u z) := inUnitCubeM_append.mpr ⟨hu, hz⟩
    obtain ⟨t, ⟨ht_lo, ht_hi⟩, hA_box, hP_eq, hP_pos⟩ := hrcf
    rw [hdelta_eq z hz] at ht_lo ht_hi
    let v : Fin (m + 1) → M := fun i ↦
      anConstHom M ε⁻¹ *
        ((∑ j : Fin m, anConstHom M (aMat i j.castSucc) * (anConstHom M δ * z j)) +
          anConstHom M (aMat i (Fin.last m)) * t)
    have hv_cube : InUnitCubeM M v := fun i ↦ by
      obtain ⟨hlo, hhi⟩ := hA_box i
      rw [heps_eq z hz, hW_lin i z hz, haLast_eq z hz i] at hlo hhi
      have hinv_pos : (0 : M) < anConstHom M ε⁻¹ := anConstHom_pos M (inv_pos.mpr hε)
      constructor
      · simpa only [v, mul_neg, hεinv_mul] using mul_le_mul_of_nonneg_left hlo hinv_pos.le
      · simpa only [v, hεinv_mul] using mul_le_mul_of_nonneg_left hhi hinv_pos.le
    obtain ⟨hs_eq, hs_pos⟩ := hWeier_sign z t hz ht_lo ht_hi hv_cube
    refine ⟨v, hv_cube, fun α ↦ (hs_eq α).mpr ?_, fun β ↦ (hs_pos β).mpr ?_⟩
    · convert hP_eq α using 2
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      congr 1
      exact evalAn_congr_of_eqOn _ _ (fun _ _ ↦ by rw [hW_eW]) M huz
    · have hβ := hP_pos β
      have hcongr : ∀ k : Fin (d_pos β),
          evalAn M (W (Fintype.equivFin (WeierIdx m d_eq d_pos) (Sum.inr (Sum.inr ⟨β, k⟩))))
            (hW_an _) (Fin.append u z) =
            evalAn M (cPosRes β k) (hcPosRes_an β k) (Fin.append u z) := fun k ↦
        evalAn_congr_of_eqOn _ _ (fun _ _ ↦ by rw [hW_eW]) M huz
      cases hs : sgn_pos β <;>
        simp only [hs, Bool.false_eq_true, ↓reduceIte, hcongr] at hβ ⊢ <;> exact hβ
  · rintro ⟨v, hv_cube, hv_eq, hv_pos⟩
    let y' : Fin (m + 1) → M := fun k ↦
      ∑ i : Fin (m + 1), anConstHom M (bMat k i) * (anConstHom M ε * v i)
    have hy'_bound : ∀ k : Fin (m + 1),
        -(anConstHom M δ) ≤ y' k ∧ y' k ≤ anConstHom M δ := by
      intro k
      have habs : |y' k| ≤ anConstHom M δ := by
        calc |y' k|
            ≤ ∑ i : Fin (m + 1), |anConstHom M (bMat k i) * (anConstHom M ε * v i)| :=
              Finset.abs_sum_le_sum_abs _ _
          _ = ∑ i : Fin (m + 1), |anConstHom M (bMat k i)| * (anConstHom M ε * |v i|) := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [abs_mul, abs_mul, abs_of_pos hεM_pos]
          _ ≤ ∑ i : Fin (m + 1), |anConstHom M (bMat k i)| * anConstHom M ε := by
              refine Finset.sum_le_sum fun i _ ↦ ?_
              have hvi : |v i| ≤ 1 := abs_le.mpr (hv_cube i)
              have h1 : anConstHom M ε * |v i| ≤ anConstHom M ε := by
                simpa only [mul_one] using mul_le_mul_of_nonneg_left hvi hεM_pos.le
              exact mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
          _ = (∑ i : Fin (m + 1), anConstHom M |bMat k i|) * anConstHom M ε := by
              rw [← Finset.sum_mul]
              congr 1
              refine Finset.sum_congr rfl fun i _ ↦ (map_abs (anConstHom M) (bMat k i)).symm
          _ = anConstHom M ((∑ i : Fin (m + 1), |bMat k i|) * ε) := by
              rw [map_mul, map_sum]
          _ ≤ anConstHom M δ := anConstHom_mono M (hB_bound k)
      exact abs_le.mp habs
    let z : Fin m → M := fun j ↦ anConstHom M δ⁻¹ * y' j.castSucc
    let t : M := y' (Fin.last m)
    have hz_cube : InUnitCubeM M z := fun j ↦ by
      obtain ⟨hlo, hhi⟩ := hy'_bound j.castSucc
      have hinv_pos : (0 : M) < anConstHom M δ⁻¹ := anConstHom_pos M (inv_pos.mpr hδ)
      constructor
      · simpa only [z, mul_neg, hδinv_mul] using mul_le_mul_of_nonneg_left hlo hinv_pos.le
      · simpa only [z, hδinv_mul] using mul_le_mul_of_nonneg_left hhi hinv_pos.le
    have hAy' : ∀ i : Fin (m + 1),
        (∑ j : Fin m, anConstHom M (aMat i j.castSucc) * (anConstHom M δ * z j)) +
          anConstHom M (aMat i (Fin.last m)) * t = anConstHom M ε * v i := fun i ↦ by
      have hdz : ∀ j : Fin m, anConstHom M δ * z j = y' j.castSucc := fun j ↦ by
        dsimp only [z]
        rw [← mul_assoc, hδmul_inv, one_mul]
      simp_rw [hdz]
      have hsum : (∑ j : Fin m, anConstHom M (aMat i j.castSucc) * y' j.castSucc) +
          anConstHom M (aMat i (Fin.last m)) * t =
          ∑ k : Fin (m + 1), anConstHom M (aMat i k) * y' k :=
        (Fin.sum_univ_castSucc (fun k ↦ anConstHom M (aMat i k) * y' k)).symm
      rw [hsum]
      simp_rw [y', Finset.mul_sum]
      rw [Finset.sum_comm]
      have hterm : ∀ l : Fin (m + 1),
          ∑ k : Fin (m + 1), anConstHom M (aMat i k) *
            (anConstHom M (bMat k l) * (anConstHom M ε * v l)) =
          (if i = l then 1 else 0) * (anConstHom M ε * v l) := fun l ↦ by
        rw [← hab_M i l, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ ↦ by ring
      simp_rw [hterm]
      simp
    have hv_reconstruct : v = fun i ↦
        anConstHom M ε⁻¹ *
          ((∑ j : Fin m, anConstHom M (aMat i j.castSucc) * (anConstHom M δ * z j)) +
            anConstHom M (aMat i (Fin.last m)) * t) := by
      ext i
      rw [hAy' i, ← mul_assoc, hεinv_mul, one_mul]
    have huz : InUnitCubeM M (Fin.append u z) := inUnitCubeM_append.mpr ⟨hu, hz_cube⟩
    obtain ⟨ht_lo, ht_hi⟩ := hy'_bound (Fin.last m)
    obtain ⟨hs_eq, hs_pos⟩ := hWeier_sign z t hz_cube ht_lo ht_hi (hv_reconstruct ▸ hv_cube)
    refine ⟨z, hz_cube, ?_⟩
    rw [realize_translate_weierstrassRCFFormula]
    refine ⟨t, ⟨by rwa [hdelta_eq z hz_cube], by rwa [hdelta_eq z hz_cube]⟩,
      fun i ↦ ?_, fun α ↦ ?_, fun β ↦ ?_⟩
    · rw [heps_eq z hz_cube, hW_lin i z hz_cube, haLast_eq z hz_cube i, hAy' i]
      obtain ⟨hlo, hhi⟩ := hv_cube i
      constructor
      · simpa only [mul_neg, mul_one] using mul_le_mul_of_nonneg_left hlo hεM_pos.le
      · simpa only [mul_one] using mul_le_mul_of_nonneg_left hhi hεM_pos.le
    · have hα := (hs_eq α).mp (by simpa only [← hv_reconstruct] using hv_eq α)
      convert hα using 2
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      congr 1
      exact evalAn_congr_of_eqOn _ _ (fun _ _ ↦ by rw [hW_eW]) M huz
    · have hβ := (hs_pos β).mp (by simpa only [← hv_reconstruct] using hv_pos β)
      have hcongr : ∀ k : Fin (d_pos β),
          evalAn M (W (Fintype.equivFin (WeierIdx m d_eq d_pos) (Sum.inr (Sum.inr ⟨β, k⟩))))
            (hW_an _) (Fin.append u z) =
            evalAn M (cPosRes β k) (hcPosRes_an β k) (Fin.append u z) := fun k ↦
        evalAn_congr_of_eqOn _ _ (fun _ _ ↦ by rw [hW_eW]) M huz
      cases hs : sgn_pos β <;>
        simp only [hs, Bool.false_eq_true, ↓reduceIte, hcongr] at hβ ⊢ <;> exact hβ

end WeierstrassStep

end FirstOrder.Language
