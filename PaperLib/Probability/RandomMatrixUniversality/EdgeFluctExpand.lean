module

public import PaperLib.Probability.RandomMatrixUniversality.EdgeMinorRes

/-!
# Combinatorial Resolvent Expansion Tree and Capped Handshaking (`EdgeFluctExpand`)

* Section 1: Resolvent factor AST (`GueResFac`), well-formedness, continuity, syntactic
  independence, and degree-capped single-factor vertex expansion (`expandFactorOnVertex`).
* Section 2: State-level expansion over all `(lonely vertex, other factor)` pairs
  (`expandStatePairs`) with exact product telescoping, leaf-count bound, and leaf trichotomy.
* Section 3: Capped-degree own-vs-foreign handshaking theorem `handshaking_capped_bound`.
-/

open MeasureTheory ProbabilityTheory Matrix Complex TauCeti.Probability Filter
open PaperLib.Probability.RandomMatrixUniversality
open scoped BigOperators NNReal Matrix.Norms.L2Operator

namespace ProbabilityTheory

public section

noncomputable section

/-! ### Section 1: Resolvent Factor AST and Single-Factor Vertex Expansion -/

/-- One resolvent factor in the fluctuation-averaging expansion for a fixed owner vertex:
either unexpanded `(G_{ii}^{(V)})⁻¹`, or an expanded monomial
`± (∏ (a, b, U) ∈ off, G_{ab}^{(U)}) * (∏ (x, W) ∈ diagInv, (G_{xx}^{(W)})⁻¹)`. -/
inductive GueResFac (N : ℕ) where
  | unexp (V : Finset (Fin N))
  | exp (off : List (Fin N × Fin N × Finset (Fin N)))
        (diagInv : List (Fin N × Finset (Fin N)))
        (sgn : Bool)

/-- Off-diagonal degree of a `GueResFac`. -/
def GueResFac.deg {N : ℕ} : GueResFac N → ℕ
  | .unexp _ => 0
  | .exp off _ _ => off.length

@[simp] theorem GueResFac.deg_unexp {N : ℕ} (V : Finset (Fin N)) :
    (GueResFac.unexp V).deg = 0 := by rfl

@[simp] theorem GueResFac.deg_exp {N : ℕ} (off : List (Fin N × Fin N × Finset (Fin N)))
    (diagInv : List (Fin N × Finset (Fin N))) (sgn : Bool) :
    (GueResFac.exp off diagInv sgn).deg = off.length := by rfl

/-- Unfluctuated body of a `GueResFac` for owner vertex `i`. -/
def GueResFac.evalBody {N : ℕ} {c₁ c₂ c₃ ε C_B C_M C_v C_4 : ℝ}
    (E : EdgeEnsembleHyp N c₁ c₂ c₃ ε C_B C_M C_v C_4) (z : ℂ) (i : Fin N) :
    GueResFac N → (Fin N × Fin N → ℝ) → ℂ
  | .unexp V => fun g ↦ (gMinRes E g z V i i)⁻¹
  | .exp off diagInv sgn => fun g ↦
      (if sgn then (-1 : ℂ) else 1) *
        (off.map fun e ↦ gMinRes E g z e.2.2 e.1 e.2.1).prod *
        (diagInv.map fun d ↦ (gMinRes E g z d.2 d.1 d.1)⁻¹).prod

theorem GueResFac.evalBody_unexp {N : ℕ} {c₁ c₂ c₃ ε C_B C_M C_v C_4 : ℝ}
    (E : EdgeEnsembleHyp N c₁ c₂ c₃ ε C_B C_M C_v C_4) (z : ℂ) (i : Fin N)
    (V : Finset (Fin N)) (g : Fin N × Fin N → ℝ) :
    (GueResFac.unexp V).evalBody E z i g = (gMinRes E g z V i i)⁻¹ := by rfl

theorem GueResFac.evalBody_exp {N : ℕ} {c₁ c₂ c₃ ε C_B C_M C_v C_4 : ℝ}
    (E : EdgeEnsembleHyp N c₁ c₂ c₃ ε C_B C_M C_v C_4) (z : ℂ) (i : Fin N)
    (off : List (Fin N × Fin N × Finset (Fin N))) (diagInv : List (Fin N × Finset (Fin N)))
    (sgn : Bool) (g : Fin N × Fin N → ℝ) :
    (GueResFac.exp off diagInv sgn).evalBody E z i g =
      (if sgn then (-1 : ℂ) else 1) *
        (off.map fun e ↦ gMinRes E g z e.2.2 e.1 e.2.1).prod *
        (diagInv.map fun d ↦ (gMinRes E g z d.2 d.1 d.1)⁻¹).prod := by rfl

/-- Fluctuated (optionally conjugated) evaluation of a `GueResFac` for owner vertex `i`. -/
def GueResFac.eval {N : ℕ} {c₁ c₂ c₃ ε C_B C_M C_v C_4 : ℝ}
    (E : EdgeEnsembleHyp N c₁ c₂ c₃ ε C_B C_M C_v C_4) (z : ℂ) (i : Fin N)
    (conj : Bool) (F : GueResFac N) (g : Fin N × Fin N → ℝ) : ℂ :=
  if conj then star (rowFluct E i (F.evalBody E z i) g) else rowFluct E i (F.evalBody E z i) g

theorem GueResFac.eval_def {N : ℕ} {c₁ c₂ c₃ ε C_B C_M C_v C_4 : ℝ}
    (E : EdgeEnsembleHyp N c₁ c₂ c₃ ε C_B C_M C_v C_4) (z : ℂ) (i : Fin N)
    (conj : Bool) (F : GueResFac N) (g : Fin N × Fin N → ℝ) :
    F.eval E z i conj g =
      if conj then star (rowFluct E i (F.evalBody E z i) g)
      else rowFluct E i (F.evalBody E z i) g := by rfl

/-- Syntactic independence of a `GueResFac` from vertex `k`. -/
def GueResFac.indepOf {N : ℕ} (k : Fin N) : GueResFac N → Prop
  | .unexp V => k ∈ V
  | .exp off diagInv _ => (∀ e ∈ off, k ∈ e.2.2) ∧ (∀ d ∈ diagInv, k ∈ d.2)

@[simp] theorem GueResFac.indepOf_unexp {N : ℕ} (k : Fin N) (V : Finset (Fin N)) :
    (GueResFac.unexp V).indepOf k ↔ k ∈ V := by rfl

@[simp] theorem GueResFac.indepOf_exp {N : ℕ} (k : Fin N)
    (off : List (Fin N × Fin N × Finset (Fin N))) (diagInv : List (Fin N × Finset (Fin N)))
    (sgn : Bool) :
    (GueResFac.exp off diagInv sgn).indepOf k ↔
      (∀ e ∈ off, k ∈ e.2.2) ∧ (∀ d ∈ diagInv, k ∈ d.2) := by rfl

/-- Number of off-diagonal slots in a `GueResFac` incident to vertex `v`. -/
def GueResFac.incCount {N : ℕ} (v : Fin N) : GueResFac N → ℕ
  | .unexp _ => 0
  | .exp off _ _ => off.countP fun e ↦ decide (e.1 = v ∨ e.2.1 = v)

@[simp] theorem GueResFac.incCount_unexp {N : ℕ} (v : Fin N) (V : Finset (Fin N)) :
    (GueResFac.unexp V).incCount v = 0 := by rfl

@[simp] theorem GueResFac.incCount_exp {N : ℕ} (v : Fin N)
    (off : List (Fin N × Fin N × Finset (Fin N))) (diagInv : List (Fin N × Finset (Fin N)))
    (sgn : Bool) :
    (GueResFac.exp off diagInv sgn).incCount v =
      off.countP fun e ↦ decide (e.1 = v ∨ e.2.1 = v) := by rfl

/-- Well-formedness of a `GueResFac` with vertices in `S` and owner `i`. -/
def GueResFac.WellFormed {N : ℕ} (S : Finset (Fin N)) (i : Fin N) : GueResFac N → Prop
  | .unexp V => V ⊆ S ∧ i ∉ V
  | .exp off diagInv _ =>
      2 ≤ off.length ∧ diagInv.length = off.length + 1 ∧
      (∀ e ∈ off, e.1 ≠ e.2.1 ∧ e.1 ∈ S ∧ e.2.1 ∈ S ∧ e.2.2 ⊆ S ∧
        e.1 ∉ e.2.2 ∧ e.2.1 ∉ e.2.2) ∧
      (∀ d ∈ diagInv, d.1 ∈ S ∧ d.2 ⊆ S ∧ d.1 ∉ d.2) ∧
      2 ≤ off.countP (fun e ↦ decide (e.1 = i ∨ e.2.1 = i)) ∧
      ∀ v : Fin N, ((∃ e ∈ off, e.1 = v ∨ e.2.1 = v) ∨ (∃ d ∈ diagInv, d.1 = v)) →
        2 ≤ off.countP (fun e ↦ decide (e.1 = v ∨ e.2.1 = v))

theorem GueResFac.wellFormed_unexp_iff {N : ℕ} (S : Finset (Fin N)) (i : Fin N)
    (V : Finset (Fin N)) :
    (GueResFac.unexp V).WellFormed S i ↔ V ⊆ S ∧ i ∉ V := by rfl

theorem GueResFac.wellFormed_exp_iff {N : ℕ} (S : Finset (Fin N)) (i : Fin N)
    (off : List (Fin N × Fin N × Finset (Fin N))) (diagInv : List (Fin N × Finset (Fin N)))
    (sgn : Bool) :
    (GueResFac.exp off diagInv sgn).WellFormed S i ↔
      2 ≤ off.length ∧ diagInv.length = off.length + 1 ∧
      (∀ e ∈ off, e.1 ≠ e.2.1 ∧ e.1 ∈ S ∧ e.2.1 ∈ S ∧ e.2.2 ⊆ S ∧
        e.1 ∉ e.2.2 ∧ e.2.1 ∉ e.2.2) ∧
      (∀ d ∈ diagInv, d.1 ∈ S ∧ d.2 ⊆ S ∧ d.1 ∉ d.2) ∧
      2 ≤ off.countP (fun e ↦ decide (e.1 = i ∨ e.2.1 = i)) ∧
      ∀ v : Fin N, ((∃ e ∈ off, e.1 = v ∨ e.2.1 = v) ∨ (∃ d ∈ diagInv, d.1 = v)) →
        2 ≤ off.countP (fun e ↦ decide (e.1 = v ∨ e.2.1 = v)) := by rfl

/-- Syntactic `F.indepOf k` implies `IndepOfVertex k (F.eval E z i conj)`. -/
theorem indepOfVertex_eval_of_indepOf {N : ℕ} {c₁ c₂ c₃ ε C_B C_M C_v C_4 : ℝ}
    (E : EdgeEnsembleHyp N c₁ c₂ c₃ ε C_B C_M C_v C_4) (z : ℂ) (i k : Fin N)
    (conj : Bool) {F : GueResFac N} (hk : F.indepOf k) :
    IndepOfVertex k (F.eval E z i conj) := by
  have hbody : IndepOfVertex k (F.evalBody E z i) := by
    rw [indepOfVertex_def]
    cases F with
    | unexp V =>
      intro g g' heq
      dsimp only [GueResFac.evalBody]
      have hm := (indepOfVertex_def k _).mp (indepOfVertex_minorRes E z hk i i) g g' heq
      rw [hm]
    | exp off diagInv sgn =>
      intro g g' heq
      dsimp only [GueResFac.evalBody]
      have h1 : (off.map fun e ↦ gMinRes E g z e.2.2 e.1 e.2.1) =
          off.map fun e ↦ gMinRes E g' z e.2.2 e.1 e.2.1 :=
        List.map_congr_left fun e he ↦
          (indepOfVertex_def k _).mp (indepOfVertex_minorRes E z (hk.1 e he) e.1 e.2.1) g g' heq
      have h2 : (diagInv.map fun d ↦ (gMinRes E g z d.2 d.1 d.1)⁻¹) =
          diagInv.map fun d ↦ (gMinRes E g' z d.2 d.1 d.1)⁻¹ :=
        List.map_congr_left fun d hd ↦ congrArg Inv.inv
          ((indepOfVertex_def k _).mp (indepOfVertex_minorRes E z (hk.2 d hd) d.1 d.1) g g' heq)
      rw [h1, h2]
  have hfl := (indepOfVertex_def k _).mp (indepOfVertex_rowFluct_of E i k hbody)
  rw [indepOfVertex_def]
  intro g g' heq
  dsimp only [GueResFac.eval]
  split_ifs
  · exact congrArg star (hfl g g' heq)
  · exact hfl g g' heq

/-- Continuity of `GueResFac.evalBody` for a well-formed factor when `0 < z.im`. -/
theorem continuous_evalBody {N : ℕ} {c₁ c₂ c₃ ε C_B C_M C_v C_4 : ℝ}
    (E : EdgeEnsembleHyp N c₁ c₂ c₃ ε C_B C_M C_v C_4) {z : ℂ} (hz : 0 < z.im)
    {S : Finset (Fin N)} {i : Fin N} {F : GueResFac N} (hF : F.WellFormed S i) :
    Continuous (F.evalBody E z i) := by
  cases F with
  | unexp V => exact continuous_inv_minorRes E hz hF.2
  | exp off diagInv sgn =>
    dsimp only [GueResFac.evalBody]
    have hd := hF.2.2.2.1
    clear hF
    have h1 : Continuous (fun g ↦ (off.map fun e ↦ gMinRes E g z e.2.2 e.1 e.2.1).prod) := by
      induction off with
      | nil => exact continuous_const
      | cons e tl ih =>
        simp only [List.map_cons, List.prod_cons]
        exact (continuous_minorRes E hz.ne' e.2.2 e.1 e.2.1).mul ih
    have h2 : Continuous (fun g ↦ (diagInv.map fun d ↦ (gMinRes E g z d.2 d.1 d.1)⁻¹).prod) := by
      induction diagInv with
      | nil => exact continuous_const
      | cons d tl ih =>
        simp only [List.map_cons, List.prod_cons]
        exact (continuous_inv_minorRes E hz (hd d List.mem_cons_self).2.2).mul
          (ih fun d' hd' ↦ hd d' (List.mem_cons_of_mem _ hd'))
    exact (continuous_const.mul h1).mul h2

/-- Deterministic uniform bound on `‖F.evalBody E z i g‖` on `supportEvent E`. -/
theorem norm_evalBody_le_of_support {N : ℕ} {c₁ c₂ c₃ ε C_B C_M C_v C_4 : ℝ}
    (E : EdgeEnsembleHyp N c₁ c₂ c₃ ε C_B C_M C_v C_4) {z : ℂ} (hz : 0 < z.im)
    {S : Finset (Fin N)} {i : Fin N} {F : GueResFac N} (hF : F.WellFormed S i)
    {g : Fin N × Fin N → ℝ} (hg : g ∈ supportEvent E) :
    let M_det := 3 * (N : ℝ) + C_B + C_M
    let B_inv := M_det + ‖z‖ + M_det ^ 2 / z.im
    ‖F.evalBody E z i g‖ ≤ (z.im⁻¹) ^ F.deg * B_inv ^ (F.deg + 1) := by
  set M_det : ℝ := 3 * (N : ℝ) + C_B + C_M
  set B_inv : ℝ := M_det + ‖z‖ + M_det ^ 2 / z.im
  have hM_nn : 0 ≤ M_det := by
    have := E.hC_B; have := E.hC_M; positivity
  have hB_nn : 0 ≤ B_inv := by positivity
  have hop : ‖E.mat g‖ ≤ M_det := l2_opNorm_mat_le_det E hg
  have hinv_bd : ∀ (V : Finset (Fin N)) (x : Fin N), x ∉ V →
      ‖(gMinRes E g z V x x)⁻¹‖ ≤ B_inv := fun V x hx ↦
    norm_inv_minorRes_le_of_opNorm E hM_nn hop hz hx
  cases F with
  | unexp V =>
    simpa [GueResFac.evalBody, GueResFac.deg] using hinv_bd V i hF.2
  | exp off diagInv sgn =>
    dsimp only [GueResFac.evalBody, GueResFac.deg]
    have hsgn : ‖if sgn then (-1 : ℂ) else 1‖ = 1 := by cases sgn <;> simp
    rw [norm_mul, norm_mul, hsgn, one_mul]
    have hoff_bd : ‖(off.map fun e ↦ gMinRes E g z e.2.2 e.1 e.2.1).prod‖ ≤
        (z.im⁻¹) ^ off.length := by
      clear hF
      induction off with
      | nil => simp
      | cons e tl ih =>
        simp only [List.map_cons, List.prod_cons, List.length_cons, pow_succ', norm_mul]
        exact mul_le_mul (norm_minorRes_le_inv_im E g hz e.2.2 e.1 e.2.1) ih
          (norm_nonneg _) (by positivity)
    have hdiag_bd : ‖(diagInv.map fun d ↦ (gMinRes E g z d.2 d.1 d.1)⁻¹).prod‖ ≤
        B_inv ^ (off.length + 1) := by
      rw [← hF.2.1]
      have hd := hF.2.2.2.1
      clear hF hoff_bd
      induction diagInv with
      | nil => simp
      | cons d tl ih =>
        simp only [List.map_cons, List.prod_cons, List.length_cons, pow_succ', norm_mul]
        exact mul_le_mul (hinv_bd d.2 d.1 (hd d List.mem_cons_self).2.2)
          (ih fun d' hd' ↦ hd d' (List.mem_cons_of_mem _ hd'))
          (norm_nonneg _) hB_nn
    exact mul_le_mul hoff_bd hdiag_bd (norm_nonneg _) (by positivity)

/-- Linearity of `GueResFac.eval` over a finite list of well-formed factors whose bodies sum to
`F.evalBody`, on `supportEvent E`. -/
theorem eval_eq_sum_of_evalBody_eq_sum {N : ℕ} {c₁ c₂ c₃ ε C_B C_M C_v C_4 : ℝ}
    (E : EdgeEnsembleHyp N c₁ c₂ c₃ ε C_B C_M C_v C_4) {z : ℂ} (hz : 0 < z.im)
    {S : Finset (Fin N)} {i : Fin N} (conj : Bool) {F : GueResFac N} {L : List (GueResFac N)}
    (hL_wf : ∀ F' ∈ L, F'.WellFormed S i)
    (hsum : ∀ g, F.evalBody E z i g = (L.map fun F' ↦ F'.evalBody E z i g).sum)
    {g : Fin N × Fin N → ℝ} (hg : g ∈ supportEvent E) :
    F.eval E z i conj g = (L.map fun F' ↦ F'.eval E z i conj g).sum := by
  let _ := E.hν_prob
  let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin N × Fin N ↦ ℝ) (· ∈ vertexCoords i)
  let P₁ := Measure.pi fun p : {p // p ∈ vertexCoords i} ↦ E.ν p.val
  have hslice := ae_supportEvent_slice E i hg
  have hint : ∀ F' ∈ L, Integrable (fun g₁ ↦ F'.evalBody E z i (e.symm (g₁, (e g).2))) P₁ := by
    intro F' hF'
    have hwf := hL_wf F' hF'
    let M_det : ℝ := 3 * (N : ℝ) + C_B + C_M
    let B_inv : ℝ := M_det + ‖z‖ + M_det ^ 2 / z.im
    exact Integrable.of_bound
      ((continuous_evalBody E hz hwf).stronglyMeasurable.comp_measurable
        (e.symm.measurable.comp (measurable_id.prodMk measurable_const))).aestronglyMeasurable
      ((z.im⁻¹) ^ F'.deg * B_inv ^ (F'.deg + 1))
      (hslice.mono fun g₁ hg₁ ↦ norm_evalBody_le_of_support E hz hwf hg₁)
  have hfl_sum : rowFluct E i (F.evalBody E z i) g =
      (L.map fun F' ↦ rowFluct E i (F'.evalBody E z i) g).sum := by
    rw [rowFluct_def, hsum g, rowCondExp_def]
    have hfun : (fun g₁ : {p // p ∈ vertexCoords i} → ℝ ↦
        F.evalBody E z i (e.symm (g₁, (e g).2))) =
        fun g₁ ↦ (L.map fun F' ↦ F'.evalBody E z i (e.symm (g₁, (e g).2))).sum :=
      funext fun g₁ ↦ hsum _
    have hce_sum : ∀ M : List (GueResFac N),
        (∀ F' ∈ M, Integrable (fun g₁ ↦ F'.evalBody E z i (e.symm (g₁, (e g).2))) P₁) →
        Integrable (fun g₁ ↦ (M.map fun F' ↦ F'.evalBody E z i (e.symm (g₁, (e g).2))).sum) P₁ ∧
        ∫ g₁, (M.map fun F' ↦ F'.evalBody E z i (e.symm (g₁, (e g).2))).sum ∂P₁ =
          (M.map fun F' ↦ rowCondExp E i (F'.evalBody E z i) g).sum := by
      intro M
      induction M with
      | nil => intro _; simp
      | cons a tl ih =>
        intro hM
        have ha := hM a List.mem_cons_self
        obtain ⟨htl_i, htl_eq⟩ := ih fun F' hF' ↦ hM F' (List.mem_cons_of_mem _ hF')
        simp only [List.map_cons, List.sum_cons]
        refine ⟨ha.add htl_i, ?_⟩
        rw [integral_add ha htl_i, htl_eq, rowCondExp_def]
    have hce := (hce_sum L hint).2
    have hce' : ∫ g₁, F.evalBody E z i (e.symm (g₁, (e g).2)) ∂P₁ =
        (L.map fun F' ↦ rowCondExp E i (F'.evalBody E z i) g).sum := by
      rw [hfun]; exact hce
    change (L.map fun F' ↦ F'.evalBody E z i g).sum -
        ∫ g₁, F.evalBody E z i (e.symm (g₁, (e g).2)) ∂P₁ = _
    rw [hce']
    clear hsum hce hce' hint hL_wf hfun
    induction L with
    | nil => simp
    | cons a tl ih =>
      simp only [List.map_cons, List.sum_cons]
      rw [rowFluct_def, ← ih]; ring
  dsimp only [GueResFac.eval]
  split_ifs
  · rw [hfl_sum]
    clear hfl_sum hsum hL_wf hint
    induction L with
    | nil => simp
    | cons a tl ih => simp [ih]
  · exact hfl_sum

/-- Helper: expand `diagInv` entries of an `exp` factor wrt vertex `k` (stopping on split). -/
def expandDiagList {N : ℕ} (k : Fin N) (off : List (Fin N × Fin N × Finset (Fin N)))
    (pre : List (Fin N × Finset (Fin N))) :
    List (Fin N × Finset (Fin N)) → Bool → List (GueResFac N)
  | [], sgn => [.exp off pre sgn]
  | (x, W) :: rest, sgn =>
      if k ∈ W then expandDiagList k off (pre ++ [(x, W)]) rest sgn
      else
        .exp ((x, k, W) :: (k, x, W) :: off)
            (pre ++ [(x, W), (x, insert k W), (k, W)] ++ rest) (!sgn) ::
          expandDiagList k off (pre ++ [(x, insert k W)]) rest sgn

/-- Helper: expand `off` entries of an `exp` factor wrt vertex `k`, then `diagInv`. -/
def expandOffList {N : ℕ} (k : Fin N) (pre : List (Fin N × Fin N × Finset (Fin N))) :
    List (Fin N × Fin N × Finset (Fin N)) → List (Fin N × Finset (Fin N)) → Bool →
      List (GueResFac N)
  | [], diagInv, sgn => expandDiagList k pre [] diagInv sgn
  | (a, b, U) :: rest, diagInv, sgn =>
      if k ∈ U then expandOffList k (pre ++ [(a, b, U)]) rest diagInv sgn
      else
        .exp (pre ++ [(a, k, U), (k, b, U)] ++ rest) ((k, U) :: diagInv) sgn ::
          expandOffList k (pre ++ [(a, b, insert k U)]) rest diagInv sgn

/-- Expand a single `GueResFac` wrt vertex `k` unless degree cap `D_cap` is reached or `k` already
appears explicitly in the factor. -/
def expandFactorOnVertex {N : ℕ} (D_cap curDeg : ℕ) (i k : Fin N) :
    GueResFac N → List (GueResFac N)
  | F =>
      if D_cap ≤ curDeg then [F]
      else match F with
        | .unexp V =>
            if k ∈ V ∨ k = i then [.unexp V]
            else [.unexp (insert k V),
              .exp [(i, k, V), (k, i, V)] [(i, V), (i, insert k V), (k, V)] true]
        | .exp off diagInv sgn =>
            if (off.any fun e ↦ decide (e.1 = k ∨ e.2.1 = k)) ||
                (diagInv.any fun d ↦ decide (d.1 = k)) then
              [.exp off diagInv sgn]
            else expandOffList k [] off diagInv sgn

private theorem expandDiagList_spec {N : ℕ} {c₁ c₂ c₃ ε C_B C_M C_v C_4 : ℝ}
    (E : EdgeEnsembleHyp N c₁ c₂ c₃ ε C_B C_M C_v C_4) {z : ℂ} (hz : 0 < z.im)
    {S : Finset (Fin N)} {i k : Fin N} (hkS : k ∈ S)
    (off : List (Fin N × Fin N × Finset (Fin N))) (hoff_k : ∀ e ∈ off, k ∈ e.2.2)
    (pre rest : List (Fin N × Finset (Fin N))) (hpre_k : ∀ d ∈ pre, k ∈ d.2)
    (hk_ne : ∀ d ∈ pre ++ rest, d.1 ≠ k) (sgn : Bool)
    (hwf : (GueResFac.exp off (pre ++ rest) sgn).WellFormed S i) :
    (expandDiagList k off pre rest sgn).length ≤ rest.length + 1 ∧
    (∀ g, (GueResFac.exp off (pre ++ rest) sgn).evalBody E z i g =
      ((expandDiagList k off pre rest sgn).map fun F' ↦ F'.evalBody E z i g).sum) ∧
    ∀ F' ∈ expandDiagList k off pre rest sgn,
      F'.WellFormed S i ∧
      off.length ≤ F'.deg ∧ F'.deg ≤ off.length + 2 ∧
      (∀ v, (GueResFac.exp off (pre ++ rest) sgn).incCount v ≤ F'.incCount v) ∧
      (∀ w, (GueResFac.exp off (pre ++ rest) sgn).indepOf w → F'.indepOf w) ∧
      (F'.indepOf k ∨ 2 ≤ F'.incCount k) := by
  induction rest generalizing pre with
  | nil =>
    rw [List.append_nil] at hwf ⊢
    simp only [expandDiagList, List.length_nil, zero_add, List.length_singleton, le_refl,
      List.map_singleton, List.sum_singleton, List.mem_singleton, true_and]
    refine ⟨fun _ ↦ trivial, ?_⟩
    rintro F' rfl
    exact ⟨hwf, le_rfl, Nat.le_add_right _ _, fun _ ↦ le_rfl, fun _ h ↦ h,
      Or.inl ⟨hoff_k, hpre_k⟩⟩
  | cons d rest ih =>
    rcases d with ⟨x, W⟩
    have hxk : x ≠ k := hk_ne (x, W) (List.mem_append_right _ List.mem_cons_self)
    have hpre_rest : pre ++ (x, W) :: rest = (pre ++ [(x, W)]) ++ rest := by simp
    dsimp only [expandDiagList]
    by_cases hkW : k ∈ W
    · rw [ite_eq_left hkW]
      have hpre_k' : ∀ d ∈ pre ++ [(x, W)], k ∈ d.2 := fun d hd ↦ by
        rcases List.mem_append.mp hd with h | h
        · exact hpre_k d h
        · rw [List.mem_singleton.mp h]; exact hkW
      have hk_ne' : ∀ d ∈ (pre ++ [(x, W)]) ++ rest, d.1 ≠ k := by rwa [← hpre_rest]
      have hwf' : (GueResFac.exp off ((pre ++ [(x, W)]) ++ rest) sgn).WellFormed S i := by
        rwa [← hpre_rest]
      obtain ⟨hlen, hsum, hall⟩ := ih (pre ++ [(x, W)]) hpre_k' hk_ne' hwf'
      refine ⟨hlen.trans (by simp), fun g ↦ by rw [hpre_rest]; exact hsum g, fun F' hF' ↦ ?_⟩
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hall F' hF'
      exact ⟨h1, h2, h3, fun v ↦ h4 v, fun w hw ↦ h5 w (by rwa [← hpre_rest]), h6⟩
    · rw [ite_eq_right hkW]
      have hpre_k' : ∀ d ∈ pre ++ [(x, insert k W)], k ∈ d.2 := fun d hd ↦ by
        rcases List.mem_append.mp hd with h | h
        · exact hpre_k d h
        · rw [List.mem_singleton.mp h]; exact Finset.mem_insert_self k W
      have hk_ne' : ∀ d ∈ (pre ++ [(x, insert k W)]) ++ rest, d.1 ≠ k := fun d hd ↦ by
        simp only [List.mem_append, List.mem_singleton] at hd
        rcases hd with (h | h) | h
        · exact hk_ne d (List.mem_append_left _ h)
        · rw [h]; exact hxk
        · exact hk_ne d (List.mem_append_right _ (List.mem_cons_of_mem _ h))
      have hd_in : (x, W) ∈ pre ++ (x, W) :: rest := List.mem_append_right _ List.mem_cons_self
      have hx_wf := hwf.2.2.2.1 (x, W) hd_in
      have hx_not_ins : x ∉ insert k W := fun h ↦
        (Finset.mem_insert.mp h).elim hxk hx_wf.2.2
      have hwf_cont :
          (GueResFac.exp off ((pre ++ [(x, insert k W)]) ++ rest) sgn).WellFormed S i := by
        refine ⟨hwf.1, by simpa using hwf.2.1, hwf.2.2.1, fun d hd ↦ ?_, hwf.2.2.2.2.1,
          fun v hv ↦ hwf.2.2.2.2.2 v ?_⟩
        · simp only [List.mem_append, List.mem_singleton] at hd
          rcases hd with (h | h) | h
          · exact hwf.2.2.2.1 d (List.mem_append_left _ h)
          · rw [h]; exact ⟨hx_wf.1, Finset.insert_subset_iff.mpr ⟨hkS, hx_wf.2.1⟩, hx_not_ins⟩
          · exact hwf.2.2.2.1 d (List.mem_append_right _ (List.mem_cons_of_mem _ h))
        · rcases hv with h | ⟨d, hd, rfl⟩
          · exact Or.inl h
          · simp only [List.mem_append, List.mem_singleton] at hd
            rcases hd with (h | h) | h
            · exact Or.inr ⟨d, List.mem_append_left _ h, rfl⟩
            · exact Or.inr ⟨(x, W), hd_in, by rw [h]⟩
            · exact Or.inr ⟨d, List.mem_append_right _ (List.mem_cons_of_mem _ h), rfl⟩
      obtain ⟨hlen, hsum, hall⟩ := ih (pre ++ [(x, insert k W)]) hpre_k' hk_ne' hwf_cont
      refine ⟨by simp; omega, fun g ↦ ?_, fun F' hF' ↦ ?_⟩
      · simp only [List.map_cons, List.sum_cons, ← hsum g]
        dsimp only [GueResFac.evalBody]
        simp only [List.map_append, List.map_cons, List.map_nil, List.prod_append, List.prod_cons,
          List.prod_nil, mul_one]
        have hinv := inv_minorRes_sub_insert_eq E g hz hkW hx_not_ins
        have hsgn : (if !sgn then (-1 : ℂ) else 1) = -(if sgn then (-1 : ℂ) else 1) := by
          cases sgn <;> simp
        rw [hsgn]
        have hsub_eq : (gMinRes E g z W x x)⁻¹ = (gMinRes E g z (insert k W) x x)⁻¹ +
            (-(gMinRes E g z W x k * gMinRes E g z W k x * (gMinRes E g z W x x)⁻¹ *
              (gMinRes E g z (insert k W) x x)⁻¹ * (gMinRes E g z W k k)⁻¹)) := by
          linear_combination hinv
        conv_lhs => rw [hsub_eq]
        ring
      · rcases List.mem_cons.mp hF' with rfl | hmem
        · refine ⟨?_, by simp; omega, by simp, fun v ↦ ?_, fun w hw ↦ ?_, Or.inr ?_⟩
          · refine ⟨by have := hwf.1; simp at this ⊢,
              by have := hwf.2.1; simp at this ⊢; omega,
              fun e he ↦ ?_, fun d hd ↦ ?_, ?_, fun v hv ↦ ?_⟩
            · rcases List.mem_cons.mp he with rfl | he
              · exact ⟨hxk, hx_wf.1, hkS, hx_wf.2.1, hx_wf.2.2, hkW⟩
              · rcases List.mem_cons.mp he with rfl | he
                · exact ⟨hxk.symm, hkS, hx_wf.1, hx_wf.2.1, hkW, hx_wf.2.2⟩
                · exact hwf.2.2.1 e he
            · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hd
              rcases hd with (h | h | h | h) | h
              · exact hwf.2.2.2.1 d (List.mem_append_left _ h)
              · rw [h]; exact hx_wf
              · rw [h]; exact ⟨hx_wf.1, Finset.insert_subset_iff.mpr ⟨hkS, hx_wf.2.1⟩, hx_not_ins⟩
              · rw [h]; exact ⟨hkS, hx_wf.2.1, hkW⟩
              · exact hwf.2.2.2.1 d (List.mem_append_right _ (List.mem_cons_of_mem _ h))
            · simp only [List.countP_cons]; have := hwf.2.2.2.2.1; omega
            · by_cases hvk : v = k
              · subst hvk; simp
              · simp only [List.countP_cons]
                have hbase : 2 ≤ off.countP (fun e ↦ decide (e.1 = v ∨ e.2.1 = v)) := by
                  refine hwf.2.2.2.2.2 v ?_
                  rcases hv with ⟨e, he, hve⟩ | ⟨d, hd, rfl⟩
                  · rcases List.mem_cons.mp he with rfl | he
                    · rcases hve with h | h
                      · exact Or.inr ⟨(x, W), hd_in, h⟩
                      · exact absurd h.symm hvk
                    · rcases List.mem_cons.mp he with rfl | he
                      · rcases hve with h | h
                        · exact absurd h.symm hvk
                        · exact Or.inr ⟨(x, W), hd_in, h⟩
                      · exact Or.inl ⟨e, he, hve⟩
                  · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hd
                    rcases hd with (h | h | h | h) | h
                    · exact Or.inr ⟨d, List.mem_append_left _ h, rfl⟩
                    · exact Or.inr ⟨(x, W), hd_in, by rw [h]⟩
                    · exact Or.inr ⟨(x, W), hd_in, by rw [h]⟩
                    · exact absurd (by rw [h]) hvk
                    · exact Or.inr ⟨d, List.mem_append_right _ (List.mem_cons_of_mem _ h), rfl⟩
                omega
          · simp only [GueResFac.incCount, List.countP_cons]; omega
          · refine ⟨fun e he ↦ ?_, fun d hd ↦ ?_⟩
            · rcases List.mem_cons.mp he with rfl | he
              · exact hw.2 (x, W) hd_in
              · rcases List.mem_cons.mp he with rfl | he
                · exact hw.2 (x, W) hd_in
                · exact hw.1 e he
            · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hd
              rcases hd with (h | h | h | h) | h
              · exact hw.2 d (List.mem_append_left _ h)
              · rw [h]; exact hw.2 (x, W) hd_in
              · rw [h]; exact Finset.mem_insert_of_mem (hw.2 (x, W) hd_in)
              · rw [h]; exact hw.2 (x, W) hd_in
              · exact hw.2 d (List.mem_append_right _ (List.mem_cons_of_mem _ h))
          · simp [GueResFac.incCount]
        · obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hall F' hmem
          refine ⟨h1, h2, h3, fun v ↦ h4 v, fun w hw ↦ h5 w ⟨hw.1, fun d hd ↦ ?_⟩, h6⟩
          simp only [List.mem_append, List.mem_singleton] at hd
          rcases hd with (h | h) | h
          · exact hw.2 d (List.mem_append_left _ h)
          · rw [h]; exact Finset.mem_insert_of_mem (hw.2 (x, W) hd_in)
          · exact hw.2 d (List.mem_append_right _ (List.mem_cons_of_mem _ h))

private theorem expandOffList_spec {N : ℕ} {c₁ c₂ c₃ ε C_B C_M C_v C_4 : ℝ}
    (E : EdgeEnsembleHyp N c₁ c₂ c₃ ε C_B C_M C_v C_4) {z : ℂ} (hz : 0 < z.im)
    {S : Finset (Fin N)} {i k : Fin N} (hkS : k ∈ S)
    (pre rest : List (Fin N × Fin N × Finset (Fin N))) (hpre_k : ∀ e ∈ pre, k ∈ e.2.2)
    (hk_off : ∀ e ∈ pre ++ rest, e.1 ≠ k ∧ e.2.1 ≠ k)
    (diagInv : List (Fin N × Finset (Fin N))) (hk_diag : ∀ d ∈ diagInv, d.1 ≠ k) (sgn : Bool)
    (hwf : (GueResFac.exp (pre ++ rest) diagInv sgn).WellFormed S i) :
    (expandOffList k pre rest diagInv sgn).length ≤ rest.length + diagInv.length + 1 ∧
    (∀ g, (GueResFac.exp (pre ++ rest) diagInv sgn).evalBody E z i g =
      ((expandOffList k pre rest diagInv sgn).map fun F' ↦ F'.evalBody E z i g).sum) ∧
    ∀ F' ∈ expandOffList k pre rest diagInv sgn,
      F'.WellFormed S i ∧
      (pre ++ rest).length ≤ F'.deg ∧ F'.deg ≤ (pre ++ rest).length + 2 ∧
      (∀ v, (GueResFac.exp (pre ++ rest) diagInv sgn).incCount v ≤ F'.incCount v) ∧
      (∀ w, (GueResFac.exp (pre ++ rest) diagInv sgn).indepOf w → F'.indepOf w) ∧
      (F'.indepOf k ∨ 2 ≤ F'.incCount k) := by
  induction rest generalizing pre with
  | nil =>
    rw [List.append_nil] at hwf ⊢
    simp only [expandOffList, List.length_nil, zero_add]
    exact expandDiagList_spec E hz hkS pre hpre_k [] diagInv
      (fun _ h ↦ absurd h List.not_mem_nil) hk_diag sgn hwf
  | cons e rest ih =>
    rcases e with ⟨a, b, U⟩
    have he_in : (a, b, U) ∈ pre ++ (a, b, U) :: rest := List.mem_append_right _ List.mem_cons_self
    have hak : a ≠ k := (hk_off (a, b, U) he_in).1
    have hbk : b ≠ k := (hk_off (a, b, U) he_in).2
    have hpre_rest : pre ++ (a, b, U) :: rest = (pre ++ [(a, b, U)]) ++ rest := by simp
    dsimp only [expandOffList]
    by_cases hkU : k ∈ U
    · rw [ite_eq_left hkU]
      have hpre_k' : ∀ e ∈ pre ++ [(a, b, U)], k ∈ e.2.2 := fun e he ↦ by
        rcases List.mem_append.mp he with h | h
        · exact hpre_k e h
        · rw [List.mem_singleton.mp h]; exact hkU
      have hk_off' : ∀ e ∈ (pre ++ [(a, b, U)]) ++ rest, e.1 ≠ k ∧ e.2.1 ≠ k := by
        rwa [← hpre_rest]
      have hwf' : (GueResFac.exp ((pre ++ [(a, b, U)]) ++ rest) diagInv sgn).WellFormed S i := by
        rwa [← hpre_rest]
      obtain ⟨hlen, hsum, hall⟩ := ih (pre ++ [(a, b, U)]) hpre_k' hk_off' hwf'
      refine ⟨hlen.trans (by simp), fun g ↦ by rw [hpre_rest]; exact hsum g, fun F' hF' ↦ ?_⟩
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hall F' hF'
      rw [hpre_rest]
      exact ⟨h1, h2, h3, fun v ↦ h4 v, fun w hw ↦ h5 w hw, h6⟩
    · rw [ite_eq_right hkU]
      have he_wf := hwf.2.2.1 (a, b, U) he_in
      have ha_ni : a ∉ insert k U := fun h ↦ (Finset.mem_insert.mp h).elim hak he_wf.2.2.2.2.1
      have hb_ni : b ∉ insert k U := fun h ↦ (Finset.mem_insert.mp h).elim hbk he_wf.2.2.2.2.2
      have hpre_k' : ∀ e ∈ pre ++ [(a, b, insert k U)], k ∈ e.2.2 := fun e he ↦ by
        rcases List.mem_append.mp he with h | h
        · exact hpre_k e h
        · rw [List.mem_singleton.mp h]; exact Finset.mem_insert_self k U
      have hk_off' : ∀ e ∈ (pre ++ [(a, b, insert k U)]) ++ rest, e.1 ≠ k ∧ e.2.1 ≠ k :=
        fun e he ↦ by
          simp only [List.mem_append, List.mem_singleton] at he
          rcases he with (h | h) | h
          · exact hk_off e (List.mem_append_left _ h)
          · rw [h]; exact ⟨hak, hbk⟩
          · exact hk_off e (List.mem_append_right _ (List.mem_cons_of_mem _ h))
      have hcount_cont (v : Fin N) :
          ((pre ++ [(a, b, insert k U)]) ++ rest).countP (fun e ↦ decide (e.1 = v ∨ e.2.1 = v)) =
          (pre ++ (a, b, U) :: rest).countP (fun e ↦ decide (e.1 = v ∨ e.2.1 = v)) := by
        simp [List.countP_append, List.countP_cons]
      have hwf_cont :
          (GueResFac.exp ((pre ++ [(a, b, insert k U)]) ++ rest) diagInv sgn).WellFormed S i := by
        refine ⟨by simpa using hwf.1, by simpa using hwf.2.1, fun e he ↦ ?_, hwf.2.2.2.1,
          by rw [hcount_cont]; exact hwf.2.2.2.2.1, fun v hv ↦ ?_⟩
        · simp only [List.mem_append, List.mem_singleton] at he
          rcases he with (h | h) | h
          · exact hwf.2.2.1 e (List.mem_append_left _ h)
          · rw [h]; exact ⟨he_wf.1, he_wf.2.1, he_wf.2.2.1,
              Finset.insert_subset_iff.mpr ⟨hkS, he_wf.2.2.2.1⟩, ha_ni, hb_ni⟩
          · exact hwf.2.2.1 e (List.mem_append_right _ (List.mem_cons_of_mem _ h))
        · rw [hcount_cont]; refine hwf.2.2.2.2.2 v ?_
          rcases hv with ⟨e, he, hve⟩ | h
          · simp only [List.mem_append, List.mem_singleton] at he
            rcases he with (h | h) | h
            · exact Or.inl ⟨e, List.mem_append_left _ h, hve⟩
            · exact Or.inl ⟨(a, b, U), he_in, by rw [h] at hve; exact hve⟩
            · exact Or.inl ⟨e, List.mem_append_right _ (List.mem_cons_of_mem _ h), hve⟩
          · exact Or.inr h
      obtain ⟨hlen, hsum, hall⟩ := ih (pre ++ [(a, b, insert k U)]) hpre_k' hk_off' hwf_cont
      refine ⟨by simp; omega, fun g ↦ ?_, fun F' hF' ↦ ?_⟩
      · simp only [List.map_cons, List.sum_cons, ← hsum g]
        dsimp only [GueResFac.evalBody]
        simp only [List.map_append, List.map_cons, List.map_nil, List.prod_append, List.prod_cons,
          List.prod_nil, mul_one]
        have hsub := minorRes_sub_insert_eq E g hz.ne' hkU ha_ni hb_ni
        have hadd : gMinRes E g z U a b = gMinRes E g z (insert k U) a b +
            gMinRes E g z U a k * gMinRes E g z U k b * (gMinRes E g z U k k)⁻¹ := by
          linear_combination hsub
        rw [hadd]; ring
      · rcases List.mem_cons.mp hF' with rfl | hmem
        · have hcnt_br (v : Fin N) :
              (pre ++ (a, b, U) :: rest).countP (fun e ↦ decide (e.1 = v ∨ e.2.1 = v)) ≤
              (pre ++ [(a, k, U), (k, b, U)] ++ rest).countP
                (fun e ↦ decide (e.1 = v ∨ e.2.1 = v)) := by
            simp only [List.countP_append, List.countP_cons, List.countP_nil]
            by_cases hva : a = v <;> by_cases hvb : b = v <;> by_cases hvk : k = v <;>
              simp [hva, hvb, hvk] <;> omega
          refine ⟨?_, by simp, by simp; omega, fun v ↦ hcnt_br v, fun w hw ↦ ?_, Or.inr ?_⟩
          · refine ⟨by have := hwf.1; simp at this ⊢; omega,
              by have := hwf.2.1; simp at this ⊢; omega, fun e he ↦ ?_, fun d hd ↦ ?_,
              hwf.2.2.2.2.1.trans (hcnt_br i), fun v hv ↦ ?_⟩
            · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at he
              rcases he with (h | h | h) | h
              · exact hwf.2.2.1 e (List.mem_append_left _ h)
              · rw [h]; exact ⟨hak, he_wf.2.1, hkS, he_wf.2.2.2.1, he_wf.2.2.2.2.1, hkU⟩
              · rw [h]; exact ⟨hbk.symm, hkS, he_wf.2.2.1, he_wf.2.2.2.1, hkU, he_wf.2.2.2.2.2⟩
              · exact hwf.2.2.1 e (List.mem_append_right _ (List.mem_cons_of_mem _ h))
            · rcases List.mem_cons.mp hd with rfl | hd
              · exact ⟨hkS, he_wf.2.2.2.1, hkU⟩
              · exact hwf.2.2.2.1 d hd
            · by_cases hvk : v = k
              · subst hvk; simp [List.countP_append]; omega
              · refine (hwf.2.2.2.2.2 v ?_).trans (hcnt_br v)
                rcases hv with ⟨e, he, hve⟩ | ⟨d, hd, rfl⟩
                · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at he
                  rcases he with (h | h | h) | h
                  · exact Or.inl ⟨e, List.mem_append_left _ h, hve⟩
                  · rw [h] at hve; rcases hve with h1 | h2
                    · exact Or.inl ⟨(a, b, U), he_in, Or.inl h1⟩
                    · exact absurd h2.symm hvk
                  · rw [h] at hve; rcases hve with h1 | h2
                    · exact absurd h1.symm hvk
                    · exact Or.inl ⟨(a, b, U), he_in, Or.inr h2⟩
                  · exact Or.inl ⟨e, List.mem_append_right _ (List.mem_cons_of_mem _ h), hve⟩
                · rcases List.mem_cons.mp hd with rfl | hd
                  · exact absurd rfl hvk
                  · exact Or.inr ⟨d, hd, rfl⟩
          · refine ⟨fun e he ↦ ?_, fun d hd ↦ ?_⟩
            · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at he
              rcases he with (h | h | h) | h
              · exact hw.1 e (List.mem_append_left _ h)
              · rw [h]; exact hw.1 (a, b, U) he_in
              · rw [h]; exact hw.1 (a, b, U) he_in
              · exact hw.1 e (List.mem_append_right _ (List.mem_cons_of_mem _ h))
            · rcases List.mem_cons.mp hd with rfl | hd
              · exact hw.1 (a, b, U) he_in
              · exact hw.2 d hd
          · simp [GueResFac.incCount, List.countP_append]; omega
        · obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hall F' hmem
          have hlen_eq : ((pre ++ [(a, b, insert k U)]) ++ rest).length =
              (pre ++ (a, b, U) :: rest).length := by simp
          refine ⟨h1, hlen_eq ▸ h2, hlen_eq ▸ h3,
            fun v ↦ by dsimp only [GueResFac.incCount]; rw [← hcount_cont]; exact h4 v,
            fun w hw ↦ h5 w ⟨fun e he ↦ ?_, hw.2⟩, h6⟩
          simp only [List.mem_append, List.mem_singleton] at he
          rcases he with (h | h) | h
          · exact hw.1 e (List.mem_append_left _ h)
          · rw [h]; exact Finset.mem_insert_of_mem (hw.1 (a, b, U) he_in)
          · exact hw.1 e (List.mem_append_right _ (List.mem_cons_of_mem _ h))

/-- Complete specification of `expandFactorOnVertex`. -/
theorem expandFactorOnVertex_spec {N : ℕ} {c₁ c₂ c₃ ε C_B C_M C_v C_4 : ℝ}
    (E : EdgeEnsembleHyp N c₁ c₂ c₃ ε C_B C_M C_v C_4) {z : ℂ} (hz : 0 < z.im)
    {S : Finset (Fin N)} {i k : Fin N} (hiS : i ∈ S) (hkS : k ∈ S) (D_cap curDeg : ℕ)
    {F : GueResFac N} (hwf : F.WellFormed S i) :
    (expandFactorOnVertex D_cap curDeg i k F).length ≤ 2 * F.deg + 2 ∧
    (∀ g, F.evalBody E z i g =
      ((expandFactorOnVertex D_cap curDeg i k F).map fun F' ↦ F'.evalBody E z i g).sum) ∧
    ∀ F' ∈ expandFactorOnVertex D_cap curDeg i k F,
      F'.WellFormed S i ∧
      F.deg ≤ F'.deg ∧ F'.deg ≤ F.deg + 2 ∧
      (D_cap ≤ curDeg → F' = F) ∧
      (∀ v, F.incCount v ≤ F'.incCount v) ∧
      (∀ w, F.indepOf w → F'.indepOf w) ∧
      (curDeg < D_cap → k ≠ i → F'.indepOf k ∨ 2 ≤ F'.incCount k) := by
  dsimp only [expandFactorOnVertex]
  by_cases hcap : D_cap ≤ curDeg
  · rw [ite_eq_left hcap]
    refine ⟨by simp, fun _ ↦ by simp, fun F' hF' ↦ ?_⟩
    rcases List.mem_singleton.mp hF' with rfl
    exact ⟨hwf, le_rfl, Nat.le_add_right _ _, fun _ ↦ rfl, fun _ ↦ le_rfl, fun _ h ↦ h,
      fun hlt _ ↦ absurd hcap (not_le.mpr hlt)⟩
  · rw [ite_eq_right hcap]
    cases F with
    | unexp V =>
      dsimp only
      by_cases hki : k ∈ V ∨ k = i
      · rw [ite_eq_left hki]
        refine ⟨by simp, fun _ ↦ by simp, fun F' hF' ↦ ?_⟩
        rcases List.mem_singleton.mp hF' with rfl
        exact ⟨hwf, le_rfl, by simp, fun h ↦ absurd h hcap, fun _ ↦ le_rfl, fun _ h ↦ h,
          fun _ hne ↦ Or.inl (hki.resolve_right hne)⟩
      · rw [ite_eq_right hki]
        have hkV : k ∉ V := fun h ↦ hki (Or.inl h)
        have hk_ne_i : k ≠ i := fun h ↦ hki (Or.inr h)
        have hi_ni : i ∉ insert k V := fun h ↦ (Finset.mem_insert.mp h).elim hk_ne_i.symm hwf.2
        refine ⟨by simp, fun g ↦ ?_, fun F' hF' ↦ ?_⟩
        · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
          dsimp only [GueResFac.evalBody]
          simp only [ite_true, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
          have hsub := inv_minorRes_sub_insert_eq E g hz hkV hi_ni
          linear_combination hsub
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hF'
          rcases hF' with rfl | rfl
          · exact ⟨⟨Finset.insert_subset_iff.mpr ⟨hkS, hwf.1⟩, hi_ni⟩, le_rfl, by simp,
              fun h ↦ absurd h hcap, fun _ ↦ le_rfl, fun _ hw ↦ Finset.mem_insert_of_mem hw,
              fun _ _ ↦ Or.inl (Finset.mem_insert_self k V)⟩
          · refine ⟨⟨by simp, by simp, ?_, ?_, by simp, ?_⟩,
              by simp, by simp, fun h ↦ absurd h hcap, fun _ ↦ by simp, fun w hw ↦ ?_,
              fun _ _ ↦ Or.inr (by simp [GueResFac.incCount])⟩
            · intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
              rcases he with rfl | rfl
              · exact ⟨hk_ne_i.symm, hiS, hkS, hwf.1, hwf.2, hkV⟩
              · exact ⟨hk_ne_i, hkS, hiS, hwf.1, hkV, hwf.2⟩
            · intro d hd; simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
              rcases hd with rfl | rfl | rfl
              · exact ⟨hiS, hwf.1, hwf.2⟩
              · exact ⟨hiS, Finset.insert_subset_iff.mpr ⟨hkS, hwf.1⟩, hi_ni⟩
              · exact ⟨hkS, hwf.1, hkV⟩
            · intro v hv
              have hvi : v = i ∨ v = k := by
                rcases hv with ⟨e, he, hve⟩ | ⟨d, hd, rfl⟩
                · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
                  rcases he with rfl | rfl <;> rcases hve with rfl | rfl <;> tauto
                · simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
                  rcases hd with rfl | rfl | rfl <;> tauto
              rcases hvi with rfl | rfl <;> simp
            · refine ⟨fun e he ↦ ?_, fun d hd ↦ ?_⟩
              · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
                rcases he with rfl | rfl <;> exact hw
              · simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
                rcases hd with rfl | rfl | rfl
                · exact hw
                · exact Finset.mem_insert_of_mem hw
                · exact hw
    | exp off diagInv sgn =>
      dsimp only
      by_cases happ : ((off.any fun e ↦ decide (e.1 = k ∨ e.2.1 = k)) ||
          (diagInv.any fun d ↦ decide (d.1 = k))) = true
      · rw [ite_eq_left happ]
        have hinc : 2 ≤ off.countP (fun e ↦ decide (e.1 = k ∨ e.2.1 = k)) := by
          refine hwf.2.2.2.2.2 k ?_
          simp only [Bool.or_eq_true, List.any_eq_true, decide_eq_true_eq] at happ
          exact happ
        refine ⟨by simp, fun _ ↦ by simp, fun F' hF' ↦ ?_⟩
        rcases List.mem_singleton.mp hF' with rfl
        exact ⟨hwf, le_rfl, Nat.le_add_right _ _, fun h ↦ absurd h hcap, fun _ ↦ le_rfl,
          fun _ h ↦ h, fun _ _ ↦ Or.inr hinc⟩
      · rw [ite_eq_right happ]
        simp only [Bool.or_eq_true, List.any_eq_true, decide_eq_true_eq, not_or, not_exists,
          not_and] at happ
        have hk_off : ∀ e ∈ [] ++ off, e.1 ≠ k ∧ e.2.1 ≠ k := fun e he ↦ by
          have := happ.1 e he; tauto
        have hk_diag : ∀ d ∈ diagInv, d.1 ≠ k := fun d hd ↦ happ.2 d hd
        obtain ⟨hlen, hsum, hall⟩ := expandOffList_spec E hz hkS [] off
          (fun _ h ↦ absurd h List.not_mem_nil) hk_off diagInv hk_diag sgn hwf
        refine ⟨by have := hwf.2.1; simp only [GueResFac.deg]; omega, hsum, fun F' hF' ↦ ?_⟩
        obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hall F' hF'
        exact ⟨h1, h2, h3, fun h ↦ absurd h hcap, h4, h5, fun _ _ ↦ h6⟩

/-! ### Section 2: State-Level Expansion Tree and Leaf Specification -/

/-- Total off-diagonal degree of a state `σ : Fin M → GueResFac N`. -/
def stateDeg {N M : ℕ} (σ : Fin M → GueResFac N) : ℕ :=
  ∑ r : Fin M, (σ r).deg

theorem stateDeg_def {N M : ℕ} (σ : Fin M → GueResFac N) :
    stateDeg σ = ∑ r : Fin M, (σ r).deg := by rfl

/-- Single state-expansion step processing `(k, r)`. -/
def expandStateStep {N M : ℕ} (D_cap : ℕ) (i_tup : Fin M → Fin N) (k : Fin N) (r : Fin M)
    (σ : Fin M → GueResFac N) : List (Fin M → GueResFac N) :=
  (expandFactorOnVertex D_cap (stateDeg σ) (i_tup r) k (σ r)).map fun F' ↦
    Function.update σ r F'

/-- Iterated state expansion over a list of `(k, r)` pairs. -/
def expandStatePairs {N M : ℕ} (D_cap : ℕ) (i_tup : Fin M → Fin N) :
    List (Fin N × Fin M) → List (Fin M → GueResFac N) → List (Fin M → GueResFac N)
  | [], states => states
  | (k, r) :: rest, states =>
      expandStatePairs D_cap i_tup rest (states.flatMap (expandStateStep D_cap i_tup k r))

/-- Full specification of `expandStatePairs` starting from `[fun _ ↦ GueResFac.unexp ∅]`. -/
theorem expandStatePairs_spec {N M : ℕ} {c₁ c₂ c₃ ε C_B C_M C_v C_4 : ℝ}
    (E : EdgeEnsembleHyp N c₁ c₂ c₃ ε C_B C_M C_v C_4) {z : ℂ} (hz : 0 < z.im)
    (D_cap : ℕ) (i_tup : Fin M → Fin N) (conj : Fin M → Bool)
    (pairs : List (Fin N × Fin M))
    (hpairs_S : ∀ p ∈ pairs, p.1 ∈ Finset.univ.image i_tup) :
    let S := Finset.univ.image i_tup
    let σ₀ : Fin M → GueResFac N := fun _ ↦ GueResFac.unexp ∅
    let leaves := expandStatePairs D_cap i_tup pairs [σ₀]
    leaves.length ≤ (2 * D_cap + 4) ^ pairs.length ∧
    (∀ g ∈ supportEvent E,
      ∏ r : Fin M, (σ₀ r).eval E z (i_tup r) (conj r) g =
        (leaves.map fun σ ↦ ∏ r : Fin M, (σ r).eval E z (i_tup r) (conj r) g).sum) ∧
    ∀ σ ∈ leaves,
      (∀ r : Fin M, (σ r).WellFormed S (i_tup r)) ∧
      stateDeg σ ≤ D_cap + 1 ∧
      (D_cap ≤ stateDeg σ ∨
        ∀ p ∈ pairs, p.1 ≠ i_tup p.2 → (σ p.2).indepOf p.1 ∨ 2 ≤ (σ p.2).incCount p.1) := by
  classical
  set S : Finset (Fin N) := Finset.univ.image i_tup
  have hstep : ∀ (k : Fin N) (r : Fin M) (σ : Fin M → GueResFac N),
      k ∈ S → (∀ r', (σ r').WellFormed S (i_tup r')) → stateDeg σ ≤ D_cap + 1 →
      (expandStateStep D_cap i_tup k r σ).length ≤ 2 * D_cap + 4 ∧
      (∀ g ∈ supportEvent E,
        ∏ r' : Fin M, (σ r').eval E z (i_tup r') (conj r') g =
          ((expandStateStep D_cap i_tup k r σ).map fun σ' ↦
            ∏ r' : Fin M, (σ' r').eval E z (i_tup r') (conj r') g).sum) ∧
      ∀ σ' ∈ expandStateStep D_cap i_tup k r σ,
        (∀ r', (σ' r').WellFormed S (i_tup r')) ∧
        stateDeg σ' ≤ D_cap + 1 ∧
        (∀ r' v, (σ r').incCount v ≤ (σ' r').incCount v) ∧
        (∀ r' w, (σ r').indepOf w → (σ' r').indepOf w) ∧
        (D_cap ≤ stateDeg σ' ∨ k = i_tup r ∨ (σ' r).indepOf k ∨ 2 ≤ (σ' r).incCount k) := by
    intro k r σ hkS hwf hdeg
    have hiS : i_tup r ∈ S := Finset.mem_image_of_mem i_tup (Finset.mem_univ r)
    obtain ⟨hlen, hsum, hall⟩ := expandFactorOnVertex_spec E hz hiS hkS D_cap (stateDeg σ) (hwf r)
    have hr_deg : (σ r).deg ≤ stateDeg σ :=
      Finset.single_le_sum (f := fun r' ↦ (σ r').deg) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ r)
    refine ⟨by simp [expandStateStep]; omega, fun g hg ↦ ?_, fun σ' hσ' ↦ ?_⟩
    · have hfl := eval_eq_sum_of_evalBody_eq_sum E hz (conj r)
        (fun F' hF' ↦ (hall F' hF').1) hsum hg
      simp only [expandStateStep, List.map_map]
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r), hfl]
      have hconst (F' : GueResFac N) :
          ∏ r' : Fin M, (Function.update σ r F' r').eval E z (i_tup r') (conj r') g =
            F'.eval E z (i_tup r) (conj r) g *
              ∏ r' ∈ Finset.univ.erase r, (σ r').eval E z (i_tup r') (conj r') g := by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r), Function.update_self]
        congr 1; refine Finset.prod_congr rfl fun r' hr' ↦ ?_
        rw [Function.update_of_ne (Finset.mem_erase.mp hr').1]
      simp_rw [Function.comp_def, hconst]
      set rest := ∏ r' ∈ Finset.univ.erase r, (σ r').eval E z (i_tup r') (conj r') g
      clear hconst hfl hsum hall hlen hr_deg hdeg hwf
      induction (expandFactorOnVertex D_cap (stateDeg σ) (i_tup r) k (σ r)) with
      | nil => simp
      | cons a tl ih => simp [add_mul, ih]
    · rcases List.mem_map.mp hσ' with ⟨F', hF', rfl⟩
      obtain ⟨hwf', hle, hle2, hcap, hinc, hind, hprog⟩ := hall F' hF'
      have hdeg_upd : stateDeg (Function.update σ r F') + (σ r).deg = stateDeg σ + F'.deg := by
        simp only [stateDeg]
        rw [← Finset.add_sum_erase Finset.univ (fun r' ↦ (Function.update σ r F' r').deg)
            (Finset.mem_univ r),
          ← Finset.add_sum_erase Finset.univ (fun r' ↦ (σ r').deg) (Finset.mem_univ r),
          Function.update_self]
        have heq : ∑ r' ∈ Finset.univ.erase r, (Function.update σ r F' r').deg =
            ∑ r' ∈ Finset.univ.erase r, (σ r').deg :=
          Finset.sum_congr rfl fun r' hr' ↦ by
            rw [Function.update_of_ne (Finset.mem_erase.mp hr').1]
        rw [heq]; omega
      have hdeg' : stateDeg (Function.update σ r F') ≤ D_cap + 1 := by
        by_cases hc : D_cap ≤ stateDeg σ
        · rw [hcap hc, Function.update_eq_self]; exact hdeg
        · omega
      refine ⟨fun r' ↦ ?_, hdeg', fun r' v ↦ ?_, fun r' w hw ↦ ?_, ?_⟩
      · by_cases heq : r' = r
        · subst heq; simpa using hwf'
        · rw [Function.update_of_ne heq]; exact hwf r'
      · by_cases heq : r' = r
        · subst heq; simpa using hinc v
        · rw [Function.update_of_ne heq]
      · by_cases heq : r' = r
        · subst heq; simpa using hind w hw
        · rw [Function.update_of_ne heq]; exact hw
      · by_cases hc : D_cap ≤ stateDeg σ
        · left; omega
        · by_cases hki : k = i_tup r
          · exact Or.inr (Or.inl hki)
          · rcases hprog (not_le.mp hc) hki with hi | hc2
            · exact Or.inr (Or.inr (Or.inl (by simpa using hi)))
            · exact Or.inr (Or.inr (Or.inr (by simpa using hc2)))
  have hgen : ∀ (ps : List (Fin N × Fin M)) (done : List (Fin N × Fin M))
      (states : List (Fin M → GueResFac N)),
      (∀ p ∈ ps, p.1 ∈ S) →
      (∀ σ ∈ states,
        (∀ r, (σ r).WellFormed S (i_tup r)) ∧ stateDeg σ ≤ D_cap + 1 ∧
        (D_cap ≤ stateDeg σ ∨
          ∀ p ∈ done, p.1 ≠ i_tup p.2 → (σ p.2).indepOf p.1 ∨ 2 ≤ (σ p.2).incCount p.1)) →
      (expandStatePairs D_cap i_tup ps states).length ≤
        states.length * (2 * D_cap + 4) ^ ps.length ∧
      (∀ g ∈ supportEvent E,
        (states.map fun σ ↦ ∏ r, (σ r).eval E z (i_tup r) (conj r) g).sum =
          ((expandStatePairs D_cap i_tup ps states).map fun σ ↦
            ∏ r, (σ r).eval E z (i_tup r) (conj r) g).sum) ∧
      ∀ σ ∈ expandStatePairs D_cap i_tup ps states,
        (∀ r, (σ r).WellFormed S (i_tup r)) ∧ stateDeg σ ≤ D_cap + 1 ∧
        (D_cap ≤ stateDeg σ ∨
          ∀ p ∈ done ++ ps, p.1 ≠ i_tup p.2 →
            (σ p.2).indepOf p.1 ∨ 2 ≤ (σ p.2).incCount p.1) := by
    intro ps
    induction ps with
    | nil =>
      intro done states _ hst
      refine ⟨by simp [expandStatePairs], fun _ _ ↦ rfl,
        fun σ hσ ↦ by simpa [expandStatePairs] using hst σ hσ⟩
    | cons p rest ih =>
      rcases p with ⟨k, r⟩
      intro done states hps hst
      have hkS : k ∈ S := hps (k, r) List.mem_cons_self
      let states' := states.flatMap (expandStateStep D_cap i_tup k r)
      have hflat_len : states'.length ≤ states.length * (2 * D_cap + 4) := by
        dsimp only [states']
        have hfl : ∀ L : List (Fin M → GueResFac N),
            (∀ σ ∈ L, (expandStateStep D_cap i_tup k r σ).length ≤ 2 * D_cap + 4) →
            (L.flatMap (expandStateStep D_cap i_tup k r)).length ≤
              L.length * (2 * D_cap + 4) := by
          intro L; induction L with
          | nil => intro _; simp
          | cons a tl ihl =>
            intro hL
            simp only [List.flatMap_cons, List.length_append, List.length_cons,
              Nat.add_mul, one_mul]
            have h1 := hL a List.mem_cons_self
            have h2 := ihl fun σ hσ ↦ hL σ (List.mem_cons_of_mem _ hσ)
            omega
        exact hfl states fun σ hσ ↦ (hstep k r σ hkS (hst σ hσ).1 (hst σ hσ).2.1).1
      have hflat_sum : ∀ g ∈ supportEvent E,
          (states.map fun σ ↦ ∏ r', (σ r').eval E z (i_tup r') (conj r') g).sum =
          (states'.map fun σ ↦ ∏ r', (σ r').eval E z (i_tup r') (conj r') g).sum := by
        intro g hg
        dsimp only [states']
        have hfs : ∀ L : List (Fin M → GueResFac N),
            (∀ σ ∈ L, ∏ r', (σ r').eval E z (i_tup r') (conj r') g =
              ((expandStateStep D_cap i_tup k r σ).map fun σ' ↦
                ∏ r', (σ' r').eval E z (i_tup r') (conj r') g).sum) →
            (L.map fun σ ↦ ∏ r', (σ r').eval E z (i_tup r') (conj r') g).sum =
              ((L.flatMap (expandStateStep D_cap i_tup k r)).map fun σ' ↦
                ∏ r', (σ' r').eval E z (i_tup r') (conj r') g).sum := by
          intro L; induction L with
          | nil => intro _; simp
          | cons a tl ihl =>
            intro hL
            simp only [List.map_cons, List.sum_cons, List.flatMap_cons, List.map_append,
              List.sum_append]
            rw [hL a List.mem_cons_self, ihl fun σ hσ ↦ hL σ (List.mem_cons_of_mem _ hσ)]
        exact hfs states fun σ hσ ↦ (hstep k r σ hkS (hst σ hσ).1 (hst σ hσ).2.1).2.1 g hg
      have hst' : ∀ σ' ∈ states',
          (∀ r', (σ' r').WellFormed S (i_tup r')) ∧ stateDeg σ' ≤ D_cap + 1 ∧
          (D_cap ≤ stateDeg σ' ∨
            ∀ p ∈ done ++ [(k, r)], p.1 ≠ i_tup p.2 →
              (σ' p.2).indepOf p.1 ∨ 2 ≤ (σ' p.2).incCount p.1) := by
        intro σ' hσ'
        rcases List.mem_flatMap.mp hσ' with ⟨σ, hσ, hmem⟩
        obtain ⟨hwf, hdeg, hdone⟩ := hst σ hσ
        obtain ⟨hwf', hdeg', hinc, hind, hprog⟩ := (hstep k r σ hkS hwf hdeg).2.2 σ' hmem
        refine ⟨hwf', hdeg', ?_⟩
        by_cases hcap' : D_cap ≤ stateDeg σ'
        · exact Or.inl hcap'
        · refine Or.inr fun q hq hne ↦ ?_
          rcases List.mem_append.mp hq with hqd | hqk
          · rcases hdone with hcap | hall
            · have hle : stateDeg σ ≤ stateDeg σ' := by
                have := (expandFactorOnVertex_spec E hz
                  (Finset.mem_image_of_mem i_tup (Finset.mem_univ r)) hkS D_cap (stateDeg σ)
                  (hwf r)).2.2
                rcases List.mem_map.mp hmem with ⟨F', hF', rfl⟩
                have hF_eq := (this F' hF').2.2.2.1 hcap
                rw [hF_eq, Function.update_eq_self]
              exact absurd (hcap.trans hle) hcap'
            · rcases hall q hqd hne with hi | hc2
              · exact Or.inl (hind q.2 q.1 hi)
              · exact Or.inr (hc2.trans (hinc q.2 q.1))
          · rw [List.mem_singleton.mp hqk] at hne ⊢
            rcases hprog with h1 | h2 | h3 | h4
            · exact absurd h1 hcap'
            · exact absurd h2 hne
            · exact Or.inl h3
            · exact Or.inr h4
      obtain ⟨hlen, hsum, hall⟩ := ih (done ++ [(k, r)]) states'
        (fun q hq ↦ hps q (List.mem_cons_of_mem _ hq)) hst'
      refine ⟨?_, fun g hg ↦ (hflat_sum g hg).trans (hsum g hg), fun σ hσ ↦ ?_⟩
      · calc (expandStatePairs D_cap i_tup rest states').length
            ≤ states'.length * (2 * D_cap + 4) ^ rest.length := hlen
          _ ≤ (states.length * (2 * D_cap + 4)) * (2 * D_cap + 4) ^ rest.length :=
              Nat.mul_le_mul_right _ hflat_len
          _ = states.length * (2 * D_cap + 4) ^ (rest.length + 1) := by
              rw [pow_succ', mul_assoc]
      · simpa only [List.append_assoc, List.singleton_append] using hall σ hσ
  have hinit : ∀ σ ∈ [(fun _ : Fin M ↦ GueResFac.unexp (∅ : Finset (Fin N)))],
      (∀ r, (σ r).WellFormed S (i_tup r)) ∧ stateDeg σ ≤ D_cap + 1 ∧
      (D_cap ≤ stateDeg σ ∨
        ∀ p ∈ ([] : List (Fin N × Fin M)), p.1 ≠ i_tup p.2 →
          (σ p.2).indepOf p.1 ∨ 2 ≤ (σ p.2).incCount p.1) := by
    intro σ hσ; rw [List.mem_singleton.mp hσ]
    refine ⟨fun _ ↦ ⟨Finset.empty_subset _, Finset.notMem_empty _⟩, ?_,
      Or.inr fun _ h ↦ absurd h List.not_mem_nil⟩
    simp [stateDeg]
  obtain ⟨hlen, hsum, hall⟩ := hgen pairs [] [fun _ ↦ GueResFac.unexp ∅] hpairs_S hinit
  refine ⟨by simpa using hlen, fun g hg ↦ by simpa using hsum g hg, hall⟩

/-! ### Section 3: Capped-Degree Own-vs-Foreign Handshaking Theorem -/

/-- Pure combinatorial own-vs-foreign handshaking theorem with heavy-tail edge-multiplicity cap:
if every expanded factor `r ∈ F_exp` has ≥ 2 own-incident slots and every lonely vertex `k ∈ L`
has ≥ 2 foreign-incident slots, then for any partition of the slots into `E₁` (size `D₁`) and
`E₂` (canonical-edge multiplicities `mult u`),
`2 * F_exp.card + 2 * L.card ≤ 2 * D₁ + ∑ u ∈ U, min (2 * mult u) (4 + mult u)`. -/
theorem handshaking_capped_bound {N M : ℕ} (i_tup : Fin M → Fin N)
    (F_exp : Finset (Fin M)) (L : Finset (Fin N))
    (slots : List (Fin M × Fin N × Fin N))
    (hslots_ne : ∀ s ∈ slots, s.2.1 ≠ s.2.2)
    (hown : ∀ r ∈ F_exp, 2 ≤ slots.countP (fun s ↦ decide (s.1 = r ∧
      (s.2.1 = i_tup r ∨ s.2.2 = i_tup r))))
    (hfor : ∀ k ∈ L, 2 ≤ slots.countP (fun s ↦ decide (i_tup s.1 ≠ k ∧
      (s.2.1 = k ∨ s.2.2 = k))))
    (pick : Fin slots.length → Bool) :
    let D₁ : ℕ := (Finset.univ.filter fun j : Fin slots.length ↦ pick j = false).card
    let L₂ : List (Fin N × Fin N) :=
      ((List.finRange slots.length).filter fun j ↦ pick j = true).map fun j ↦ (slots.get j).2
    let U : Finset (Fin N × Fin N) := (L₂.map canonEdge).toFinset
    let mult (u : Fin N × Fin N) : ℕ := (L₂.map canonEdge).count u
    2 * F_exp.card + 2 * L.card ≤ 2 * D₁ + ∑ u ∈ U, min (2 * mult u) (4 + mult u) := by
  classical
  let E1 : Finset (Fin slots.length) := Finset.univ.filter fun j ↦ pick j = false
  let E2 : Finset (Fin slots.length) := Finset.univ.filter fun j ↦ pick j = true
  have hdisj_E : Disjoint E1 E2 :=
    Finset.disjoint_filter.mpr fun j _ h1 h2 ↦ by rw [h1] at h2; cases h2
  have hunion_E : E1 ∪ E2 = Finset.univ := by
    ext j; simp only [E1, E2, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    cases pick j <;> simp
  have hcount_eq (P : Fin M × Fin N × Fin N → Bool) :
      slots.countP P =
        (Finset.univ.filter fun j : Fin slots.length ↦ P (slots.get j) = true).card := by
    have hfin : slots = (List.finRange slots.length).map slots.get :=
      (List.map_get_finRange slots).symm
    conv_lhs => rw [hfin]
    rw [List.countP_map, List.countP_eq_length_filter]
    have hfilt : (List.finRange slots.length).filter (P ∘ slots.get) =
        (List.finRange slots.length).filter fun j ↦ decide (P (slots.get j) = true) :=
      List.filter_congr fun j _ ↦ by simp
    rw [hfilt]
    have hnodup : ((List.finRange slots.length).filter
        fun j ↦ decide (P (slots.get j) = true)).Nodup := (List.nodup_finRange _).filter _
    rw [← List.toFinset_card_of_nodup hnodup]
    congr 1; ext j; simp
  let o (j : Fin slots.length) : ℕ :=
    if (slots.get j).2.1 = i_tup (slots.get j).1 ∨ (slots.get j).2.2 = i_tup (slots.get j).1
    then 1 else 0
  have hown_sum : 2 * F_exp.card ≤ ∑ j : Fin slots.length, o j := by
    have h1 : 2 * F_exp.card ≤ ∑ r ∈ F_exp,
        (Finset.univ.filter fun j : Fin slots.length ↦ (slots.get j).1 = r ∧
          ((slots.get j).2.1 = i_tup r ∨ (slots.get j).2.2 = i_tup r)).card := by
      calc 2 * F_exp.card = ∑ _r ∈ F_exp, 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ ≤ _ := Finset.sum_le_sum fun r hr ↦ by
            have := hown r hr; rw [hcount_eq] at this
            simpa only [decide_eq_true_eq] using this
    have h2 : (∑ r ∈ F_exp, (Finset.univ.filter fun j : Fin slots.length ↦ (slots.get j).1 = r ∧
          ((slots.get j).2.1 = i_tup r ∨ (slots.get j).2.2 = i_tup r)).card) ≤
        ∑ j : Fin slots.length, o j := by
      simp_rw [Finset.card_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      by_cases hr : (slots.get j).1 ∈ F_exp
      · rw [Finset.sum_eq_single (slots.get j).1]
        · simp only [true_and, o]; split_ifs <;> omega
        · intro r _ hne; exact ite_eq_right fun h ↦ hne h.1.symm
        · intro h; exact absurd hr h
      · rw [Finset.sum_eq_zero]
        · exact Nat.zero_le _
        · intro r hrm
          exact ite_eq_right fun h : (slots.get j).1 = r ∧ _ ↦ hr (h.1 ▸ hrm)
    exact h1.trans h2
  have hex_F (k : Fin N) (hk : k ∈ L) :
      ∃ Fk : Finset (Fin slots.length), Fk.card = 2 ∧
        ∀ j ∈ Fk, i_tup (slots.get j).1 ≠ k ∧
          ((slots.get j).2.1 = k ∨ (slots.get j).2.2 = k) := by
    have h2 := hfor k hk
    rw [hcount_eq] at h2
    simp only [decide_eq_true_eq] at h2
    obtain ⟨Fk, hsub, hcard⟩ := Finset.exists_subset_card_eq h2
    exact ⟨Fk, hcard, fun j hj ↦ (Finset.mem_filter.mp (hsub hj)).2⟩
  choose Fstar hFstar_card hFstar_mem using hex_F
  let f (j : Fin slots.length) : ℕ := (L.attach.filter fun k ↦ j ∈ Fstar k.val k.property).card
  have hfor_sum : 2 * L.card = ∑ j : Fin slots.length, f j := by
    simp_rw [f, Finset.card_filter]
    rw [Finset.sum_comm]
    calc 2 * L.card = ∑ _k ∈ L.attach, 2 := by
            rw [Finset.sum_const, Finset.card_attach, smul_eq_mul, mul_comm]
      _ = ∑ k ∈ L.attach, (Fstar k.val k.property).card :=
            Finset.sum_congr rfl fun k _ ↦ (hFstar_card k.val k.property).symm
      _ = _ := Finset.sum_congr rfl fun k _ ↦ by simp
  have hof_le2 (j : Fin slots.length) : o j + f j ≤ 2 := by
    let a := (slots.get j).2.1
    let b := (slots.get j).2.2
    let w := i_tup (slots.get j).1
    have hf_sub : (L.attach.filter fun k ↦ j ∈ Fstar k.val k.property).image Subtype.val ⊆
        ({a, b} : Finset (Fin N)).erase w := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨k, hk, rfl⟩
      have hmem := hFstar_mem k.val k.property j (Finset.mem_filter.mp hk).2
      exact Finset.mem_erase.mpr ⟨hmem.1.symm, by
        simpa [a, b] using hmem.2.elim (fun h ↦ Or.inl h.symm) (fun h ↦ Or.inr h.symm)⟩
    have hf_card : f j ≤ (({a, b} : Finset (Fin N)).erase w).card := by
      calc f j = ((L.attach.filter fun k ↦ j ∈ Fstar k.val k.property).image Subtype.val).card :=
            (Finset.card_image_of_injective _ Subtype.val_injective).symm
        _ ≤ _ := Finset.card_le_card hf_sub
    have hcard_ab : ({a, b} : Finset (Fin N)).card = 2 :=
      Finset.card_pair (hslots_ne (slots.get j) (List.get_mem _ _))
    dsimp only [o]
    by_cases hmem : a = w ∨ b = w
    · rw [ite_eq_left hmem]
      have hw_in : w ∈ ({a, b} : Finset (Fin N)) := by
        simpa using hmem.elim (fun h ↦ Or.inl h.symm) (fun h ↦ Or.inr h.symm)
      have hcer : (({a, b} : Finset (Fin N)).erase w).card = 1 := by
        rw [Finset.card_erase_of_mem hw_in, hcard_ab]
      omega
    · rw [ite_eq_right hmem]
      have hcer : (({a, b} : Finset (Fin N)).erase w).card ≤ 2 :=
        (Finset.card_erase_le).trans hcard_ab.le
      omega
  set L₂ : List (Fin N × Fin N) :=
    ((List.finRange slots.length).filter fun j ↦ pick j = true).map fun j ↦ (slots.get j).2
  set U : Finset (Fin N × Fin N) := (L₂.map canonEdge).toFinset
  let mult (u : Fin N × Fin N) : ℕ := (L₂.map canonEdge).count u
  have hmult_eq (u : Fin N × Fin N) :
      mult u = (E2.filter fun j ↦ canonEdge (slots.get j).2 = u).card := by
    dsimp only [mult, L₂]
    rw [List.map_map, List.count_eq_countP, List.countP_map, List.countP_eq_length_filter]
    have hnodup : ((List.finRange slots.length).filter fun j ↦ pick j = true).Nodup :=
      (List.nodup_finRange _).filter _
    rw [← List.toFinset_card_of_nodup (hnodup.filter _)]
    congr 1; ext j
    simp [E2, and_comm]
  have hE2_part : ∑ j ∈ E2, (o j + f j) =
      ∑ u ∈ U, ∑ j ∈ E2.filter (fun j ↦ canonEdge (slots.get j).2 = u), (o j + f j) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun j ↦ canonEdge (slots.get j).2) fun j hj ↦ ?_]
    rw [List.mem_toFinset, List.mem_map]
    refine ⟨(slots.get j).2, List.mem_map.mpr ⟨j, ?_, rfl⟩, rfl⟩
    rw [List.mem_filter]; exact ⟨List.mem_finRange j, (Finset.mem_filter.mp hj).2⟩
  have htot : 2 * F_exp.card + 2 * L.card ≤
      ∑ j ∈ E1, (o j + f j) + ∑ j ∈ E2, (o j + f j) := by
    have hsum_all : ∑ j : Fin slots.length, (o j + f j) =
        ∑ j ∈ E1, (o j + f j) + ∑ j ∈ E2, (o j + f j) := by
      rw [← Finset.sum_union hdisj_E, hunion_E]
    rw [← hsum_all, Finset.sum_add_distrib]; omega
  have hE1_bd : ∑ j ∈ E1, (o j + f j) ≤ 2 * E1.card := by
    calc ∑ j ∈ E1, (o j + f j) ≤ ∑ _j ∈ E1, 2 := Finset.sum_le_sum fun j _ ↦ hof_le2 j
      _ = 2 * E1.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have hE2_u (u : Fin N × Fin N) :
      ∑ j ∈ E2.filter (fun j ↦ canonEdge (slots.get j).2 = u), (o j + f j) ≤
        min (2 * mult u) (4 + mult u) := by
    set Eu := E2.filter fun j ↦ canonEdge (slots.get j).2 = u
    have hcard : Eu.card = mult u := (hmult_eq u).symm
    refine le_min ?_ ?_
    · calc ∑ j ∈ Eu, (o j + f j) ≤ ∑ _j ∈ Eu, 2 := Finset.sum_le_sum fun j _ ↦ hof_le2 j
        _ = 2 * mult u := by rw [Finset.sum_const, smul_eq_mul, hcard, mul_comm]
    · rw [Finset.sum_add_distrib]
      have ho_bd : ∑ j ∈ Eu, o j ≤ mult u := by
        calc ∑ j ∈ Eu, o j ≤ ∑ _j ∈ Eu, 1 := Finset.sum_le_sum fun j _ ↦ by
              dsimp only [o]; split_ifs <;> omega
          _ = mult u := by simp [hcard]
      have hf_bd : ∑ j ∈ Eu, f j ≤ 4 := by
        simp_rw [f, Finset.card_filter]
        rw [Finset.sum_comm]
        have hzero : ∀ k ∈ L.attach, k.val ∉ ({u.1, u.2} : Finset (Fin N)) →
            ∑ j ∈ Eu, (if j ∈ Fstar k.val k.property then 1 else 0) = 0 := fun k _ hku ↦ by
          refine Finset.sum_eq_zero fun j hj ↦ ite_eq_right fun hjk ↦ hku ?_
          have hmem := (hFstar_mem k.val k.property j hjk).2
          have hce : canonEdge (slots.get j).2 = u := (Finset.mem_filter.mp hj).2
          rw [canonEdge_def] at hce
          split_ifs at hce
          · rcases hmem with h1 | h2
            · rw [← hce, h1]; simp
            · rw [← hce, h2]; simp
          · rcases hmem with h1 | h2
            · rw [← hce, h1]; simp
            · rw [← hce, h2]; simp
        have hle_sub : ∑ k ∈ L.attach, ∑ j ∈ Eu, (if j ∈ Fstar k.val k.property then 1 else 0) =
            ∑ k ∈ L.attach.filter (fun k ↦ k.val ∈ ({u.1, u.2} : Finset (Fin N))),
              ∑ j ∈ Eu, (if j ∈ Fstar k.val k.property then 1 else 0) := by
          symm; exact Finset.sum_filter_of_ne fun k hk hne ↦ by
            by_contra hnot; exact hne (hzero k hk hnot)
        rw [hle_sub]
        have hcard_filt :
            (L.attach.filter fun k ↦ k.val ∈ ({u.1, u.2} : Finset (Fin N))).card ≤ 2 := by
          calc _ = ((L.attach.filter fun k ↦ k.val ∈ ({u.1, u.2} : Finset (Fin N))).image
                Subtype.val).card := (Finset.card_image_of_injective _ Subtype.val_injective).symm
            _ ≤ ({u.1, u.2} : Finset (Fin N)).card := Finset.card_le_card fun x hx ↦ by
                rcases Finset.mem_image.mp hx with ⟨k, hk, rfl⟩
                exact (Finset.mem_filter.mp hk).2
            _ ≤ 2 := Finset.card_le_two
        calc _ ≤ ∑ _k ∈ L.attach.filter (fun k ↦ k.val ∈ ({u.1, u.2} : Finset (Fin N))), 2 := by
              refine Finset.sum_le_sum fun k _ ↦ ?_
              have hle_f : ∑ j ∈ Eu, (if j ∈ Fstar k.val k.property then 1 else 0) ≤
                  (Fstar k.val k.property).card := by
                rw [← Finset.card_filter]
                exact Finset.card_le_card fun j hj ↦ (Finset.mem_filter.mp hj).2
              rw [hFstar_card k.val k.property] at hle_f; exact hle_f
          _ = 2 * (L.attach.filter fun k ↦ k.val ∈ ({u.1, u.2} : Finset (Fin N))).card := by
              rw [Finset.sum_const, smul_eq_mul, mul_comm]
          _ ≤ 4 := by omega
      omega
  have hE2_bd : ∑ j ∈ E2, (o j + f j) ≤ ∑ u ∈ U, min (2 * mult u) (4 + mult u) := by
    rw [hE2_part]; exact Finset.sum_le_sum fun u _ ↦ hE2_u u
  exact htot.trans (Nat.add_le_add hE1_bd hE2_bd)

end

end

end ProbabilityTheory
