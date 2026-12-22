module

public import PaperLib.InformationTheory.Divergence.ChainRelativeDivergence
import PaperLib.InformationTheory.KullbackLeibler.JointConvexity

/-!
# Maximum Relative Divergence Principle for Chains

Grading functions with prescribed range endpoints, the Maximum Relative Divergence Principle (MRDP)
optimality predicate relative to a reference grading function, the canonical affine-rescaled
grading function on finite chains, and optimality, uniqueness, self-maximizer, and uniform-chain
characterizations via the finite log-sum inequality. All results use standard Lean axioms.

## Main declarations

- **Bounded grading functions**: `InformationTheory.gradingFunctionsWithBounds`,
  `InformationTheory.gradingFunctionsWithBounds_def`,
  `InformationTheory.mem_gradingFunctionsWithBounds_iff`,
  `InformationTheory.mem_gradingFunctionsWithBounds_fin_iff`,
  `InformationTheory.finChainCDF_mem_gradingFunctionsWithBounds`.
- **MRDP optimality predicate and affine rescaling**: `InformationTheory.IsMaxRelDivGrading`,
  `InformationTheory.isMaxRelDivGrading_def`, `InformationTheory.isMaxRelDivGrading_iff`,
  `InformationTheory.rescaledGrading`, `InformationTheory.rescaledGrading_def`,
  `InformationTheory.rescaledGrading_apply`,
  `InformationTheory.rescaledGrading_mem_gradingFunctionsWithBounds`.
- **Finite-chain MRDP optimality and uniqueness**:
  `InformationTheory.chainRelDiv_rescaledGrading`,
  `InformationTheory.chainRelDiv_le_rescaledGrading`,
  `InformationTheory.chainRelDiv_eq_rescaledGrading_iff`,
  `InformationTheory.isMaxRelDivGrading_fin_iff`,
  `InformationTheory.isMaxRelDivGrading_self_iff`,
  `InformationTheory.rescaledGrading_finIndexingGrading_eq_finChainCDF_uniform`.

## References

* Alexander Dukhovny, *Conditional Probability formula as a consequence of the Insufficient
  Reason Principle*, arXiv:2507.08040 (2025) (source licensed under CC BY 4.0).
-/

public section

open scoped BigOperators
open Set

namespace InformationTheory

/-! ### Grading functions with prescribed bounds -/

section BoundedGradingFunctions

/-- Set of grading functions $F : W \to \mathbb{R}$ on a preorder $W$ with greatest lower bound $a$
and least upper bound $b$. -/
def gradingFunctionsWithBounds (W : Type*) [Preorder W] (a b : ℝ) : Set (W → ℝ) :=
  {F | IsGradingFunction F ∧ IsGLB (Set.range F) a ∧ IsLUB (Set.range F) b}

/-- Definitional unfolding of `gradingFunctionsWithBounds`. -/
theorem gradingFunctionsWithBounds_def (W : Type*) [Preorder W] (a b : ℝ) :
    gradingFunctionsWithBounds W a b =
      {F | IsGradingFunction F ∧ IsGLB (Set.range F) a ∧ IsLUB (Set.range F) b} := by
  rfl

/-- Membership characterization for `gradingFunctionsWithBounds`. -/
@[simp, grind =]
theorem mem_gradingFunctionsWithBounds_iff {W : Type*} [Preorder W] {a b : ℝ} {F : W → ℝ} :
    F ∈ gradingFunctionsWithBounds W a b ↔
      IsGradingFunction F ∧ IsGLB (Set.range F) a ∧ IsLUB (Set.range F) b := Iff.rfl

/-- On a finite chain $w : \mathrm{Fin}(n + 1) \simeq_o W$, membership in
`gradingFunctionsWithBounds W a b` is equivalent to `IsGradingFunction F`, $F(w_0) = a$, and
$F(w_n) = b$. -/
theorem mem_gradingFunctionsWithBounds_fin_iff {W : Type*} [Preorder W] {n : ℕ}
    (w : Fin (n + 1) ≃o W) {a b : ℝ} {F : W → ℝ} :
    F ∈ gradingFunctionsWithBounds W a b ↔
      IsGradingFunction F ∧ F (w 0) = a ∧ F (w (Fin.last n)) = b := by
  have hleast : ∀ hF : IsGradingFunction F, IsGLB (Set.range F) (F (w 0)) := fun hF ↦ by
    refine IsLeast.isGLB ⟨⟨w 0, rfl⟩, ?_⟩
    rintro _ ⟨x, rfl⟩
    rcases eq_or_lt_of_le (Fin.zero_le (w.symm x)) with h0 | hpos
    · rw [← w.apply_symm_apply x, ← h0]
    · exact (hF.strictMono (by simpa using w.lt_iff_lt.2 hpos)).le
  have hgreatest : ∀ hF : IsGradingFunction F, IsLUB (Set.range F) (F (w (Fin.last n))) :=
    fun hF ↦ by
      refine IsGreatest.isLUB ⟨⟨w (Fin.last n), rfl⟩, ?_⟩
      rintro _ ⟨x, rfl⟩
      rcases eq_or_lt_of_le (Fin.le_last (w.symm x)) with hlast | hlt
      · rw [← w.apply_symm_apply x, hlast]
      · exact (hF.strictMono (by simpa using w.lt_iff_lt.2 hlt)).le
  refine ⟨fun ⟨hF, hglb, hlub⟩ ↦ ⟨hF, (hleast hF).unique hglb, (hgreatest hF).unique hlub⟩,
    fun ⟨hF, ha, hb⟩ ↦ ⟨hF, ha ▸ hleast hF, hb ▸ hgreatest hF⟩⟩

/-- For a strictly positive finite PMF $p : \mathrm{PMF}(\mathrm{Fin}\,n)$, `finChainCDF w p`
belongs to `gradingFunctionsWithBounds W 0 1`. -/
theorem finChainCDF_mem_gradingFunctionsWithBounds {W : Type*} [Preorder W] {n : ℕ}
    (w : Fin (n + 1) ≃o W) {p : PMF (Fin n)} (hp : ∀ i : Fin n, p i ≠ 0) :
    finChainCDF w p ∈ gradingFunctionsWithBounds W 0 1 :=
  (mem_gradingFunctionsWithBounds_fin_iff w).2
    ⟨(isGradingFunction_finChainCDF_iff w p).2 hp, finChainCDF_zero w p, finChainCDF_last w p⟩

end BoundedGradingFunctions

/-! ### Maximum Relative Divergence Principle (MRDP) for chains -/

section MaximumRelativeDivergencePrinciple

/-- **Maximum Relative Divergence Principle (MRDP) optimality predicate**: relative to a null
grading function $G : W \to \mathbb{R}$ and an admissible family $\mathcal{A}$ of grading functions
on $W$ sharing endpoint bounds $[a, b]$ with summable relative divergence from $G$, $F \in
\mathcal{A}$ maximizes $\mathcal{D}(H \Vert G)\vert_W$ over $H \in \mathcal{A}$. -/
def IsMaxRelDivGrading {W : Type*} [Preorder W] (G : W → ℝ) (a b : ℝ) (𝒜 : Set (W → ℝ))
    (F : W → ℝ) : Prop :=
  (∀ H ∈ 𝒜, H ∈ gradingFunctionsWithBounds W a b ∧ SummableChainRelDiv H G) ∧
    F ∈ 𝒜 ∧ ∀ H ∈ 𝒜, chainRelDiv H G ≤ chainRelDiv F G

/-- Definitional unfolding of `IsMaxRelDivGrading`. -/
theorem isMaxRelDivGrading_def {W : Type*} [Preorder W] (G : W → ℝ) (a b : ℝ) (𝒜 : Set (W → ℝ))
    (F : W → ℝ) :
    IsMaxRelDivGrading G a b 𝒜 F ↔
      (∀ H ∈ 𝒜, H ∈ gradingFunctionsWithBounds W a b ∧ SummableChainRelDiv H G) ∧
        F ∈ 𝒜 ∧ ∀ H ∈ 𝒜, chainRelDiv H G ≤ chainRelDiv F G := Iff.rfl

/-- Characterization of `IsMaxRelDivGrading`. -/
theorem isMaxRelDivGrading_iff {W : Type*} [Preorder W] {G : W → ℝ} {a b : ℝ} {𝒜 : Set (W → ℝ)}
    {F : W → ℝ} :
    IsMaxRelDivGrading G a b 𝒜 F ↔
      (∀ H ∈ 𝒜, H ∈ gradingFunctionsWithBounds W a b ∧ SummableChainRelDiv H G) ∧
        F ∈ 𝒜 ∧ ∀ H ∈ 𝒜, chainRelDiv H G ≤ chainRelDiv F G := Iff.rfl

/-- Canonical affine-rescaled grading function $a + \frac{b - a}{G(w_n) - G(w_0)} (G(x) - G(w_0))$
matching endpoint bounds $[a, b]$ along a finite chain $w : \mathrm{Fin}(n + 1) \simeq_o W$. -/
noncomputable def rescaledGrading {W : Type*} [LE W] {n : ℕ} (w : Fin (n + 1) ≃o W) (G : W → ℝ)
    (a b : ℝ) (x : W) : ℝ :=
  a + (b - a) / (G (w (Fin.last n)) - G (w 0)) * (G x - G (w 0))

/-- Definitional unfolding of `rescaledGrading`. -/
theorem rescaledGrading_def {W : Type*} [LE W] {n : ℕ} (w : Fin (n + 1) ≃o W) (G : W → ℝ)
    (a b : ℝ) :
    rescaledGrading w G a b =
      fun x ↦ a + (b - a) / (G (w (Fin.last n)) - G (w 0)) * (G x - G (w 0)) := by
  rfl

/-- Pointwise evaluation of `rescaledGrading`. -/
@[simp, grind =]
theorem rescaledGrading_apply {W : Type*} [LE W] {n : ℕ} (w : Fin (n + 1) ≃o W) (G : W → ℝ)
    (a b : ℝ) (x : W) :
    rescaledGrading w G a b x =
      a + (b - a) / (G (w (Fin.last n)) - G (w 0)) * (G x - G (w 0)) := by
  rfl

private lemma sum_fin_succ_sub_castSucc {n : ℕ} (f : Fin (n + 1) → ℝ) :
    (∑ i : Fin n, (f i.succ - f i.castSucc)) = f (Fin.last n) - f 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    have hprev := ih (fun k ↦ f k.castSucc)
    simp only [Fin.castSucc_zero] at hprev
    have hcongr : (∑ i : Fin n, (f i.castSucc.succ - f i.castSucc.castSucc)) =
        ∑ i : Fin n, (f i.succ.castSucc - f i.castSucc.castSucc) :=
      Finset.sum_congr rfl fun i _ ↦ by rw [Fin.castSucc_succ]
    rw [hcongr, hprev]
    simp only [Fin.succ_last]
    ring

private lemma sub_zero_pos_of_isGradingFunction {W : Type*} [Preorder W] {n : ℕ}
    (w : Fin (n + 1) ≃o W) (hn : 1 ≤ n) {G : W → ℝ} (hG : IsGradingFunction G) :
    0 < G (w (Fin.last n)) - G (w 0) := by
  have hlt : (0 : Fin (n + 1)) < Fin.last n := Fin.lt_def.2 hn
  exact sub_pos.2 (hG.strictMono (w.lt_iff_lt.2 hlt))

/-- For $n \ge 1$, a grading function $G$, and $a < b$, `rescaledGrading w G a b` belongs to
`gradingFunctionsWithBounds W a b`. -/
theorem rescaledGrading_mem_gradingFunctionsWithBounds {W : Type*} [Preorder W] {n : ℕ}
    (w : Fin (n + 1) ≃o W) (hn : 1 ≤ n) {G : W → ℝ} (hG : IsGradingFunction G) {a b : ℝ}
    (hab : a < b) : rescaledGrading w G a b ∈ gradingFunctionsWithBounds W a b := by
  have hΔG : 0 < G (w (Fin.last n)) - G (w 0) := sub_zero_pos_of_isGradingFunction w hn hG
  have hc : 0 < (b - a) / (G (w (Fin.last n)) - G (w 0)) := div_pos (sub_pos.2 hab) hΔG
  rw [mem_gradingFunctionsWithBounds_fin_iff w]
  refine ⟨?_, by simp, ?_⟩
  · have hlin : rescaledGrading w G a b = fun x ↦
        (b - a) / (G (w (Fin.last n)) - G (w 0)) * G x +
          (a - (b - a) / (G (w (Fin.last n)) - G (w 0)) * G (w 0)) := by
      ext x; rw [rescaledGrading_apply]; ring
    rw [hlin]
    exact hG.const_mul_add hc _
  · rw [rescaledGrading_apply, div_mul_cancel₀ _ hΔG.ne']
    ring

/-- Explicit relative divergence value of `rescaledGrading w G a b` from $G$: for $n \ge 1$, a
grading function $G$, and $a < b$,
$\mathcal{D}(\mathrm{rescaledGrading}(w, G, a, b) \Vert G)\vert_W =
-(b - a) \log\bigl(\frac{b - a}{G(w_n) - G(w_0)}\bigr)$, where the logarithm argument is strictly
positive. -/
theorem chainRelDiv_rescaledGrading {W : Type*} [Preorder W] {n : ℕ} (w : Fin (n + 1) ≃o W)
    (hn : 1 ≤ n) {G : W → ℝ} (hG : IsGradingFunction G) {a b : ℝ} (hab : a < b) :
    chainRelDiv (rescaledGrading w G a b) G =
      - (b - a) * Real.log ((b - a) / (G (w (Fin.last n)) - G (w 0))) := by
  have hΔG : 0 < G (w (Fin.last n)) - G (w 0) := sub_zero_pos_of_isGradingFunction w hn hG
  set c : ℝ := (b - a) / (G (w (Fin.last n)) - G (w 0))
  have hc : 0 < c := div_pos (sub_pos.2 hab) hΔG
  rw [chainRelDiv_eq_sum_fin w]
  have hterm : ∀ i : Fin n,
      Real.log ((rescaledGrading w G a b (w i.succ) - rescaledGrading w G a b (w i.castSucc)) /
          (G (w i.succ) - G (w i.castSucc))) *
        (rescaledGrading w G a b (w i.succ) - rescaledGrading w G a b (w i.castSucc)) =
      c * Real.log c * (G (w i.succ) - G (w i.castSucc)) := fun i ↦ by
    have hgi : 0 < G (w i.succ) - G (w i.castSucc) :=
      sub_pos.2 (hG.strictMono (w.lt_iff_lt.2 Fin.castSucc_lt_succ))
    have hnum : rescaledGrading w G a b (w i.succ) - rescaledGrading w G a b (w i.castSucc) =
        c * (G (w i.succ) - G (w i.castSucc)) := by
      rw [rescaledGrading_apply, rescaledGrading_apply]; ring
    rw [hnum, Real.log_div (mul_pos hc hgi).ne' hgi.ne', Real.log_mul hc.ne' hgi.ne']
    ring
  simp_rw [hterm, ← Finset.mul_sum, sum_fin_succ_sub_castSucc (fun k ↦ G (w k))]
  have hc_mul : c * (G (w (Fin.last n)) - G (w 0)) = b - a := div_mul_cancel₀ _ hΔG.ne'
  linear_combination -Real.log c * hc_mul

/-- **Finite-chain MRDP upper bound**: for $n \ge 1$, a grading function $G$, and any
$F \in \mathrm{gradingFunctionsWithBounds}(W, a, b)$,
$\mathcal{D}(F \Vert G)\vert_W \le
\mathcal{D}(\mathrm{rescaledGrading}(w, G, a, b) \Vert G)\vert_W$. -/
theorem chainRelDiv_le_rescaledGrading {W : Type*} [Preorder W] {n : ℕ} (w : Fin (n + 1) ≃o W)
    (hn : 1 ≤ n) {G : W → ℝ} (hG : IsGradingFunction G) {a b : ℝ} {F : W → ℝ}
    (hF : F ∈ gradingFunctionsWithBounds W a b) :
    chainRelDiv F G ≤ chainRelDiv (rescaledGrading w G a b) G := by
  obtain ⟨hF_gf, hF0, hFn⟩ := (mem_gradingFunctionsWithBounds_fin_iff w).1 hF
  have hab : a < b := by
    simpa [hF0, hFn, sub_pos] using sub_zero_pos_of_isGradingFunction w hn hF_gf
  rw [chainRelDiv_eq_sum_fin w, chainRelDiv_rescaledGrading w hn hG hab]
  have hs : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  have hf_nn : ∀ i ∈ (Finset.univ : Finset (Fin n)), 0 ≤ F (w i.succ) - F (w i.castSucc) :=
    fun i _ ↦ (sub_pos.2 (hF_gf.strictMono (w.lt_iff_lt.2 Fin.castSucc_lt_succ))).le
  have hg_pos : ∀ i ∈ (Finset.univ : Finset (Fin n)), 0 < G (w i.succ) - G (w i.castSucc) :=
    fun i _ ↦ sub_pos.2 (hG.strictMono (w.lt_iff_lt.2 Fin.castSucc_lt_succ))
  have hlogsum := sum_mul_log_div_le hs hf_nn hg_pos
  rw [sum_fin_succ_sub_castSucc (fun k ↦ F (w k)), sum_fin_succ_sub_castSucc (fun k ↦ G (w k)),
    hF0, hFn] at hlogsum
  have hcomm : (∑ i : Fin n, Real.log ((F (w i.succ) - F (w i.castSucc)) /
        (G (w i.succ) - G (w i.castSucc))) * (F (w i.succ) - F (w i.castSucc))) =
      ∑ i : Fin n, (F (w i.succ) - F (w i.castSucc)) *
        Real.log ((F (w i.succ) - F (w i.castSucc)) / (G (w i.succ) - G (w i.castSucc))) :=
    Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  rw [hcomm]
  linarith

/-- **Equality in the finite-chain MRDP bound**: for
$F \in \mathrm{gradingFunctionsWithBounds}(W, a, b)$,
$\mathcal{D}(F \Vert G)\vert_W = \mathcal{D}(\mathrm{rescaledGrading}(w, G, a, b) \Vert G)\vert_W$
if and only if $F = \mathrm{rescaledGrading}(w, G, a, b)$. -/
theorem chainRelDiv_eq_rescaledGrading_iff {W : Type*} [Preorder W] {n : ℕ}
    (w : Fin (n + 1) ≃o W) (hn : 1 ≤ n) {G : W → ℝ} (hG : IsGradingFunction G) {a b : ℝ}
    {F : W → ℝ} (hF : F ∈ gradingFunctionsWithBounds W a b) :
    chainRelDiv F G = chainRelDiv (rescaledGrading w G a b) G ↔
      F = rescaledGrading w G a b := by
  refine ⟨fun heq ↦ ?_, fun h ↦ h ▸ rfl⟩
  obtain ⟨hF_gf, hF0, hFn⟩ := (mem_gradingFunctionsWithBounds_fin_iff w).1 hF
  have hab : a < b := by
    simpa [hF0, hFn, sub_pos] using sub_zero_pos_of_isGradingFunction w hn hF_gf
  have hΔG : 0 < G (w (Fin.last n)) - G (w 0) := sub_zero_pos_of_isGradingFunction w hn hG
  have hs : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  have hf_nn : ∀ i ∈ (Finset.univ : Finset (Fin n)), 0 ≤ F (w i.succ) - F (w i.castSucc) :=
    fun i _ ↦ (sub_pos.2 (hF_gf.strictMono (w.lt_iff_lt.2 Fin.castSucc_lt_succ))).le
  have hg_pos : ∀ i ∈ (Finset.univ : Finset (Fin n)), 0 < G (w i.succ) - G (w i.castSucc) :=
    fun i _ ↦ sub_pos.2 (hG.strictMono (w.lt_iff_lt.2 Fin.castSucc_lt_succ))
  rw [chainRelDiv_eq_sum_fin w, chainRelDiv_rescaledGrading w hn hG hab] at heq
  have hcomm : (∑ i : Fin n, Real.log ((F (w i.succ) - F (w i.castSucc)) /
        (G (w i.succ) - G (w i.castSucc))) * (F (w i.succ) - F (w i.castSucc))) =
      ∑ i : Fin n, (F (w i.succ) - F (w i.castSucc)) *
        Real.log ((F (w i.succ) - F (w i.castSucc)) / (G (w i.succ) - G (w i.castSucc))) :=
    Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  rw [hcomm] at heq
  have hsum_eq : (∑ i : Fin n, (F (w i.succ) - F (w i.castSucc))) *
        Real.log ((∑ i : Fin n, (F (w i.succ) - F (w i.castSucc))) /
          ∑ i : Fin n, (G (w i.succ) - G (w i.castSucc))) =
      ∑ i : Fin n, (F (w i.succ) - F (w i.castSucc)) *
        Real.log ((F (w i.succ) - F (w i.castSucc)) / (G (w i.succ) - G (w i.castSucc))) := by
    rw [sum_fin_succ_sub_castSucc (fun k ↦ F (w k)), sum_fin_succ_sub_castSucc (fun k ↦ G (w k)),
      hF0, hFn]
    linarith
  have hprop := (sum_mul_log_div_eq_iff hs hf_nn hg_pos).1 hsum_eq
  rw [sum_fin_succ_sub_castSucc (fun k ↦ F (w k)), sum_fin_succ_sub_castSucc (fun k ↦ G (w k)),
    hF0, hFn] at hprop
  have h_on_w : ∀ k : Fin (n + 1), F (w k) = rescaledGrading w G a b (w k) := by
    intro k
    induction k using Fin.induction with
    | zero => simp [hF0]
    | succ i ih =>
      have hi := hprop i (Finset.mem_univ i)
      have hinc : F (w i.succ) - F (w i.castSucc) =
          rescaledGrading w G a b (w i.succ) - rescaledGrading w G a b (w i.castSucc) := by
        rw [rescaledGrading_apply, rescaledGrading_apply]
        have := hΔG.ne'
        field_simp
        linarith
      linarith
  ext x
  simpa using h_on_w (w.symm x)

/-- **Unique maximizer characterization for finite-chain MRDP**: among all grading functions on a
nontrivial finite chain $w : \mathrm{Fin}(n + 1) \simeq_o W$ ($n \ge 1$) with endpoint bounds
$a < b$, `rescaledGrading w G a b` is the unique MRDP maximizer relative to $G$. -/
theorem isMaxRelDivGrading_fin_iff {W : Type*} [Preorder W] {n : ℕ} (w : Fin (n + 1) ≃o W)
    (hn : 1 ≤ n) {G : W → ℝ} (hG : IsGradingFunction G) {a b : ℝ} (hab : a < b) {F : W → ℝ} :
    IsMaxRelDivGrading G a b (gradingFunctionsWithBounds W a b) F ↔
      F = rescaledGrading w G a b := by
  have hR_mem := rescaledGrading_mem_gradingFunctionsWithBounds w hn hG hab
  refine ⟨fun ⟨_, hF_mem, hmax⟩ ↦ ?_, fun hEq ↦ ?_⟩
  · exact (chainRelDiv_eq_rescaledGrading_iff w hn hG hF_mem).1
      (le_antisymm (chainRelDiv_le_rescaledGrading w hn hG hF_mem) (hmax _ hR_mem))
  · subst hEq
    exact ⟨fun H hH ↦ ⟨hH, summableChainRelDiv_fin w H G⟩, hR_mem,
      fun H hH ↦ chainRelDiv_le_rescaledGrading w hn hG hH⟩

/-- **Self-maximizer characterization for finite-chain MRDP**: when the reference grading $G$ itself
has endpoint bounds $[a, b]$ on a nontrivial finite chain $w : \mathrm{Fin}(n + 1) \simeq_o W$
($n \ge 1$), $G$ is the unique MRDP maximizer relative to $G$. -/
theorem isMaxRelDivGrading_self_iff {W : Type*} [Preorder W] {n : ℕ} (w : Fin (n + 1) ≃o W)
    (hn : 1 ≤ n) {G : W → ℝ} {a b : ℝ} (hG : G ∈ gradingFunctionsWithBounds W a b) {F : W → ℝ} :
    IsMaxRelDivGrading G a b (gradingFunctionsWithBounds W a b) F ↔ F = G := by
  obtain ⟨hG_gf, hG0, hGn⟩ := (mem_gradingFunctionsWithBounds_fin_iff w).1 hG
  have hab : a < b := by
    simpa [hG0, hGn, sub_pos] using sub_zero_pos_of_isGradingFunction w hn hG_gf
  have hres : rescaledGrading w G a b = G := by
    ext x
    rw [rescaledGrading_apply, hG0, hGn, div_self (sub_pos.2 hab).ne', one_mul, add_sub_cancel]
  rw [isMaxRelDivGrading_fin_iff w hn hG_gf hab, hres]

/-- When $G = \mathrm{finIndexingGrading}(w)$ on $w : \mathrm{Fin}(n + 1) \simeq_o W$ with
nonempty $\mathrm{Fin}\,n$, the MRDP maximizer on $[0, 1]$ coincides with the cumulative
distribution function of `PMF.uniformFintype (Fin n)`. -/
theorem rescaledGrading_finIndexingGrading_eq_finChainCDF_uniform {W : Type*} [LE W] {n : ℕ}
    [Nonempty (Fin n)] (w : Fin (n + 1) ≃o W) :
    rescaledGrading w (finIndexingGrading w) 0 1 = finChainCDF w (PMF.uniformFintype (Fin n)) := by
  ext x
  rw [rescaledGrading_apply, finChainCDF_apply]
  have hcard : ({i : Fin n | i.succ ≤ w.symm x} : Finset (Fin n)).card = (w.symm x).val := by
    have hbij : ({i : Fin n | i.succ ≤ w.symm x} : Finset (Fin n)).map
        ⟨Fin.val, Fin.val_injective⟩ = Finset.range (w.symm x).val := by
      ext m
      simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
        Function.Embedding.coeFn_mk, Finset.mem_range, Fin.le_def, Fin.val_succ]
      refine ⟨by rintro ⟨i, hi, rfl⟩; omega, fun hm ↦ ?_⟩
      have hmn : m < n := by have := (w.symm x).isLt; omega
      exact ⟨⟨m, hmn⟩, hm, rfl⟩
    simpa using congrArg Finset.card hbij
  simp only [finIndexingGrading_apply, w.symm_apply_apply, Fin.val_last, Fin.val_zero,
    Nat.cast_zero, sub_zero, zero_add, PMF.uniformFintype_apply, Fintype.card_fin,
    ENNReal.toReal_inv, ENNReal.toReal_natCast, Finset.sum_const, hcard, nsmul_eq_mul]
  ring

end MaximumRelativeDivergencePrinciple

end InformationTheory
