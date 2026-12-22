module

public import PaperLib.Combinatorics.Hypergraph.WastefulColoring.NibbleExpectation
public import PaperLib.Probability.Concentration.TalagrandCorollaries

/-!
# Certifiable Monomial Decomposition and Talagrand Concentration for Wasteful Coloring

Establishes two-sided Gaussian concentration around expectations for surviving list sizes
`#(survivingList H L ω e)` and punctured surviving color-vertex degrees
`puncturedSurvivingDegree H L ω v γ` on a linear `k`-uniform hypergraph `H` under
`nibbleMeasure H L ℓ D θ`, without any degree truncation or conditioning:

1. **Exact pointwise three-term indicator decompositions**:
   `puncAtom`, `edgeAtom`, `modeSign`, `sum_modeSign_puncAtom_eq`, and `sum_modeSign_edgeAtom_eq`,
   expressing `¬ puncturedVertexForbid` and `¬ edgeOfficiallyColored` as exact signed combinations
   of low-certificate Boolean predicates for every configuration `ω : NibbleConfig H L`.
2. **Certifiability and global Hamming-Lipschitz bounds for `3 ^ k` monomials**:
   every monomial in `#(puncturedSurvivingList H L ω e)` is `2`-Hamming-Lipschitz and
   `(4 * k * ℓ)`-certifiable, and every monomial in `puncturedSurvivingDegree H L ω v γ` is
   `(6 * k ^ 2)`-Hamming-Lipschitz and `(4 * k * ℓ)`-certifiable on the full product space.
3. **Shift-free Talagrand concentration around the expectation**:
   `measureReal_abs_card_puncturedSurvivingList_sub_integral_ge`,
   `measureReal_abs_card_survivingList_sub_integral_ge`, and
   `measureReal_abs_puncturedSurvivingDegree_sub_integral_ge`.

## Main declarations

- `TauCeti.UniformHypergraph.tentRet`, `TauCeti.UniformHypergraph.tentRet_iff`,
  `TauCeti.UniformHypergraph.puncAtom`,
  `TauCeti.UniformHypergraph.edgeAtom`, `TauCeti.UniformHypergraph.modeSign`,
  `TauCeti.UniformHypergraph.sum_modeSign_puncAtom_eq`,
  `TauCeti.UniformHypergraph.sum_modeSign_edgeAtom_eq`.
- `TauCeti.UniformHypergraph.nibbleConcConst`,
  `TauCeti.UniformHypergraph.nibbleConcConst_two_eq`,
  `TauCeti.UniformHypergraph.measureReal_abs_card_puncturedSurvivingList_sub_integral_ge`,
  `TauCeti.UniformHypergraph.measureReal_abs_card_survivingList_sub_integral_ge`,
  `TauCeti.UniformHypergraph.measureReal_abs_puncturedSurvivingDegree_sub_integral_ge`.

## References

* Anish Gupta, *A rate for the average vacancy of uniformly random matchings in linear
  hypergraphs*, arXiv:2609.26133 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace TauCeti.UniformHypergraph

/-! ### 1. Generic Single-Update Lipschitz and Signed-Sum Talagrand Helpers -/

section GenericConcentrationHelpers

private lemma abs_sub_le_mul_hammingDist_of_update {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ i, DecidableEq (α i)] {F : (∀ i, α i) → ℝ} {C : ℝ}
    (hupd : ∀ (x : ∀ i, α i) (c : ι) (z : α c), |F x - F (Function.update x c z)| ≤ C)
    (x y : ∀ i, α i) :
    |F x - F y| ≤ C * (hammingDist x y : ℝ) := by
  suffices hgen : ∀ (D : Finset ι) (x' : ∀ i, α i),
      (∀ i, x' i ≠ y i → i ∈ D) → |F x' - F y| ≤ C * (#D : ℝ) by
    exact hgen (univ.filter fun i ↦ x i ≠ y i) x fun i hi ↦ mem_filter.mpr ⟨mem_univ i, hi⟩
  intro D
  induction D using Finset.induction_on with
  | empty =>
    intro x' hx'
    have hxy : x' = y := funext fun i ↦ by
      by_contra hne
      exact notMem_empty i (hx' i hne)
    rw [hxy, sub_self, abs_zero, card_empty, Nat.cast_zero, mul_zero]
  | @insert c₀ D' hc₀ ih =>
    intro x' hx'
    let x'' := Function.update x' c₀ (y c₀)
    have hx'' : ∀ i, x'' i ≠ y i → i ∈ D' := by
      intro i hne
      dsimp only [x''] at hne
      by_cases hic : i = c₀
      · rw [hic] at hne
        exact (hne (Function.update_self c₀ (y c₀) x')).elim
      · rw [Function.update_of_ne hic] at hne
        rcases mem_insert.mp (hx' i hne) with hEq | hmem
        · exact (hic hEq).elim
        · exact hmem
    have h1 : |F x' - F x''| ≤ C := hupd x' c₀ (y c₀)
    have h2 : |F x'' - F y| ≤ C * (#D' : ℝ) := ih x'' hx''
    have htri := abs_sub_le (F x') (F x'') (F y)
    rw [card_insert_of_notMem hc₀, Nat.cast_add, Nat.cast_one]
    linarith

private lemma measureReal_abs_sub_integral_ge_of_isCertifiable {ι : Type*} [Fintype ι]
    {α : ι → Type*} [∀ i, MeasurableSpace (α i)] [∀ i, Countable (α i)]
    [∀ i, MeasurableSingletonClass (α i)] [∀ i, StandardBorelSpace (α i)]
    [∀ i, DecidableEq (α i)] (μ : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)]
    {F : (∀ i, α i) → ℝ} {c_lip ψ₀ : ℝ} (hc : 0 < c_lip) (hψ : 0 < ψ₀)
    (hlip : ∀ x y, |F x - F y| ≤ c_lip * (hammingDist x y : ℝ))
    (hcert : IsCertifiable F (fun _ ↦ ψ₀)) {s : ℝ} (hs : 0 ≤ s) :
    (Measure.pi μ).real {x | s ≤ |F x - ∫ y, F y ∂(Measure.pi μ)|} ≤
      Real.exp 16 * Real.exp (-(s ^ 2) / (16 * c_lip ^ 2 * ψ₀)) := by
  have hF_meas : Measurable F := fun t _ ↦ (Set.to_countable (F ⁻¹' t)).measurableSet
  obtain ⟨M, hM⟩ := exists_isMedian (Measure.pi μ) hF_meas
  set v : ℝ := 4 * c_lip ^ 2 * ψ₀
  have hv_pos : 0 < v := by positivity
  have hmed_tail : ∀ u ≥ 0,
      (Measure.pi μ).real {x | u ≤ |F x - M|} ≤ 4 * Real.exp (-(u ^ 2) / v) := by
    intro u hu
    have hup := talagrand_certifiable_median_upper_tail μ hF_meas hc hlip hcert hM hu hψ
    have hlo := talagrand_certifiable_median_lower_tail μ hF_meas hc hlip hcert hM hu hψ
    have hsub : {x | u ≤ |F x - M|} ⊆ {x | M + u ≤ F x} ∪ {x | F x ≤ M - u} := fun x hx ↦
      (le_abs.mp (show u ≤ |F x - M| from hx)).imp (fun h ↦ show M + u ≤ F x by linarith)
        (fun h ↦ show F x ≤ M - u by linarith)
    have hun := (measureReal_mono (μ := Measure.pi μ) hsub).trans (measureReal_union_le _ _)
    dsimp only [v]
    linarith
  have hmean := measureReal_abs_sub_integral_ge_le_of_gaussian_median_tail hF_meas
    (by norm_num : (0 : ℝ) < 4) hv_pos hmed_tail hs
  have h4v : 4 * v = 16 * c_lip ^ 2 * ψ₀ := by
    dsimp only [v]
    ring
  rw [h4v] at hmean
  refine hmean.trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)
  refine max_le ?_ ?_
  · have h1 : (4 : ℝ) ≤ 16 + 1 := by norm_num
    exact h1.trans (Real.add_one_le_exp 16)
  · refine Real.exp_le_exp.mpr ?_
    have hpi : Real.pi ≤ 4 := Real.pi_le_four
    linarith

private lemma measureReal_abs_signedSum_sub_integral_ge_le {ι κ : Type*} [Fintype ι] [Fintype κ]
    [Nonempty κ] {α : ι → Type*} [∀ i, MeasurableSpace (α i)] [∀ i, Countable (α i)]
    [∀ i, MeasurableSingletonClass (α i)] [∀ i, StandardBorelSpace (α i)]
    [∀ i, DecidableEq (α i)] (μ : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)]
    {Z : (∀ i, α i) → ℝ} (sgn : κ → ℝ) (F : κ → (∀ i, α i) → ℝ)
    (hsgn : ∀ m : κ, |sgn m| ≤ 1)
    (hZ_eq : ∀ x, Z x = ∑ m : κ, sgn m * F m x)
    (hF_bdd : ∀ m : κ, ∃ B : ℝ, ∀ x, |F m x| ≤ B)
    {c_lip ψ₀ : ℝ} (hc : 0 < c_lip) (hψ : 0 < ψ₀)
    (hlip : ∀ m x y, |F m x - F m y| ≤ c_lip * (hammingDist x y : ℝ))
    (hcert : ∀ m, IsCertifiable (F m) (fun _ ↦ ψ₀)) {s : ℝ} (hs : 0 ≤ s) :
    (Measure.pi μ).real {x | s ≤ |Z x - ∫ y, Z y ∂(Measure.pi μ)|} ≤
      (Fintype.card κ : ℝ) * Real.exp 16 *
        Real.exp (-(s ^ 2) / (16 * (Fintype.card κ : ℝ) ^ 2 * c_lip ^ 2 * ψ₀)) := by
  let P := Measure.pi μ
  let N : ℕ := Fintype.card κ
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hF_int : ∀ m : κ, Integrable (F m) P := by
    intro m
    obtain ⟨B, hB⟩ := hF_bdd m
    exact Integrable.of_bound
      (show Measurable (F m) from
        fun t _ ↦ (Set.to_countable (F m ⁻¹' t)).measurableSet).aestronglyMeasurable B
      (Filter.Eventually.of_forall fun x ↦ by simpa [Real.norm_eq_abs] using hB x)
  have hZ_int_eq : ∫ y, Z y ∂P = ∑ m : κ, sgn m * ∫ y, F m y ∂P := by
    rw [show Z = fun y ↦ ∑ m : κ, sgn m * F m y from funext hZ_eq]
    refine (integral_finset_sum univ fun m _ ↦ (hF_int m).const_mul (sgn m)).trans ?_
    exact Finset.sum_congr rfl fun m _ ↦ integral_const_mul (sgn m) (F m)
  have hsub_union : {x | s ≤ |Z x - ∫ y, Z y ∂P|} ⊆
      ⋃ m : κ, {x | s / (N : ℝ) ≤ |F m x - ∫ y, F m y ∂P|} := by
    intro x hx
    dsimp only [Set.mem_ofPred_eq] at hx
    by_contra hnone
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_le] at hnone
    have hpt_le : |Z x - ∫ y, Z y ∂P| ≤ ∑ m : κ, |F m x - ∫ y, F m y ∂P| := by
      rw [hZ_eq x, hZ_int_eq, ← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m _ ↦ ?_)
      rw [← mul_sub, abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) (hsgn m)
    have hsum_lt : ∑ m : κ, |F m x - ∫ y, F m y ∂P| < ∑ _m : κ, (s / (N : ℝ)) :=
      Finset.sum_lt_sum_of_nonempty univ_nonempty fun m _ ↦ hnone m
    rw [Finset.sum_const, card_univ, nsmul_eq_mul, mul_div_cancel₀ _ hN_pos.ne'] at hsum_lt
    linarith
  have hunion_le : P.real {x | s ≤ |Z x - ∫ y, Z y ∂P|} ≤
      ∑ m ∈ (univ : Finset κ), P.real {x | s / (N : ℝ) ≤ |F m x - ∫ y, F m y ∂P|} :=
    (measureReal_mono hsub_union (measure_ne_top P _)).trans (measureReal_iUnion_fintype_le _)
  have heach : ∀ m ∈ (univ : Finset κ),
      P.real {x | s / (N : ℝ) ≤ |F m x - ∫ y, F m y ∂P|} ≤
        Real.exp 16 * Real.exp (-(s ^ 2) / (16 * (N : ℝ) ^ 2 * c_lip ^ 2 * ψ₀)) := by
    intro m _
    have h1 := measureReal_abs_sub_integral_ge_of_isCertifiable μ hc hψ (hlip m) (hcert m)
      (div_nonneg hs hN_pos.le)
    refine h1.trans_eq ?_
    congr 2
    field_simp [hN_pos.ne', hc.ne', hψ.ne']
  calc P.real {x | s ≤ |Z x - ∫ y, Z y ∂P|}
      ≤ ∑ m ∈ (univ : Finset κ), P.real {x | s / (N : ℝ) ≤ |F m x - ∫ y, F m y ∂P|} := hunion_le
    _ ≤ ∑ _m ∈ (univ : Finset κ),
          (Real.exp 16 * Real.exp (-(s ^ 2) / (16 * (N : ℝ) ^ 2 * c_lip ^ 2 * ψ₀))) :=
        sum_le_sum heach
    _ = (N : ℝ) * Real.exp 16 *
          Real.exp (-(s ^ 2) / (16 * (N : ℝ) ^ 2 * c_lip ^ 2 * ψ₀)) := by
        rw [sum_const, card_univ, nsmul_eq_mul]
        ring

end GenericConcentrationHelpers

/-! ### 2. Exact Three-Term Atomic Indicator Decompositions -/

section AtomicDecompositions

variable {k : ℕ} {V : Type*} [DecidableEq V]

/-- Tentative choice and retention coin simultaneously hold for `(g, γ)` in `ω`. -/
def tentRet (H : UniformHypergraph k V) (L : Finset V → Finset ℕ)
    (ω : NibbleConfig H L) (g : Finset V) (γ : ℕ) : Prop :=
  tentativeChoice ω g = some γ ∧ retCoin ω g γ = true

/-- Three-mode sign `(+1, -1, +1)` on `Fin 3`. -/
def modeSign : Fin 3 → ℝ
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => -1
  | ⟨2, _⟩ => 1

/-- `|modeSign s| ≤ 1` for every `s : Fin 3`. -/
theorem abs_modeSign_le_one (s : Fin 3) : |modeSign s| ≤ 1 := by
  fin_cases s
  · simp [modeSign]
  · simp [modeSign]
  · simp [modeSign]

/-- Atomic punctured vertex-color predicates (`s : Fin 3`) for `(e, u, γ)`:
`0`: `phantomCoin ω u γ = false`, `1`: plus witness `g`, `2`: plus blocking neighbor `h`. -/
def puncAtom (H : UniformHypergraph k V) (L : Finset V → Finset ℕ)
    (ω : NibbleConfig H L) (e : Finset V) (u : V) (γ : ℕ) : Fin 3 → Prop
  | ⟨0, _⟩ => phantomCoin ω u γ = false
  | ⟨1, _⟩ => phantomCoin ω u γ = false ∧
      ∃ g ∈ (H.colorIncEdges L u γ).erase e, tentRet H L ω g γ
  | ⟨2, _⟩ => phantomCoin ω u γ = false ∧
      ∃ g ∈ (H.colorIncEdges L u γ).erase e, ∃ h ∈ H.colorConflictNeighbors L g γ,
        tentRet H L ω g γ ∧ tentativeChoice ω h = some γ

/-- Atomic edge-coloring predicates (`r : Fin 3`) for hyperedge `f`:
- `0`: `True`,
- `1`: `f ∈ H.edges` and some `δ ∈ L f` has `tentRet H L ω f δ`,
- `2`: `f ∈ H.edges` and some `δ ∈ L f` and `h ∈ H.colorConflictNeighbors L f δ` satisfy
  `tentRet H L ω f δ ∧ tentativeChoice ω h = some δ`. -/
def edgeAtom (H : UniformHypergraph k V) (L : Finset V → Finset ℕ)
    (ω : NibbleConfig H L) (f : Finset V) : Fin 3 → Prop
  | ⟨0, _⟩ => True
  | ⟨1, _⟩ => f ∈ H.edges ∧ ∃ δ ∈ L f, tentRet H L ω f δ
  | ⟨2, _⟩ => f ∈ H.edges ∧ ∃ δ ∈ L f, ∃ h ∈ H.colorConflictNeighbors L f δ,
      tentRet H L ω f δ ∧ tentativeChoice ω h = some δ

/-- Non-classical real indicator `{_x : Unit | P}.indicator 1 ()`. -/
noncomputable def propInd (P : Prop) : ℝ :=
  ({_x : Unit | P}).indicator (1 : Unit → ℝ) ()

private lemma propInd_true {P : Prop} (h : P) : propInd P = 1 := by
  have hm : () ∈ ({_x : Unit | P} : Set Unit) := h
  simp [propInd, Set.indicator_of_mem hm]

private lemma propInd_false {P : Prop} (h : ¬ P) : propInd P = 0 := by
  have hm : () ∉ ({_x : Unit | P} : Set Unit) := h
  simp [propInd, Set.indicator_of_notMem hm]

private lemma propInd_nonneg (P : Prop) : 0 ≤ propInd P := by
  by_cases h : P
  · rw [propInd_true h]
    norm_num
  · rw [propInd_false h]

private lemma propInd_le_one (P : Prop) : propInd P ≤ 1 := by
  by_cases h : P
  · rw [propInd_true h]
  · rw [propInd_false h]
    norm_num

private lemma propInd_iff {P Q : Prop} (h : P ↔ Q) : propInd P = propInd Q := by
  by_cases hP : P
  · rw [propInd_true hP, propInd_true (h.mp hP)]
  · rw [propInd_false hP, propInd_false fun hQ ↦ hP (h.mpr hQ)]

private lemma card_filter_eq_sum_propInd {α : Type*} (A : Finset α) (P : α → Prop)
    (d : DecidablePred P) :
    (#(@Finset.filter α P d A) : ℝ) = ∑ x ∈ A, propInd (P x) := by
  rw [@Finset.card_filter α _ d A, Nat.cast_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases h : P x
  · rw [propInd_true h, @ite_eq_left_iff _ _ (d x) _ _ |>.mpr fun h' ↦ (h' h).elim, Nat.cast_one]
  · rw [propInd_false h, @ite_eq_right_iff _ _ (d x) _ _ |>.mpr fun h' ↦ (h h').elim, Nat.cast_zero]

private lemma propInd_and (P Q : Prop) : propInd (P ∧ Q) = propInd P * propInd Q := by
  by_cases hP : P
  · by_cases hQ : Q
    · rw [propInd_true ⟨hP, hQ⟩, propInd_true hP, propInd_true hQ, mul_one]
    · rw [propInd_false (fun h ↦ hQ h.2), propInd_false hQ, mul_zero]
  · rw [propInd_false (fun h ↦ hP h.1), propInd_false hP, zero_mul]

private lemma prod_propInd {ι : Type*} (S : Finset ι) (P : ι → Prop) :
    ∏ i ∈ S, propInd (P i) = propInd (∀ i ∈ S, P i) := by
  classical
  induction S using Finset.induction_on with
  | empty => rw [prod_empty, propInd_true (by simp)]
  | @insert a T ha ih =>
    rw [prod_insert ha, ih, ← propInd_and]
    exact propInd_iff ⟨fun h i hi ↦ (mem_insert.mp hi).elim (· ▸ h.1) (h.2 i),
      fun h ↦ ⟨h a (mem_insert_self a T), fun i hi ↦ h i (mem_insert_of_mem hi)⟩⟩

/-- **Exact pointwise three-term identity for `¬ puncturedVertexForbid`**:
for every configuration `ω`, hyperedge `e`, vertex `u`, and color `γ`,
`∑ s : Fin 3, modeSign s * propInd (puncAtom H L ω e u γ s) =
  propInd (¬ puncturedVertexForbid H L ω e u γ)`. -/
theorem sum_modeSign_puncAtom_eq (H : UniformHypergraph k V) (L : Finset V → Finset ℕ)
    (ω : NibbleConfig H L) (e : Finset V) (u : V) (γ : ℕ) :
    ∑ s : Fin 3, modeSign s * propInd (puncAtom H L ω e u γ s) =
      propInd (¬ puncturedVertexForbid H L ω e u γ) := by
  rw [Fin.sum_univ_three]
  have hm0 : modeSign 0 = 1 := rfl
  have hm1 : modeSign 1 = -1 := rfl
  have hm2 : modeSign 2 = 1 := rfl
  rw [hm0, hm1, hm2]
  cases hph : phantomCoin ω u γ
  · have ha0 : puncAtom H L ω e u γ 0 := hph
    rw [propInd_true ha0]
    let F' := (H.colorIncEdges L u γ).erase e
    let M := @Finset.filter (Finset V) (fun g ↦ tentRet H L ω g γ) (Classical.decPred _) F'
    have hmem_M : ∀ {g : Finset V}, g ∈ M ↔ g ∈ F' ∧ tentRet H L ω g γ := fun {g} ↦
      @Finset.mem_filter (Finset V) _ (Classical.decPred _) F' g
    rcases lt_trichotomy #M 1 with h0 | h1 | h2
    · have hM_emp : M = ∅ := card_eq_zero.mp (by omega)
      have hn1 : ¬ puncAtom H L ω e u γ 1 := by
        rintro ⟨_, g, hgF, htr⟩
        exact notMem_empty g (hM_emp ▸ hmem_M.mpr ⟨hgF, htr⟩)
      have hn2 : ¬ puncAtom H L ω e u γ 2 := by
        rintro ⟨_, g, hgF, _, _, htr, _⟩
        exact notMem_empty g (hM_emp ▸ hmem_M.mpr ⟨hgF, htr⟩)
      have hnf : ¬ puncturedVertexForbid H L ω e u γ := by
        rintro (⟨g, hgF, hret⟩ | hph_t)
        · exact notMem_empty g (hM_emp ▸ hmem_M.mpr ⟨hgF, hret.2.2.1, hret.2.2.2.1⟩)
        · rw [hph] at hph_t
          exact Bool.false_ne_true hph_t
      rw [propInd_false hn1, propInd_false hn2, propInd_true hnf]
      ring
    · obtain ⟨g₀, hg₀M⟩ := card_eq_one.mp h1
      have hg₀_spec : g₀ ∈ F' ∧ tentRet H L ω g₀ γ := hmem_M.mp (hg₀M ▸ mem_singleton_self g₀)
      have ha1 : puncAtom H L ω e u γ 1 := ⟨hph, g₀, hg₀_spec.1, hg₀_spec.2⟩
      rw [propInd_true ha1]
      rcases mem_colorIncEdges_iff.mp (mem_erase.mp hg₀_spec.1).2 with ⟨hg₀H, _, hγg₀⟩
      by_cases hblk : ∃ h ∈ H.colorConflictNeighbors L g₀ γ, tentativeChoice ω h = some γ
      · rcases hblk with ⟨h, hhnbr, hhtent⟩
        have ha2 : puncAtom H L ω e u γ 2 := ⟨hph, g₀, hg₀_spec.1, h, hhnbr, hg₀_spec.2, hhtent⟩
        have hnf : ¬ puncturedVertexForbid H L ω e u γ := by
          rintro (⟨g, hgF, hret⟩ | hph_t)
          · have hg_eq : g = g₀ := mem_singleton.mp (hg₀M ▸ hmem_M.mpr
              ⟨hgF, hret.2.2.1, hret.2.2.2.1⟩)
            rw [hg_eq] at hret
            exact hret.2.2.2.2 h hhnbr hhtent
          · rw [hph] at hph_t
            exact Bool.false_ne_true hph_t
        rw [propInd_true ha2, propInd_true hnf]
        ring
      · push Not at hblk
        have hn2 : ¬ puncAtom H L ω e u γ 2 := by
          rintro ⟨_, g, hgF, h, hhnbr, htr, hhtent⟩
          have hg_eq : g = g₀ := mem_singleton.mp (hg₀M ▸ hmem_M.mpr ⟨hgF, htr⟩)
          rw [hg_eq] at hhnbr
          exact hblk h hhnbr hhtent
        have hf_true : ¬ ¬ puncturedVertexForbid H L ω e u γ := by
          intro hnf
          apply hnf
          exact Or.inl ⟨g₀, hg₀_spec.1, hg₀H, hγg₀, hg₀_spec.2.1, hg₀_spec.2.2, hblk⟩
        rw [propInd_false hn2, propInd_false hf_true]
        ring
    · obtain ⟨g₁, hg₁M, g₂, hg₂M, hne12⟩ := Finset.one_lt_card.mp h2
      rcases hmem_M.mp hg₁M with ⟨hg₁F, htr₁⟩
      rcases hmem_M.mp hg₂M with ⟨hg₂F, htr₂⟩
      rcases mem_colorIncEdges_iff.mp (mem_erase.mp hg₁F).2 with ⟨_, hu₁, _⟩
      rcases mem_colorIncEdges_iff.mp (mem_erase.mp hg₂F).2 with ⟨hg₂H, hu₂, hγ₂⟩
      have hg₂_nbr : g₂ ∈ H.colorConflictNeighbors L g₁ γ :=
        mem_colorConflictNeighbors_iff.mpr ⟨hg₂H, hne12.symm, not_disjoint_iff.mpr ⟨u, hu₁, hu₂⟩,
          hγ₂⟩
      have ha1 : puncAtom H L ω e u γ 1 := ⟨hph, g₁, hg₁F, htr₁⟩
      have ha2 : puncAtom H L ω e u γ 2 := ⟨hph, g₁, hg₁F, g₂, hg₂_nbr, htr₁, htr₂.1⟩
      have hnf : ¬ puncturedVertexForbid H L ω e u γ := by
        rintro (⟨g, hgF, hret⟩ | hph_t)
        · have hu_g : u ∈ g := (mem_colorIncEdges_iff.mp (mem_erase.mp hgF).2).2.1
          by_cases hgg₁ : g = g₁
          · rw [hgg₁] at hret
            exact hret.2.2.2.2 g₂ hg₂_nbr htr₂.1
          · rcases mem_colorIncEdges_iff.mp (mem_erase.mp hg₁F).2 with ⟨hg₁H, _, hγ₁⟩
            have hg₁_nbr : g₁ ∈ H.colorConflictNeighbors L g γ :=
              mem_colorConflictNeighbors_iff.mpr ⟨hg₁H, Ne.symm hgg₁,
                not_disjoint_iff.mpr ⟨u, hu_g, hu₁⟩, hγ₁⟩
            exact hret.2.2.2.2 g₁ hg₁_nbr htr₁.1
        · rw [hph] at hph_t
          exact Bool.false_ne_true hph_t
      rw [propInd_true ha1, propInd_true ha2, propInd_true hnf]
      ring
  · have hn0 : ¬ puncAtom H L ω e u γ 0 := by
      change ¬ (phantomCoin ω u γ = false)
      rw [hph]
      decide
    have hn1 : ¬ puncAtom H L ω e u γ 1 := fun h ↦ hn0 h.1
    have hn2 : ¬ puncAtom H L ω e u γ 2 := fun h ↦ hn0 h.1
    have hnnf : ¬ ¬ puncturedVertexForbid H L ω e u γ := fun hnf ↦ hnf (Or.inr hph)
    rw [propInd_false hn0, propInd_false hn1, propInd_false hn2, propInd_false hnnf]
    ring

/-- **Exact pointwise three-term identity for `¬ edgeOfficiallyColored`**:
for every configuration `ω` and hyperedge `f`,
`∑ r : Fin 3, modeSign r * propInd (edgeAtom H L ω f r) =
  propInd (¬ edgeOfficiallyColored H L ω f)`. -/
theorem sum_modeSign_edgeAtom_eq (H : UniformHypergraph k V) (L : Finset V → Finset ℕ)
    (ω : NibbleConfig H L) (f : Finset V) :
    ∑ r : Fin 3, modeSign r * propInd (edgeAtom H L ω f r) =
      propInd (¬ edgeOfficiallyColored H L ω f) := by
  rw [Fin.sum_univ_three]
  have hm0 : modeSign 0 = 1 := rfl
  have hm1 : modeSign 1 = -1 := rfl
  have hm2 : modeSign 2 = 1 := rfl
  rw [hm0, hm1, hm2, propInd_true (show edgeAtom H L ω f 0 from trivial)]
  by_cases hf : f ∈ H.edges
  · by_cases hex : ∃ δ ∈ L f, tentRet H L ω f δ
    · rcases hex with ⟨δ₀, hδ₀L, htr₀⟩
      have ha1 : edgeAtom H L ω f 1 := ⟨hf, δ₀, hδ₀L, htr₀⟩
      rw [propInd_true ha1]
      by_cases hblk : ∃ h ∈ H.colorConflictNeighbors L f δ₀, tentativeChoice ω h = some δ₀
      · rcases hblk with ⟨h, hhnbr, hhtent⟩
        have ha2 : edgeAtom H L ω f 2 := ⟨hf, δ₀, hδ₀L, h, hhnbr, htr₀, hhtent⟩
        have hncol : ¬ edgeOfficiallyColored H L ω f := by
          rintro ⟨δ, _, hret⟩
          have hEq : δ = δ₀ := Option.some.inj (hret.2.2.1.symm.trans htr₀.1)
          rw [hEq] at hret
          exact hret.2.2.2.2 h hhnbr hhtent
        rw [propInd_true ha2, propInd_true hncol]
        ring
      · push Not at hblk
        have hn2 : ¬ edgeAtom H L ω f 2 := by
          rintro ⟨_, δ, _, h, hhnbr, htr, hhtent⟩
          have hEq : δ = δ₀ := Option.some.inj (htr.1.symm.trans htr₀.1)
          rw [hEq] at hhnbr hhtent
          exact hblk h hhnbr hhtent
        have hnncol : ¬ ¬ edgeOfficiallyColored H L ω f := fun hn ↦
          hn ⟨δ₀, hδ₀L, hf, hδ₀L, htr₀.1, htr₀.2, hblk⟩
        rw [propInd_false hn2, propInd_false hnncol]
        ring
    · have hn1 : ¬ edgeAtom H L ω f 1 := fun h ↦ hex h.2
      have hn2 : ¬ edgeAtom H L ω f 2 := by
        rintro ⟨_, δ, hδ, _, _, htr, _⟩
        exact hex ⟨δ, hδ, htr⟩
      have hncol : ¬ edgeOfficiallyColored H L ω f := by
        rintro ⟨δ, hδ, hret⟩
        exact hex ⟨δ, hδ, hret.2.2.1, hret.2.2.2.1⟩
      rw [propInd_false hn1, propInd_false hn2, propInd_true hncol]
      ring
  · have hn1 : ¬ edgeAtom H L ω f 1 := fun h ↦ hf h.1
    have hn2 : ¬ edgeAtom H L ω f 2 := fun h ↦ hf h.1
    have hncol : ¬ edgeOfficiallyColored H L ω f := by
      rintro ⟨_, _, hret⟩
      exact hf hret.1
    rw [propInd_false hn1, propInd_false hn2, propInd_true hncol]
    ring

end AtomicDecompositions

/-! ### 3. Certifiability and Single-Update Lipschitz Bounds for Monomials -/

section MonomialLipschitzAndCertifiable

variable {k : ℕ} {V : Type*} [DecidableEq V]

private lemma isCertifiable_sum_propInd {ι β : Type*} {α : ι → Type*}
    (A : Finset β) (P : (∀ i, α i) → β → Prop) {m ℓ : ℕ} (hA : #A ≤ ℓ)
    (hP : ∀ (ω : ∀ i, α i) (x : β), x ∈ A → P ω x →
      ∃ J : Finset ι, #J ≤ m ∧ ∀ y : ∀ i, α i, (∀ c ∈ J, y c = ω c) → P y x) :
    IsCertifiable (fun ω : ∀ i, α i ↦ ∑ x ∈ A, propInd (P ω x))
      (fun _ ↦ (m : ℝ) * (ℓ : ℝ)) := by
  classical
  rw [isCertifiable_def]
  intro ω r hr
  by_cases hr0 : r ≤ 0
  · refine ⟨∅, by simpa using mul_nonneg (Nat.cast_nonneg m) (Nat.cast_nonneg ℓ),
      fun y _ ↦ hr0.trans ?_⟩
    exact Finset.sum_nonneg fun _ _ ↦ propInd_nonneg _
  · let S_true := A.filter fun x ↦ P ω x
    have hval_ω : ∑ x ∈ A, propInd (P ω x) = (#S_true : ℝ) :=
      (card_filter_eq_sum_propInd A (P ω) _).symm
    have hcert_x : ∀ x : ↥S_true,
        ∃ J : Finset ι, #J ≤ m ∧ ∀ y : ∀ i, α i, (∀ c ∈ J, y c = ω c) → P y x.val :=
      fun x ↦ hP ω x.val (mem_filter.mp x.property).1 (mem_filter.mp x.property).2
    choose J_fn hJ_c hJ_s using hcert_x
    let J_all : Finset ι := S_true.attach.biUnion J_fn
    have hJ_le : #J_all ≤ m * ℓ := by
      calc #J_all ≤ ∑ x ∈ S_true.attach, #(J_fn x) := card_biUnion_le
        _ ≤ ∑ _x ∈ S_true.attach, m := sum_le_sum fun x _ ↦ hJ_c x
        _ = #S_true * m := by rw [sum_const, card_attach, smul_eq_mul]
        _ ≤ ℓ * m := Nat.mul_le_mul_right m ((card_filter_le _ _).trans hA)
        _ = m * ℓ := Nat.mul_comm _ _
    refine ⟨J_all, by exact_mod_cast hJ_le, fun y hy ↦ ?_⟩
    have hy_ge : (#S_true : ℝ) ≤ ∑ x ∈ A, propInd (P y x) := by
      calc (#S_true : ℝ) = ∑ _x ∈ S_true, (1 : ℝ) := by rw [sum_const, nsmul_eq_mul, mul_one]
        _ ≤ ∑ x ∈ S_true, propInd (P y x) := sum_le_sum fun x hxS ↦ by
            rw [propInd_true (hJ_s ⟨x, hxS⟩ y fun c hc ↦
              hy c (mem_biUnion.mpr ⟨⟨x, hxS⟩, mem_attach _ _, hc⟩))]
        _ ≤ ∑ x ∈ A, propInd (P y x) :=
            sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ ↦ propInd_nonneg _
    linarith [hval_ω]

private lemma exists_cert_puncAtom {H : UniformHypergraph k V} {L : Finset V → Finset ℕ}
    {ω : NibbleConfig H L} {e : Finset V} {u : V} {γ : ℕ} {s : Fin 3}
    (hs : puncAtom H L ω e u γ s) :
    ∃ J : Finset (NibbleCoord H L), #J ≤ 4 ∧
      ∀ y : NibbleConfig H L, (∀ c ∈ J, y c = ω c) → puncAtom H L y e u γ s := by
  have hph_cert : ∀ hph : phantomCoin ω u γ = false,
      ∃ J₀ : Finset (NibbleCoord H L), #J₀ ≤ 1 ∧
        ∀ y : NibbleConfig H L, (∀ c ∈ J₀, y c = ω c) → phantomCoin y u γ = false := by
    intro hph
    by_cases hγP : γ ∈ nibblePalette H L
    · refine ⟨{Sum.inr (Sum.inr (u, ⟨γ, hγP⟩))}, by simp, fun y hy ↦ ?_⟩
      simpa [phantomCoin_of_mem _ u hγP, hy _ (mem_singleton_self _)] using hph
    · refine ⟨∅, by simp, fun y _ ↦ ?_⟩
      rw [phantomCoin_def, dite_eq_right_iff.mpr fun h ↦ (hγP h).elim]
  fin_cases s
  · obtain ⟨J₀, hJ₀_c, hJ₀_s⟩ := hph_cert hs
    exact ⟨J₀, hJ₀_c.trans (by decide), hJ₀_s⟩
  · rcases hs with ⟨hph, g, hgF, htent, hret⟩
    obtain ⟨J₀, hJ₀_c, hJ₀_s⟩ := hph_cert hph
    rcases mem_colorIncEdges_iff.mp (mem_erase.mp hgF).2 with ⟨hgH, _, hγg⟩
    have hγP : γ ∈ nibblePalette H L := subset_nibblePalette_of_mem hgH hγg
    refine ⟨insert (Sum.inl ⟨g, hgH⟩) (insert (Sum.inr (Sum.inl (⟨g, hgH⟩, ⟨γ, hγP⟩))) J₀),
      ?_, fun y hy ↦ ?_⟩
    · have h1 := card_insert_le (Sum.inl ⟨g, hgH⟩)
        (insert (Sum.inr (Sum.inl (⟨g, hgH⟩, ⟨γ, hγP⟩))) J₀)
      have h2 := card_insert_le (Sum.inr (Sum.inl (⟨g, hgH⟩, ⟨γ, hγP⟩)) : NibbleCoord H L) J₀
      omega
    · refine ⟨hJ₀_s y fun c hc ↦ hy c (mem_insert_of_mem (mem_insert_of_mem hc)), g, hgF, ?_, ?_⟩
      · rwa [tentativeChoice_of_mem y hgH, hy _ (mem_insert_self _ _),
          ← tentativeChoice_of_mem ω hgH]
      · rwa [retCoin_of_mem y hgH hγP, hy _ (mem_insert_of_mem (mem_insert_self _ _)),
          ← retCoin_of_mem ω hgH hγP]
  · rcases hs with ⟨hph, g, hgF, h, hhnbr, ⟨htent_g, hret_g⟩, htent_h⟩
    obtain ⟨J₀, hJ₀_c, hJ₀_s⟩ := hph_cert hph
    rcases mem_colorIncEdges_iff.mp (mem_erase.mp hgF).2 with ⟨hgH, _, hγg⟩
    have hhH : h ∈ H.edges := (mem_colorConflictNeighbors_iff.mp hhnbr).1
    have hγP : γ ∈ nibblePalette H L := subset_nibblePalette_of_mem hgH hγg
    refine ⟨insert (Sum.inl ⟨g, hgH⟩)
      (insert (Sum.inr (Sum.inl (⟨g, hgH⟩, ⟨γ, hγP⟩))) (insert (Sum.inl ⟨h, hhH⟩) J₀)),
      ?_, fun y hy ↦ ?_⟩
    · have h1 := card_insert_le (Sum.inl ⟨g, hgH⟩)
        (insert (Sum.inr (Sum.inl (⟨g, hgH⟩, ⟨γ, hγP⟩))) (insert (Sum.inl ⟨h, hhH⟩) J₀))
      have h2 := card_insert_le (Sum.inr (Sum.inl (⟨g, hgH⟩, ⟨γ, hγP⟩)))
        (insert (Sum.inl ⟨h, hhH⟩) J₀)
      have h3 := card_insert_le (Sum.inl ⟨h, hhH⟩ : NibbleCoord H L) J₀
      omega
    · refine ⟨hJ₀_s y fun c hc ↦
          hy c (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem hc))),
        g, hgF, h, hhnbr, ⟨?_, ?_⟩, ?_⟩
      · rwa [tentativeChoice_of_mem y hgH, hy _ (mem_insert_self _ _),
          ← tentativeChoice_of_mem ω hgH]
      · rwa [retCoin_of_mem y hgH hγP, hy _ (mem_insert_of_mem (mem_insert_self _ _)),
          ← retCoin_of_mem ω hgH hγP]
      · rwa [tentativeChoice_of_mem y hhH,
          hy _ (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _))),
          ← tentativeChoice_of_mem ω hhH]

private lemma exists_cert_edgeAtom {H : UniformHypergraph k V} {L : Finset V → Finset ℕ}
    {ω : NibbleConfig H L} {f : Finset V} {r : Fin 3} (hr : edgeAtom H L ω f r) :
    ∃ J : Finset (NibbleCoord H L), #J ≤ 4 ∧
      ∀ y : NibbleConfig H L, (∀ c ∈ J, y c = ω c) → edgeAtom H L y f r := by
  fin_cases r
  · exact ⟨∅, by simp, fun _ _ ↦ trivial⟩
  · rcases hr with ⟨hf, δ, hδL, htent, hret⟩
    have hδP : δ ∈ nibblePalette H L := subset_nibblePalette_of_mem hf hδL
    refine ⟨{Sum.inl ⟨f, hf⟩, Sum.inr (Sum.inl (⟨f, hf⟩, ⟨δ, hδP⟩))},
      (card_insert_le _ _).trans (by simp), fun y hy ↦ ⟨hf, δ, hδL, ?_, ?_⟩⟩
    · rwa [tentativeChoice_of_mem y hf, hy _ (mem_insert_self _ _), ← tentativeChoice_of_mem ω hf]
    · rwa [retCoin_of_mem y hf hδP, hy _ (mem_insert_of_mem (mem_singleton_self _)),
        ← retCoin_of_mem ω hf hδP]
  · rcases hr with ⟨hf, δ, hδL, h, hhnbr, ⟨htent_f, hret_f⟩, htent_h⟩
    have hhH : h ∈ H.edges := (mem_colorConflictNeighbors_iff.mp hhnbr).1
    have hδP : δ ∈ nibblePalette H L := subset_nibblePalette_of_mem hf hδL
    refine ⟨{Sum.inl ⟨f, hf⟩, Sum.inr (Sum.inl (⟨f, hf⟩, ⟨δ, hδP⟩)), Sum.inl ⟨h, hhH⟩},
      ?_, fun y hy ↦ ⟨hf, δ, hδL, h, hhnbr, ⟨?_, ?_⟩, ?_⟩⟩
    · have h1 := card_insert_le (Sum.inl ⟨f, hf⟩)
        ({Sum.inr (Sum.inl (⟨f, hf⟩, ⟨δ, hδP⟩)), Sum.inl ⟨h, hhH⟩} : Finset (NibbleCoord H L))
      have h2 := card_insert_le (Sum.inr (Sum.inl (⟨f, hf⟩, ⟨δ, hδP⟩)))
        ({Sum.inl ⟨h, hhH⟩} : Finset (NibbleCoord H L))
      simp only [card_singleton] at h2
      omega
    · rwa [tentativeChoice_of_mem y hf, hy _ (mem_insert_self _ _), ← tentativeChoice_of_mem ω hf]
    · rwa [retCoin_of_mem y hf hδP, hy _ (mem_insert_of_mem (mem_insert_self _ _)),
        ← retCoin_of_mem ω hf hδP]
    · rwa [tentativeChoice_of_mem y hhH,
        hy _ (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))),
        ← tentativeChoice_of_mem ω hhH]

private lemma abs_sum_propInd_le_card_diff {α : Type*} (A : Finset α)
    (P Q : α → Prop) :
    |(∑ x ∈ A, propInd (P x)) - ∑ x ∈ A, propInd (Q x)| ≤
      (#(@Finset.filter α (fun x ↦ ¬ (P x ↔ Q x)) (Classical.decPred _) A) : ℝ) := by
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [@Finset.card_filter α _ (Classical.decPred _) A, Nat.cast_sum]
  refine Finset.sum_le_sum fun x _ ↦ ?_
  by_cases hiff : P x ↔ Q x
  · rw [propInd_iff hiff, sub_self, abs_zero]
    positivity
  · rw [@ite_eq_left_iff _ (¬ (P x ↔ Q x)) (Classical.dec _) _ _ |>.mpr fun h ↦ (h hiff).elim,
      Nat.cast_one, abs_le]
    exact ⟨by linarith [propInd_nonneg (P x), propInd_le_one (Q x)],
      by linarith [propInd_le_one (P x), propInd_nonneg (Q x)]⟩

private lemma tentativeChoice_update_of_ne {H : UniformHypergraph k V} {L : Finset V → Finset ℕ}
    (ω : NibbleConfig H L) (c₀ : NibbleCoord H L) (z : NibbleVal H L) (g : Finset V)
    (hne : ∀ hg : g ∈ H.edges, (Sum.inl ⟨g, hg⟩ : NibbleCoord H L) ≠ c₀) :
    tentativeChoice (Function.update ω c₀ z) g = tentativeChoice ω g := by
  by_cases hg : g ∈ H.edges
  · simp [tentativeChoice_of_mem _ hg, Function.update_of_ne (hne hg)]
  · simp [tentativeChoice_of_notMem _ hg]

private lemma retCoin_update_of_ne {H : UniformHypergraph k V} {L : Finset V → Finset ℕ}
    (ω : NibbleConfig H L) (c₀ : NibbleCoord H L) (z : NibbleVal H L) (g : Finset V) (η : ℕ)
    (hne : ∀ (hg : g ∈ H.edges) (hη : η ∈ nibblePalette H L),
      (Sum.inr (Sum.inl (⟨g, hg⟩, ⟨η, hη⟩)) : NibbleCoord H L) ≠ c₀) :
    retCoin (Function.update ω c₀ z) g η = retCoin ω g η := by
  by_cases hg : g ∈ H.edges ∧ η ∈ nibblePalette H L
  · simp [retCoin_of_mem _ hg.1 hg.2, Function.update_of_ne (hne hg.1 hg.2)]
  · rw [retCoin_def, retCoin_def, dite_eq_right_iff.mpr fun h ↦ (hg h).elim,
      dite_eq_right_iff.mpr fun h ↦ (hg h).elim]

private lemma phantomCoin_update_of_ne {H : UniformHypergraph k V} {L : Finset V → Finset ℕ}
    (ω : NibbleConfig H L) (c₀ : NibbleCoord H L) (z : NibbleVal H L) (u : V) (η : ℕ)
    (hne : ∀ hη : η ∈ nibblePalette H L,
      (Sum.inr (Sum.inr (u, ⟨η, hη⟩)) : NibbleCoord H L) ≠ c₀) :
    phantomCoin (Function.update ω c₀ z) u η = phantomCoin ω u η := by
  by_cases hη : η ∈ nibblePalette H L
  · simp [phantomCoin_of_mem _ u hη, Function.update_of_ne (hne hη)]
  · rw [phantomCoin_def, phantomCoin_def, dite_eq_right_iff.mpr fun h ↦ (hη h).elim,
      dite_eq_right_iff.mpr fun h ↦ (hη h).elim]

private lemma puncAtom_congr_of_color {H : UniformHypergraph k V} {L : Finset V → Finset ℕ}
    {ω₁ ω₂ : NibbleConfig H L} {e : Finset V} {u : V} {γ : ℕ}
    (hph : phantomCoin ω₁ u γ = phantomCoin ω₂ u γ)
    (hret : ∀ g ∈ H.edges, retCoin ω₁ g γ = retCoin ω₂ g γ)
    (htent : ∀ g ∈ H.edges,
      (tentativeChoice ω₁ g = some γ ↔ tentativeChoice ω₂ g = some γ))
    (s : Fin 3) :
    puncAtom H L ω₁ e u γ s ↔ puncAtom H L ω₂ e u γ s := by
  fin_cases s
  · dsimp only [puncAtom]
    rw [hph]
  · dsimp only [puncAtom]
    rw [hph]
    refine and_congr_right fun _ ↦ exists_congr fun g ↦ and_congr_right fun hgF ↦ ?_
    have hgH : g ∈ H.edges := (mem_colorIncEdges_iff.mp (mem_erase.mp hgF).2).1
    dsimp only [tentRet]
    rw [htent g hgH, hret g hgH]
  · dsimp only [puncAtom]
    rw [hph]
    refine and_congr_right fun _ ↦ exists_congr fun g ↦ and_congr_right fun hgF ↦
      exists_congr fun h ↦ and_congr_right fun hhnbr ↦ ?_
    have hgH : g ∈ H.edges := (mem_colorIncEdges_iff.mp (mem_erase.mp hgF).2).1
    have hhH : h ∈ H.edges := (mem_colorConflictNeighbors_iff.mp hhnbr).1
    dsimp only [tentRet]
    rw [htent g hgH, hret g hgH, htent h hhH]

private lemma card_option_toFinset_le (o : Option ℕ) : #o.toFinset ≤ 1 := by
  cases o with
  | none => simp
  | some _ => simp

/-- Monomial `F_τ` for `puncturedSurvivingList H L ω e` (`e ∈ H.edges`, `τ : Fin k → Fin 3`). -/
noncomputable def listMonomial {H : UniformHypergraph k V} (L : Finset V → Finset ℕ)
    {e : Finset V} (he : e ∈ H.edges) (τ : Fin k → Fin 3) (ω : NibbleConfig H L) : ℝ :=
  let φ : Fin k ≃ ↥e :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, H.edge_card e he])).symm
  ∑ γ ∈ L e, propInd (∀ i : Fin k, puncAtom H L ω e (φ i).val γ (τ i))

private lemma listMonomial_certifiable {H : UniformHypergraph k V} {L : Finset V → Finset ℕ}
    {ℓ : ℕ} {e : Finset V} (he : e ∈ H.edges) (hLe : #(L e) = ℓ) (τ : Fin k → Fin 3) :
    IsCertifiable (listMonomial L he τ) (fun _ ↦ (4 * k : ℕ) * (ℓ : ℝ)) := by
  let φ : Fin k ≃ ↥e :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, H.edge_card e he])).symm
  refine isCertifiable_sum_propInd (L e)
    (fun ω γ ↦ ∀ i : Fin k, puncAtom H L ω e (φ i).val γ (τ i)) hLe.le fun ω γ _ hall ↦ ?_
  choose J_fn hJ_c hJ_s using fun i : Fin k ↦ exists_cert_puncAtom (hall i)
  refine ⟨univ.biUnion J_fn, ?_, fun y hy i ↦
    hJ_s i y fun c hc ↦ hy c (mem_biUnion.mpr ⟨i, mem_univ i, hc⟩)⟩
  calc #(univ.biUnion J_fn) ≤ ∑ i : Fin k, #(J_fn i) := card_biUnion_le
    _ ≤ ∑ _i : Fin k, 4 := sum_le_sum fun i _ ↦ hJ_c i
    _ = 4 * k := by rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, Nat.mul_comm]

private lemma listMonomial_lip_two [Fintype V] {H : UniformHypergraph k V}
    {L : Finset V → Finset ℕ} {e : Finset V} (he : e ∈ H.edges) (τ : Fin k → Fin 3)
    (ω₁ ω₂ : NibbleConfig H L) :
    |listMonomial L he τ ω₁ - listMonomial L he τ ω₂| ≤ 2 * (hammingDist ω₁ ω₂ : ℝ) := by
  refine abs_sub_le_mul_hammingDist_of_update (fun ω c₀ z ↦ ?_) ω₁ ω₂
  let ω' := Function.update ω c₀ z
  let φ : Fin k ≃ ↥e :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, H.edge_card e he])).symm
  dsimp only [listMonomial]
  refine (abs_sum_propInd_le_card_diff (L e) _ _).trans ?_
  let Bad := @Finset.filter ℕ
    (fun γ ↦ ¬ ((∀ i : Fin k, puncAtom H L ω e (φ i).val γ (τ i)) ↔
      (∀ i : Fin k, puncAtom H L ω' e (φ i).val γ (τ i))))
    (Classical.decPred _) (L e)
  suffices hcard : #Bad ≤ 2 by exact_mod_cast hcard
  rcases c₀ with ⟨h₀, hh₀⟩ | ⟨⟨⟨g₀, hg₀⟩, ⟨γ₀, hγ₀⟩⟩ | ⟨u₀, ⟨γ₀, hγ₀⟩⟩⟩
  · let S_col : Finset ℕ := (tentativeChoice ω h₀).toFinset ∪ (tentativeChoice ω' h₀).toFinset
    have hBad_sub : Bad ⊆ S_col := by
      intro γ hγB
      have hne_iff := (@Finset.mem_filter ℕ _ (Classical.decPred _) (L e) γ).mp hγB |>.2
      by_contra hnotS
      have hn₁ : tentativeChoice ω h₀ ≠ some γ := fun hEq ↦
        hnotS (mem_union_left _ (Option.mem_toFinset.mpr hEq))
      have hn₂ : tentativeChoice ω' h₀ ≠ some γ := fun hEq ↦
        hnotS (mem_union_right _ (Option.mem_toFinset.mpr hEq))
      apply hne_iff
      refine forall_congr' fun i ↦ puncAtom_congr_of_color
        (phantomCoin_update_of_ne ω _ z _ γ fun _ ↦ by simp).symm
        (fun g _ ↦ (retCoin_update_of_ne ω _ z g γ fun _ _ ↦ by simp).symm)
        (fun g hg ↦ ?_) (τ i)
      by_cases hgh : g = h₀
      · subst hgh
        exact ⟨fun h ↦ (hn₁ h).elim, fun h ↦ (hn₂ h).elim⟩
      · rw [tentativeChoice_update_of_ne ω _ z g
          fun hg' hEq ↦ hgh (congrArg Subtype.val (Sum.inl.inj hEq))]
    calc #Bad ≤ #S_col := card_le_card hBad_sub
      _ ≤ #(tentativeChoice ω h₀).toFinset + #(tentativeChoice ω' h₀).toFinset :=
          card_union_le _ _
      _ ≤ 1 + 1 := add_le_add (card_option_toFinset_le _) (card_option_toFinset_le _)
  · have hBad_sub : Bad ⊆ {γ₀} := by
      intro γ hγB
      have hne_iff := (@Finset.mem_filter ℕ _ (Classical.decPred _) (L e) γ).mp hγB |>.2
      rw [mem_singleton]
      by_contra hne_col
      apply hne_iff
      refine forall_congr' fun i ↦ puncAtom_congr_of_color
        (phantomCoin_update_of_ne ω _ z _ γ fun _ ↦ by simp).symm
        (fun g _ ↦ (retCoin_update_of_ne ω _ z g γ fun _ _ hEq ↦
          hne_col (congrArg Subtype.val (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj hEq))).2)).symm)
        (fun g _ ↦ by rw [tentativeChoice_update_of_ne ω _ z g fun _ ↦ by simp]) (τ i)
    exact (card_le_card hBad_sub).trans (by simp)
  · have hBad_sub : Bad ⊆ {γ₀} := by
      intro γ hγB
      have hne_iff := (@Finset.mem_filter ℕ _ (Classical.decPred _) (L e) γ).mp hγB |>.2
      rw [mem_singleton]
      by_contra hne_col
      apply hne_iff
      refine forall_congr' fun i ↦ puncAtom_congr_of_color
        (phantomCoin_update_of_ne ω _ z _ γ fun _ hEq ↦
          hne_col (congrArg Subtype.val (Prod.mk.inj (Sum.inr.inj (Sum.inr.inj hEq))).2)).symm
        (fun g _ ↦ (retCoin_update_of_ne ω _ z g γ fun _ _ ↦ by simp).symm)
        (fun g _ ↦ by rw [tentativeChoice_update_of_ne ω _ z g fun _ ↦ by simp]) (τ i)
    exact (card_le_card hBad_sub).trans (by simp)

/-- Canonical ordering equivalence `Fin (k - 1) ≃ ↥(f.erase v)` for `f ∈ H.colorIncEdges L v γ`. -/
noncomputable def puncturedEdgeEquiv {H : UniformHypergraph k V} {L : Finset V → Finset ℕ}
    {v : V} {γ : ℕ} {f : Finset V} (hf : f ∈ H.colorIncEdges L v γ) :
    Fin (k - 1) ≃ ↥(f.erase v) :=
  (Fintype.equivFinOfCardEq (by
    rcases mem_colorIncEdges_iff.mp hf with ⟨hfH, hvf, _⟩
    rw [Fintype.card_coe, card_erase_of_mem hvf, H.edge_card f hfH])).symm

/-- Monomial `G_{r, τ}` for `puncturedSurvivingDegree H L ω v γ` (`r : Fin 3`,
`τ : Fin (k - 1) → Fin 3`). -/
noncomputable def degMonomial (H : UniformHypergraph k V) (L : Finset V → Finset ℕ)
    (v : V) (γ : ℕ) (p : Fin 3 × (Fin (k - 1) → Fin 3)) (ω : NibbleConfig H L) : ℝ :=
  ∑ f ∈ (H.colorIncEdges L v γ).attach,
    propInd (edgeAtom H L ω f.val p.1 ∧
      ∀ i : Fin (k - 1), puncAtom H L ω f.val (puncturedEdgeEquiv f.property i).val γ (p.2 i))

private lemma degMonomial_certifiable {H : UniformHypergraph k V} {L : Finset V → Finset ℕ}
    {ℓ D : ℕ} (hk : 1 ≤ k) (hD : ∀ u : V, ∀ η : ℕ, H.colorDegree L u η ≤ D) (hDℓ : D ≤ ℓ)
    (v : V) (γ : ℕ) (p : Fin 3 × (Fin (k - 1) → Fin 3)) :
    IsCertifiable (degMonomial H L v γ p) (fun _ ↦ (4 * k : ℕ) * (ℓ : ℝ)) := by
  have hcard_le : #(H.colorIncEdges L v γ).attach ≤ ℓ := by
    rw [card_attach]
    exact (hD v γ).trans hDℓ
  refine isCertifiable_sum_propInd (H.colorIncEdges L v γ).attach
    (fun ω f ↦ edgeAtom H L ω f.val p.1 ∧
      ∀ i : Fin (k - 1), puncAtom H L ω f.val (puncturedEdgeEquiv f.property i).val γ (p.2 i))
    hcard_le fun ω f _ ⟨he, hall⟩ ↦ ?_
  obtain ⟨J_e, hJe_c, hJe_s⟩ := exists_cert_edgeAtom he
  choose J_v hJv_c hJv_s using fun i : Fin (k - 1) ↦ exists_cert_puncAtom (hall i)
  refine ⟨J_e ∪ univ.biUnion J_v, ?_, fun y hy ↦
    ⟨hJe_s y fun c hc ↦ hy c (mem_union_left _ hc),
      fun i ↦ hJv_s i y fun c hc ↦ hy c (mem_union_right _ (mem_biUnion.mpr ⟨i, mem_univ i, hc⟩))⟩⟩
  have h1k : 4 + (k - 1) * 4 = 4 * k := by omega
  calc #(J_e ∪ univ.biUnion J_v)
      ≤ #J_e + ∑ i : Fin (k - 1), #(J_v i) :=
        (card_union_le _ _).trans (Nat.add_le_add_left card_biUnion_le _)
    _ ≤ 4 + ∑ _i : Fin (k - 1), 4 := Nat.add_le_add hJe_c (sum_le_sum fun i _ ↦ hJv_c i)
    _ = 4 * k := by rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, h1k]

/-- Key linear-hypergraph single-coordinate Lipschitz bound `≤ 6 * k ^ 2` for `degMonomial`. -/
private lemma degMonomial_lip [Fintype V] {H : UniformHypergraph k V} (hlin : H.IsLinear)
    {L : Finset V → Finset ℕ} (hk : 1 ≤ k) (v : V) (γ : ℕ)
    (p : Fin 3 × (Fin (k - 1) → Fin 3)) (ω₁ ω₂ : NibbleConfig H L) :
    |degMonomial H L v γ p ω₁ - degMonomial H L v γ p ω₂| ≤
      (6 * (k : ℝ) ^ 2) * (hammingDist ω₁ ω₂ : ℝ) := by
  refine abs_sub_le_mul_hammingDist_of_update (fun ω c₀ z ↦ ?_) ω₁ ω₂
  let ω' := Function.update ω c₀ z
  let F_v := H.colorIncEdges L v γ
  dsimp only [degMonomial]
  refine (abs_sum_propInd_le_card_diff F_v.attach _ _).trans ?_
  let Bad := @Finset.filter ↥F_v
    (fun f ↦ ¬ ((edgeAtom H L ω f.val p.1 ∧
        ∀ i : Fin (k - 1), puncAtom H L ω f.val (puncturedEdgeEquiv f.property i).val γ (p.2 i)) ↔
      (edgeAtom H L ω' f.val p.1 ∧
        ∀ i : Fin (k - 1), puncAtom H L ω' f.val (puncturedEdgeEquiv f.property i).val γ (p.2 i))))
    (Classical.decPred _) F_v.attach
  suffices hcard : #Bad ≤ 6 * k ^ 2 by exact_mod_cast hcard
  have hcard_hit_erase : ∀ S : Finset V,
      #(F_v.attach.filter fun f ↦ ¬ Disjoint (f.val.erase v) S) ≤ #S := by
    intro S
    have h1 : #(F_v.attach.filter fun f ↦ ¬ Disjoint (f.val.erase v) S) =
        #(F_v.filter fun f ↦ ¬ Disjoint (f.erase v) S) :=
      card_bij (fun f _ ↦ f.val)
        (fun f hf ↦ mem_filter.mpr ⟨f.property, (mem_filter.mp hf).2⟩)
        (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun f hf ↦ ⟨⟨f, (mem_filter.mp hf).1⟩,
          mem_filter.mpr ⟨mem_attach _ _, (mem_filter.mp hf).2⟩, rfl⟩)
    rw [h1]
    exact (card_le_card (filter_subset_filter _ (colorIncEdges_subset_incEdges H L v γ))).trans
      (hlin.card_filter_incEdges_not_disjoint_erase_le v S)
  rcases c₀ with ⟨h₀, hh₀⟩ | ⟨⟨⟨g₀, hg₀⟩, ⟨δ₀, hδ₀⟩⟩ | ⟨u₀, ⟨δ₀, hδ₀⟩⟩⟩
  · let BadE := @Finset.filter ↥F_v
      (fun f ↦ ¬ (edgeAtom H L ω f.val p.1 ↔ edgeAtom H L ω' f.val p.1))
      (Classical.decPred _) F_v.attach
    let BadV := @Finset.filter ↥F_v
      (fun f ↦ ∃ w ∈ f.val.erase v, ∃ s : Fin 3,
        ¬ (puncAtom H L ω f.val w γ s ↔ puncAtom H L ω' f.val w γ s))
      (Classical.decPred _) F_v.attach
    have hBad_sub : Bad ⊆ BadE ∪ BadV := by
      intro f hfB
      have hne_iff := (@Finset.mem_filter _ _ (Classical.decPred _) F_v.attach f).mp hfB |>.2
      by_contra hnot
      rw [mem_union, not_or] at hnot
      have he_eq : edgeAtom H L ω f.val p.1 ↔ edgeAtom H L ω' f.val p.1 := by
        by_contra hne_e
        exact hnot.1 ((@Finset.mem_filter _ _ (Classical.decPred _) F_v.attach f).mpr
          ⟨mem_attach _ f, hne_e⟩)
      have hv_eq : ∀ i : Fin (k - 1),
          puncAtom H L ω f.val (puncturedEdgeEquiv f.property i).val γ (p.2 i) ↔
            puncAtom H L ω' f.val (puncturedEdgeEquiv f.property i).val γ (p.2 i) := by
        intro i
        by_contra hne_v
        exact hnot.2 ((@Finset.mem_filter _ _ (Classical.decPred _) F_v.attach f).mpr
          ⟨mem_attach _ f, (puncturedEdgeEquiv f.property i).val,
              (puncturedEdgeEquiv f.property i).property,
            p.2 i, hne_v⟩)
      exact hne_iff (and_congr he_eq (forall_congr' hv_eq))
    have htent_ne : ∀ g : Finset V, g ≠ h₀ → tentativeChoice ω' g = tentativeChoice ω g :=
      fun g hgh ↦ tentativeChoice_update_of_ne ω _ z g
        fun _ hEq ↦ hgh (congrArg Subtype.val (Sum.inl.inj hEq))
    have hret_all : ∀ (g : Finset V) (η : ℕ), retCoin ω' g η = retCoin ω g η :=
      fun g η ↦ retCoin_update_of_ne ω _ z g η fun _ _ ↦ by simp
    have hph_all : ∀ (u : V) (η : ℕ), phantomCoin ω' u η = phantomCoin ω u η :=
      fun u η ↦ phantomCoin_update_of_ne ω _ z u η fun _ ↦ by simp
    have hBadE_le : #BadE ≤ k + 3 := by
      have hself_le : #(BadE.filter fun f ↦ f.val = h₀) ≤ 1 :=
        Finset.card_le_one.mpr fun f₁ hf₁ f₂ hf₂ ↦
          Subtype.ext ((mem_filter.mp hf₁).2.trans (mem_filter.mp hf₂).2.symm)
      have hrest_le : #(BadE.filter fun f ↦ f.val ≠ h₀) ≤ k + 2 := by
        by_cases hvh₀ : v ∈ h₀
        · let S_col := (tentativeChoice ω h₀).toFinset ∪ (tentativeChoice ω' h₀).toFinset
          let Cand : ℕ → Finset ↥F_v := fun δ ↦
            @Finset.filter ↥F_v
              (fun f ↦ f.val ≠ h₀ ∧ δ ∈ L f.val ∧ tentRet H L ω f.val δ)
              (Classical.decPred _) F_v.attach
          have hsub_col : (BadE.filter fun f ↦ f.val ≠ h₀) ⊆
              S_col.biUnion fun δ ↦ if #(Cand δ) ≤ 1 then Cand δ else ∅ := by
            intro f hf_f
            rcases mem_filter.mp hf_f with ⟨hfB, hf_neh⟩
            have hne_e := (@Finset.mem_filter _ _ (Classical.decPred _) F_v.attach f).mp hfB |>.2
            rcases mem_colorIncEdges_iff.mp f.property with ⟨_, hvf, _⟩
            have hex_δ : ∃ δ ∈ S_col, δ ∈ L f.val ∧ tentRet H L ω f.val δ ∧ #(Cand δ) ≤ 1 := by
              by_contra hno
              push Not at hno
              apply hne_e
              rcases hp1 : p.1 with ⟨r_idx, hr_lt⟩
              interval_cases r_idx
              · exact Iff.rfl
              · dsimp only [edgeAtom, tentRet]
                simp only [htent_ne f.val hf_neh, hret_all f.val]
              · dsimp only [edgeAtom]
                refine and_congr_right fun _ ↦ exists_congr fun δ ↦ and_congr_right fun hδL ↦ ?_
                have htr_iff : tentRet H L ω f.val δ ↔ tentRet H L ω' f.val δ := by
                  dsimp only [tentRet]
                  rw [htent_ne f.val hf_neh, hret_all f.val δ]
                constructor
                · rintro ⟨h, hhnbr, htr, hhtent⟩
                  have htr' := htr_iff.mp htr
                  by_cases hhh₀ : h = h₀
                  · subst hhh₀
                    have hδS : δ ∈ S_col := mem_union_left _ (Option.mem_toFinset.mpr hhtent)
                    obtain ⟨f₂, hf₂C, hne_f₂⟩ := Finset.exists_mem_ne (hno δ hδS hδL htr) f
                    rcases (@Finset.mem_filter _ _ (Classical.decPred _) F_v.attach f₂).mp hf₂C
                      with ⟨_, hf₂_neh, hδf₂, htr₂⟩
                    rcases mem_colorIncEdges_iff.mp f₂.property with ⟨hf₂H, hvf₂, _⟩
                    have hf₂_nbr : f₂.val ∈ H.colorConflictNeighbors L f.val δ :=
                      mem_colorConflictNeighbors_iff.mpr ⟨hf₂H,
                        fun hEq ↦ hne_f₂ (Subtype.ext hEq),
                        not_disjoint_iff.mpr ⟨v, hvf, hvf₂⟩, hδf₂⟩
                    have ht₂ : tentativeChoice ω' f₂.val = some δ :=
                      (htent_ne f₂.val hf₂_neh).trans htr₂.1
                    exact ⟨f₂.val, hf₂_nbr, htr', ht₂⟩
                  · exact ⟨h, hhnbr, htr', (htent_ne h hhh₀).trans hhtent⟩
                · rintro ⟨h, hhnbr, htr', hhtent'⟩
                  have htr := htr_iff.mpr htr'
                  by_cases hhh₀ : h = h₀
                  · subst hhh₀
                    have hδS : δ ∈ S_col := mem_union_right _ (Option.mem_toFinset.mpr hhtent')
                    obtain ⟨f₂, hf₂C, hne_f₂⟩ := Finset.exists_mem_ne (hno δ hδS hδL htr) f
                    rcases (@Finset.mem_filter _ _ (Classical.decPred _) F_v.attach f₂).mp hf₂C
                      with ⟨_, _, hδf₂, htr₂⟩
                    rcases mem_colorIncEdges_iff.mp f₂.property with ⟨hf₂H, hvf₂, _⟩
                    have hf₂_nbr : f₂.val ∈ H.colorConflictNeighbors L f.val δ :=
                      mem_colorConflictNeighbors_iff.mpr ⟨hf₂H,
                        fun hEq ↦ hne_f₂ (Subtype.ext hEq),
                        not_disjoint_iff.mpr ⟨v, hvf, hvf₂⟩, hδf₂⟩
                    exact ⟨f₂.val, hf₂_nbr, htr, htr₂.1⟩
                  · exact ⟨h, hhnbr, htr, (htent_ne h hhh₀).symm.trans hhtent'⟩
            rcases hex_δ with ⟨δ, hδS, hδL, htr, hle1⟩
            refine mem_biUnion.mpr ⟨δ, hδS, ?_⟩
            rw [ite_eq_left_iff.mpr fun h ↦ (h hle1).elim]
            exact (@Finset.mem_filter _ _ (Classical.decPred _) F_v.attach f).mpr
              ⟨mem_attach _ f, hf_neh, hδL, htr⟩
          have hS_col_le : #S_col ≤ 2 :=
            (card_union_le _ _).trans
              (add_le_add (card_option_toFinset_le _) (card_option_toFinset_le _))
          calc #(BadE.filter fun f ↦ f.val ≠ h₀)
              ≤ #(S_col.biUnion fun δ ↦ if #(Cand δ) ≤ 1 then Cand δ else ∅) :=
                card_le_card hsub_col
            _ ≤ ∑ δ ∈ S_col, #(if #(Cand δ) ≤ 1 then Cand δ else ∅) := card_biUnion_le
            _ ≤ ∑ _δ ∈ S_col, 1 := sum_le_sum fun δ _ ↦ by
                by_cases hc : #(Cand δ) ≤ 1
                · rw [ite_eq_left_iff.mpr fun h ↦ (h hc).elim]
                  exact hc
                · rw [ite_eq_right_iff.mpr fun h ↦ (hc h).elim, card_empty]
                  exact zero_le_one
            _ = #S_col := by rw [sum_const, smul_eq_mul, mul_one]
            _ ≤ k + 2 := hS_col_le.trans (by omega)
        · have hsub_hit : (BadE.filter fun f ↦ f.val ≠ h₀) ⊆
              F_v.attach.filter (fun f ↦ ¬ Disjoint (f.val.erase v) h₀) := by
            intro f hf_f
            rcases mem_filter.mp hf_f with ⟨hfB, hf_neh⟩
            have hne_e := (@Finset.mem_filter _ _ (Classical.decPred _) F_v.attach f).mp hfB |>.2
            refine mem_filter.mpr ⟨mem_attach _ f, ?_⟩
            by_contra hdisj_er
            have hdisj_fh : Disjoint f.val h₀ := by
              rw [disjoint_left]
              intro x hxf hxh
              have hxv : x ≠ v := fun hEq ↦ hvh₀ (hEq ▸ hxh)
              exact disjoint_left.mp hdisj_er (mem_erase.mpr ⟨hxv, hxf⟩) hxh
            apply hne_e
            rcases hp1 : p.1 with ⟨r_idx, hr_lt⟩
            interval_cases r_idx
            · exact Iff.rfl
            · dsimp only [edgeAtom, tentRet]
              simp only [htent_ne f.val hf_neh, hret_all f.val]
            · dsimp only [edgeAtom, tentRet]
              refine and_congr_right fun _ ↦ exists_congr fun δ ↦ and_congr_right fun _ ↦
                exists_congr fun h ↦ and_congr_right fun hhnbr ↦ ?_
              have hhh₀ : h ≠ h₀ := fun hEq ↦
                (mem_colorConflictNeighbors_iff.mp hhnbr).2.2.1 (hEq ▸ hdisj_fh)
              rw [htent_ne f.val hf_neh, hret_all f.val δ, htent_ne h hhh₀]
          calc #(BadE.filter fun f ↦ f.val ≠ h₀)
              ≤ #(F_v.attach.filter fun f ↦ ¬ Disjoint (f.val.erase v) h₀) := card_le_card hsub_hit
            _ ≤ #h₀ := hcard_hit_erase h₀
            _ = k := H.edge_card h₀ hh₀
            _ ≤ k + 2 := by omega
      rw [← Finset.card_filter_add_card_filter_not (fun f : ↥F_v ↦ f.val = h₀)]
      exact (Nat.add_le_add hself_le hrest_le).trans_eq (by omega)
    have hBadV_le : #BadV ≤ k + k ^ 2 := by
      let M_z : V → Finset (Finset V) := fun z ↦
        @Finset.filter (Finset V) (fun g ↦ g ≠ h₀ ∧ tentRet H L ω g γ)
          (Classical.decPred _) (H.colorIncEdges L z γ)
      let W_indirect : Finset V :=
        h₀.biUnion fun z ↦ if #(M_z z) ≤ 1 then edgeVerts (M_z z) else ∅
      let W_all : Finset V := h₀ ∪ W_indirect
      have hW_card : #W_all ≤ k + k ^ 2 := by
        have hWi_le : #W_indirect ≤ k ^ 2 := by
          calc #W_indirect
              ≤ ∑ z ∈ h₀, #(if #(M_z z) ≤ 1 then edgeVerts (M_z z) else ∅) := card_biUnion_le
            _ ≤ ∑ _z ∈ h₀, k := sum_le_sum fun z _ ↦ by
                by_cases hc : #(M_z z) ≤ 1
                · rw [ite_eq_left_iff.mpr fun h ↦ (h hc).elim]
                  have hsub_edges : M_z z ⊆ H.edges := fun g hg ↦
                    (mem_colorIncEdges_iff.mp
                      ((@Finset.mem_filter _ _ (Classical.decPred _) _ g).mp hg).1).1
                  calc #(edgeVerts (M_z z)) ≤ #(M_z z) * k := card_edgeVerts_le hsub_edges
                    _ ≤ 1 * k := Nat.mul_le_mul_right k hc
                    _ = k := one_mul k
                · rw [ite_eq_right_iff.mpr fun h ↦ (hc h).elim, card_empty]
                  exact Nat.zero_le k
            _ = k ^ 2 := by rw [sum_const, H.edge_card h₀ hh₀, smul_eq_mul, sq]
        calc #W_all ≤ #h₀ + #W_indirect := card_union_le _ _
          _ = k + #W_indirect := by rw [H.edge_card h₀ hh₀]
          _ ≤ k + k ^ 2 := Nat.add_le_add_left hWi_le k
      have hBadV_sub : BadV ⊆ F_v.attach.filter (fun f ↦ ¬ Disjoint (f.val.erase v) W_all) := by
        intro f hfB
        obtain ⟨w, hwf, s, hne_s⟩ :=
          (@Finset.mem_filter _ _ (Classical.decPred _) F_v.attach f).mp hfB |>.2
        refine mem_filter.mpr ⟨mem_attach _ f, not_disjoint_iff.mpr ⟨w, hwf, ?_⟩⟩
        by_cases hwh₀ : w ∈ h₀
        · exact mem_union_left _ hwh₀
        · refine mem_union_right _ ?_
          have hg_neh : ∀ g ∈ (H.colorIncEdges L w γ).erase f.val, g ≠ h₀ := fun g hg hEq ↦
            hwh₀ (hEq ▸ (mem_colorIncEdges_iff.mp (mem_erase.mp hg).2).2.1)
          by_contra hw_notW
          have hpartner : ∀ g ∈ (H.colorIncEdges L w γ).erase f.val,
              tentRet H L ω g γ → ¬ Disjoint g h₀ →
                ∃ g₂ ∈ H.colorConflictNeighbors L g γ, g₂ ≠ h₀ ∧ tentRet H L ω g₂ γ := by
            intro g hgF htr hnd_gh
            obtain ⟨z, hzg, hzh₀⟩ := not_disjoint_iff.mp hnd_gh
            rcases mem_colorIncEdges_iff.mp (mem_erase.mp hgF).2 with ⟨hgH, hwg, hγg⟩
            have hgMz : g ∈ M_z z :=
              (@Finset.mem_filter _ _ (Classical.decPred _) _ g).mpr
                ⟨mem_colorIncEdges_iff.mpr ⟨hgH, hzg, hγg⟩, hg_neh g hgF, htr⟩
            have hgt1 : 1 < #(M_z z) := by
              by_contra hle1_not
              have hle1 : #(M_z z) ≤ 1 := not_lt.mp hle1_not
              apply hw_notW
              refine mem_biUnion.mpr ⟨z, hzh₀, ?_⟩
              rw [ite_eq_left_iff.mpr fun h' ↦ (h' hle1).elim]
              exact mem_edgeVerts_iff.mpr ⟨g, hgMz, hwg⟩
            obtain ⟨g₂, hg₂Mz, hne_g₂⟩ := Finset.exists_mem_ne hgt1 g
            rcases (@Finset.mem_filter _ _ (Classical.decPred _) _ g₂).mp hg₂Mz
              with ⟨hg₂_inc, hg₂_neh, htr₂⟩
            rcases mem_colorIncEdges_iff.mp hg₂_inc with ⟨hg₂H, hzg₂, hγg₂⟩
            exact ⟨g₂, mem_colorConflictNeighbors_iff.mpr ⟨hg₂H, hne_g₂,
              not_disjoint_iff.mpr ⟨z, hzg, hzg₂⟩, hγg₂⟩, hg₂_neh, htr₂⟩
          apply hne_s
          fin_cases s
          · dsimp only [puncAtom]
            rw [hph_all w γ]
          · dsimp only [puncAtom, tentRet]
            rw [hph_all w γ]
            refine and_congr_right fun _ ↦ exists_congr fun g ↦ and_congr_right fun hgF ↦ ?_
            rw [htent_ne g (hg_neh g hgF), hret_all g γ]
          · dsimp only [puncAtom]
            rw [hph_all w γ]
            refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
            · rintro ⟨g, hgF, h, hhnbr, htr, hhtent⟩
              have htr' : tentRet H L ω' g γ :=
                ⟨(htent_ne g (hg_neh g hgF)).trans htr.1, (hret_all g γ).trans htr.2⟩
              by_cases hhh₀ : h = h₀
              · subst hhh₀
                obtain ⟨g₂, hg₂_nbr, hg₂_neh, htr₂⟩ := hpartner g hgF htr
                  (mem_colorConflictNeighbors_iff.mp hhnbr).2.2.1
                exact ⟨g, hgF, g₂, hg₂_nbr, htr', (htent_ne g₂ hg₂_neh).trans htr₂.1⟩
              · exact ⟨g, hgF, h, hhnbr, htr', (htent_ne h hhh₀).trans hhtent⟩
            · rintro ⟨g, hgF, h, hhnbr, htr', hhtent'⟩
              have htr : tentRet H L ω g γ :=
                ⟨(htent_ne g (hg_neh g hgF)).symm.trans htr'.1,
                  (hret_all g γ).symm.trans htr'.2⟩
              by_cases hhh₀ : h = h₀
              · subst hhh₀
                obtain ⟨g₂, hg₂_nbr, _, htr₂⟩ := hpartner g hgF htr
                  (mem_colorConflictNeighbors_iff.mp hhnbr).2.2.1
                exact ⟨g, hgF, g₂, hg₂_nbr, htr, htr₂.1⟩
              · exact ⟨g, hgF, h, hhnbr, htr, (htent_ne h hhh₀).symm.trans hhtent'⟩
      calc #BadV ≤ #(F_v.attach.filter fun f ↦ ¬ Disjoint (f.val.erase v) W_all) :=
            card_le_card hBadV_sub
        _ ≤ #W_all := hcard_hit_erase W_all
        _ ≤ k + k ^ 2 := hW_card
    have hk6 : (k + 3) + (k + k ^ 2) ≤ 6 * k ^ 2 := by
      have hk2 : k ≤ k ^ 2 := by nlinarith
      have h1k2 : 1 ≤ k ^ 2 := by nlinarith
      omega
    calc #Bad ≤ #(BadE ∪ BadV) := card_le_card hBad_sub
      _ ≤ #BadE + #BadV := card_union_le _ _
      _ ≤ (k + 3) + (k + k ^ 2) := add_le_add hBadE_le hBadV_le
      _ ≤ 6 * k ^ 2 := hk6
  · have hBad_sub : Bad ⊆
        (F_v.attach.filter fun f ↦ f.val = g₀) ∪
          (F_v.attach.filter fun f ↦ ¬ Disjoint (f.val.erase v) g₀) := by
      intro f hfB
      have hne_iff := (@Finset.mem_filter _ _ (Classical.decPred _) F_v.attach f).mp hfB |>.2
      by_contra hnot
      rw [mem_union, not_or] at hnot
      have hne_fg : f.val ≠ g₀ := fun hEq ↦ hnot.1 (mem_filter.mpr ⟨mem_attach _ f, hEq⟩)
      have hdisj_er : Disjoint (f.val.erase v) g₀ := by
        by_contra hnd
        exact hnot.2 (mem_filter.mpr ⟨mem_attach _ f, hnd⟩)
      apply hne_iff
      have htent_eq : ∀ h : Finset V, tentativeChoice ω' h = tentativeChoice ω h :=
        fun h ↦ tentativeChoice_update_of_ne ω _ z h fun _ ↦ by simp
      have hph_eq : ∀ (u : V) (η : ℕ), phantomCoin ω' u η = phantomCoin ω u η :=
        fun u η ↦ phantomCoin_update_of_ne ω _ z u η fun _ ↦ by simp
      have hret_ne : ∀ (g : Finset V) (η : ℕ), g ≠ g₀ → retCoin ω' g η = retCoin ω g η :=
        fun g η hgg₀ ↦ retCoin_update_of_ne ω _ z g η fun _ _ hEq ↦
          hgg₀ (congrArg Subtype.val (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj hEq))).1)
      have he_eq : edgeAtom H L ω f.val p.1 ↔ edgeAtom H L ω' f.val p.1 := by
        rcases hp1 : p.1 with ⟨r_idx, hr_lt⟩
        interval_cases r_idx
        · exact Iff.rfl
        · dsimp only [edgeAtom, tentRet]
          simp only [htent_eq f.val, hret_ne f.val _ hne_fg]
        · dsimp only [edgeAtom, tentRet]
          refine and_congr_right fun _ ↦ exists_congr fun δ ↦ and_congr_right fun _ ↦
            exists_congr fun h ↦ and_congr_right fun _ ↦ ?_
          rw [htent_eq f.val, hret_ne f.val δ hne_fg, htent_eq h]
      refine and_congr he_eq (forall_congr' fun i ↦ ?_)
      let w := (puncturedEdgeEquiv f.property i).val
      have hwg₀ : w ∉ g₀ := disjoint_left.mp hdisj_er (puncturedEdgeEquiv f.property i).property
      rcases hp2 : p.2 i with ⟨s_idx, hs_lt⟩
      interval_cases s_idx
      · dsimp only [puncAtom]
        rw [hph_eq w γ]
      · dsimp only [puncAtom, tentRet]
        rw [hph_eq w γ]
        refine and_congr_right fun _ ↦ exists_congr fun g ↦ and_congr_right fun hgF ↦ ?_
        have hgg₀ : g ≠ g₀ := fun hEq ↦
          hwg₀ (hEq ▸ (mem_colorIncEdges_iff.mp (mem_erase.mp hgF).2).2.1)
        rw [htent_eq g, hret_ne g γ hgg₀]
      · dsimp only [puncAtom, tentRet]
        rw [hph_eq w γ]
        refine and_congr_right fun _ ↦ exists_congr fun g ↦ and_congr_right fun hgF ↦
          exists_congr fun h ↦ and_congr_right fun _ ↦ ?_
        have hgg₀ : g ≠ g₀ := fun hEq ↦
          hwg₀ (hEq ▸ (mem_colorIncEdges_iff.mp (mem_erase.mp hgF).2).2.1)
        rw [htent_eq g, hret_ne g γ hgg₀, htent_eq h]
    have h1 : #(F_v.attach.filter fun f ↦ f.val = g₀) ≤ 1 :=
      Finset.card_le_one.mpr fun f₁ hf₁ f₂ hf₂ ↦
        Subtype.ext ((mem_filter.mp hf₁).2.trans (mem_filter.mp hf₂).2.symm)
    have h2 : #(F_v.attach.filter fun f ↦ ¬ Disjoint (f.val.erase v) g₀) ≤ k :=
      (hcard_hit_erase g₀).trans_eq (H.edge_card g₀ hg₀)
    have hk6 : 1 + k ≤ 6 * k ^ 2 := by
      have hk2 : k ≤ k ^ 2 := by nlinarith
      omega
    calc #Bad ≤ _ := card_le_card hBad_sub
      _ ≤ _ := card_union_le _ _
      _ ≤ 1 + k := add_le_add h1 h2
      _ ≤ 6 * k ^ 2 := hk6
  · have hBad_sub : Bad ⊆ F_v.attach.filter (fun f ↦ ¬ Disjoint (f.val.erase v) {u₀}) := by
      intro f hfB
      have hne_iff := (@Finset.mem_filter _ _ (Classical.decPred _) F_v.attach f).mp hfB |>.2
      refine mem_filter.mpr ⟨mem_attach _ f, ?_⟩
      by_contra hdisj
      have hu₀_not : u₀ ∉ f.val.erase v := disjoint_singleton_right.mp hdisj
      apply hne_iff
      have htent_eq : ∀ h : Finset V, tentativeChoice ω' h = tentativeChoice ω h :=
        fun h ↦ tentativeChoice_update_of_ne ω _ z h fun _ ↦ by simp
      have hret_eq : ∀ (g : Finset V) (η : ℕ), retCoin ω' g η = retCoin ω g η :=
        fun g η ↦ retCoin_update_of_ne ω _ z g η fun _ _ ↦ by simp
      have he_eq : edgeAtom H L ω f.val p.1 ↔ edgeAtom H L ω' f.val p.1 := by
        rcases hp1 : p.1 with ⟨r_idx, hr_lt⟩
        interval_cases r_idx
        · exact Iff.rfl
        · dsimp only [edgeAtom, tentRet]
          simp only [htent_eq, hret_eq]
        · dsimp only [edgeAtom, tentRet]
          simp only [htent_eq, hret_eq]
      refine and_congr he_eq (forall_congr' fun i ↦ ?_)
      let w := (puncturedEdgeEquiv f.property i).val
      have hwu₀ : w ≠ u₀ := fun hEq ↦ hu₀_not (hEq ▸ (puncturedEdgeEquiv f.property i).property)
      exact puncAtom_congr_of_color
        (phantomCoin_update_of_ne ω _ z w γ fun _ hEq ↦
          hwu₀ (Prod.mk.inj (Sum.inr.inj (Sum.inr.inj hEq))).1).symm
        (fun g _ ↦ (hret_eq g γ).symm) (fun g _ ↦ by rw [htent_eq g]) (p.2 i)
    calc #Bad ≤ #(F_v.attach.filter fun f ↦ ¬ Disjoint (f.val.erase v) {u₀}) :=
          card_le_card hBad_sub
      _ ≤ #{u₀} := hcard_hit_erase {u₀}
      _ = 1 := card_singleton u₀
      _ ≤ 6 * k ^ 2 := by nlinarith

end MonomialLipschitzAndCertifiable

/-! ### 4. Main Talagrand Concentration Bounds for Surviving Lists and Punctured Degrees -/

section MainConcentrationBounds

variable {k : ℕ} {V : Type*} [Fintype V] [DecidableEq V]

/-- Explicit `k`-dependent denominator constant `2304 * 9 ^ k * (k + 1) ^ 5` in single-step
wasteful coloring Gaussian concentration. -/
def nibbleConcConst (k : ℕ) : ℝ :=
  2304 * (9 ^ k : ℝ) * ((k + 1 : ℝ) ^ 5)

/-- Definitional unfolding of `TauCeti.UniformHypergraph.nibbleConcConst`. -/
lemma nibbleConcConst_def (k : ℕ) :
    nibbleConcConst k = 2304 * (9 ^ k : ℝ) * ((k + 1 : ℝ) ^ 5) :=
  rfl

/-- `nibbleConcConst k` is strictly positive for all `k`. -/
theorem nibbleConcConst_pos (k : ℕ) : 0 < nibbleConcConst k := by
  rw [nibbleConcConst_def]
  positivity

/-- Concrete evaluation `nibbleConcConst 2 = 45349632`. -/
theorem nibbleConcConst_two_eq : nibbleConcConst 2 = 45349632 := by
  rw [nibbleConcConst_def]
  norm_num

private lemma three_pow_sq_eq_nine_pow (k : ℕ) : ((3 ^ k : ℝ) ^ 2) = 9 ^ k := by
  rw [← pow_mul, mul_comm, pow_mul]
  norm_num

/-- **Shift-Free Gaussian Concentration for `#(puncturedSurvivingList H L ω e)`**:
for every `e ∈ H.edges` (`1 ≤ k`, `1 ≤ ℓ`, `#(L e) = ℓ`, `0 ≤ s`),
`P.real {ω | s ≤ |#(puncturedSurvivingList H L ω e) - ∫ y, #(puncturedSurvivingList H L y e) ∂P|}
  ≤ 3 ^ k * exp 16 * exp (-(s ^ 2) / (nibbleConcConst k * ℓ))`. -/
theorem measureReal_abs_card_puncturedSurvivingList_sub_integral_ge
    {H : UniformHypergraph k V} {L : Finset V → Finset ℕ} {ℓ D : ℕ} {θ : ℝ}
    (hk : 1 ≤ k) (hℓ : 1 ≤ ℓ) {e : Finset V} (he : e ∈ H.edges) (hLe : #(L e) = ℓ)
    {s : ℝ} (hs : 0 ≤ s) :
    (nibbleMeasure H L ℓ D θ).real
        {ω | s ≤ |(#(puncturedSurvivingList H L ω e) : ℝ) -
          ∫ y, (#(puncturedSurvivingList H L y e) : ℝ) ∂(nibbleMeasure H L ℓ D θ)|} ≤
      (3 ^ k : ℝ) * Real.exp 16 *
        Real.exp (-(s ^ 2) / (nibbleConcConst k * (ℓ : ℝ))) := by
  let φ : Fin k ≃ ↥e :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, H.edge_card e he])).symm
  let sgn : (Fin k → Fin 3) → ℝ := fun τ ↦ ∏ i : Fin k, modeSign (τ i)
  have hsgn : ∀ τ : Fin k → Fin 3, |sgn τ| ≤ 1 := fun τ ↦ by
    dsimp only [sgn]
    rw [Finset.abs_prod]
    exact prod_le_one₀ (fun _ _ ↦ abs_nonneg _) fun i _ ↦ abs_modeSign_le_one (τ i)
  have hZ_eq : ∀ ω : NibbleConfig H L,
      (#(puncturedSurvivingList H L ω e) : ℝ) =
        ∑ τ : Fin k → Fin 3, sgn τ * listMonomial L he τ ω := by
    intro ω
    have hpunc_set : puncturedSurvivingList H L ω e =
        @Finset.filter ℕ (fun γ ↦ ∀ u ∈ e, ¬ puncturedVertexForbid H L ω e u γ)
          (Classical.decPred _) (L e) := by
      ext γ
      rw [mem_puncturedSurvivingList_iff, @Finset.mem_filter ℕ _ (Classical.decPred _)]
    rw [hpunc_set, card_filter_eq_sum_propInd (L e) _ (Classical.decPred _)]
    have heach_γ : ∀ γ ∈ L e,
        propInd (∀ u ∈ e, ¬ puncturedVertexForbid H L ω e u γ) =
          ∑ τ : Fin k → Fin 3,
            sgn τ * propInd (∀ i : Fin k, puncAtom H L ω e (φ i).val γ (τ i)) := by
      intro γ _
      have hiff_ind : propInd (∀ u ∈ e, ¬ puncturedVertexForbid H L ω e u γ) =
          propInd (∀ i ∈ Finset.univ, ¬ puncturedVertexForbid H L ω e (φ i).val γ) :=
        propInd_iff ⟨fun hall i _ ↦ hall (φ i).val (φ i).property,
          fun hall u hu ↦ by simpa using hall (φ.symm ⟨u, hu⟩) (mem_univ _)⟩
      rw [hiff_ind, ← prod_propInd]
      simp_rw [← sum_modeSign_puncAtom_eq H L ω e _ γ]
      rw [Fintype.prod_sum]
      refine Finset.sum_congr rfl fun τ _ ↦ ?_
      rw [Finset.prod_mul_distrib, prod_propInd,
        propInd_iff ⟨fun h i ↦ h i (mem_univ i), fun h i _ ↦ h i⟩]
    rw [Finset.sum_congr rfl heach_γ, Finset.sum_comm]
    refine Finset.sum_congr rfl fun τ _ ↦ ?_
    rw [← Finset.mul_sum]
    rfl
  have hF_bdd : ∀ τ : Fin k → Fin 3, ∃ B : ℝ, ∀ ω, |listMonomial L he τ ω| ≤ B := fun τ ↦
    ⟨(ℓ : ℝ), fun ω ↦ by
      dsimp only [listMonomial]
      rw [abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ propInd_nonneg _)]
      exact (sum_le_sum fun _ _ ↦ propInd_le_one _).trans_eq
        (by rw [sum_const, hLe, nsmul_eq_mul, mul_one])⟩
  have hψ_pos : 0 < ((4 * k : ℕ) : ℝ) * (ℓ : ℝ) :=
    mul_pos (Nat.cast_pos.mpr (by omega)) (Nat.cast_pos.mpr hℓ)
  have hraw := measureReal_abs_signedSum_sub_integral_ge_le (nibbleCoordMeasure H L ℓ D θ)
    sgn (fun τ ↦ listMonomial L he τ) hsgn hZ_eq hF_bdd (by norm_num : (0 : ℝ) < 2) hψ_pos
    (fun τ ↦ listMonomial_lip_two he τ) (fun τ ↦ listMonomial_certifiable he hLe τ) hs
  rw [← nibbleMeasure_def] at hraw
  have hcard_κ : (Fintype.card (Fin k → Fin 3) : ℝ) = 3 ^ k := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
  rw [hcard_κ] at hraw
  refine hraw.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity))
  have hden_le : 16 * (3 ^ k : ℝ) ^ 2 * 2 ^ 2 * (((4 * k : ℕ) : ℝ) * (ℓ : ℝ)) ≤
      nibbleConcConst k * (ℓ : ℝ) := by
    rw [nibbleConcConst_def, three_pow_sq_eq_nine_pow, Nat.cast_mul, Nat.cast_ofNat]
    have hk5 : (k : ℝ) ≤ (k + 1 : ℝ) ^ 5 :=
      (by linarith : (k : ℝ) ≤ (k : ℝ) + 1).trans
        (le_self_pow₀ (show (1 : ℝ) ≤ (k : ℝ) + 1 by
          linarith [show (0 : ℝ) ≤ k by positivity]) (by decide))
    nlinarith [show (0 : ℝ) ≤ (9 ^ k : ℝ) * (ℓ : ℝ) by positivity]
  have hden1_pos :
      0 < 16 * (3 ^ k : ℝ) ^ 2 * 2 ^ 2 * (((4 * k : ℕ) : ℝ) * (ℓ : ℝ)) := by positivity
  rw [neg_div, neg_div, neg_le_neg_iff]
  exact div_le_div_of_nonneg_left (sq_nonneg s) hden1_pos hden_le

/-- **Shift-Free Gaussian Concentration for `#(survivingList H L ω e)`**:
since `|#(survivingList) - #(puncturedSurvivingList)| ≤ 1` pointwise everywhere, for `4 ≤ s`,
`P.real {ω | s ≤ |#(survivingList H L ω e) - ∫ y, #(survivingList H L y e) ∂P|}
  ≤ 3 ^ k * exp 16 * exp (-(s ^ 2) / (4 * nibbleConcConst k * ℓ))`. -/
theorem measureReal_abs_card_survivingList_sub_integral_ge
    {H : UniformHypergraph k V} {L : Finset V → Finset ℕ} {ℓ D : ℕ} {θ : ℝ}
    (hk : 1 ≤ k) (hℓ : 1 ≤ ℓ) {e : Finset V} (he : e ∈ H.edges) (hLe : #(L e) = ℓ)
    {s : ℝ} (hs : 4 ≤ s) :
    (nibbleMeasure H L ℓ D θ).real
        {ω | s ≤ |(#(survivingList H L ω e) : ℝ) -
          ∫ y, (#(survivingList H L y e) : ℝ) ∂(nibbleMeasure H L ℓ D θ)|} ≤
      (3 ^ k : ℝ) * Real.exp 16 *
        Real.exp (-(s ^ 2) / (4 * nibbleConcConst k * (ℓ : ℝ))) := by
  let P := nibbleMeasure H L ℓ D θ
  have hint_s : Integrable (fun ω ↦ (#(survivingList H L ω e) : ℝ)) P :=
    Integrable.of_bound
      (show Measurable _ from fun t _ ↦ (Set.to_countable _).measurableSet).aestronglyMeasurable
      (ℓ : ℝ) (Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
        exact_mod_cast (card_le_card (survivingList_subset H L ω e)).trans_eq hLe)
  have hint_p : Integrable (fun ω ↦ (#(puncturedSurvivingList H L ω e) : ℝ)) P :=
    Integrable.of_bound
      (show Measurable _ from fun t _ ↦ (Set.to_countable _).measurableSet).aestronglyMeasurable
      (ℓ : ℝ) (Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
        have hsub : puncturedSurvivingList H L ω e ⊆ L e := fun _ hγ ↦
          (mem_puncturedSurvivingList_iff.mp hγ).1
        exact_mod_cast (card_le_card hsub).trans_eq hLe)
  have hmean_diff :
      |∫ y, (#(survivingList H L y e) : ℝ) ∂P -
          ∫ y, (#(puncturedSurvivingList H L y e) : ℝ) ∂P| ≤ 1 := by
    rw [← integral_sub hint_s hint_p]
    refine abs_integral_le_integral_abs.trans ?_
    calc ∫ y, |(#(survivingList H L y e) : ℝ) - (#(puncturedSurvivingList H L y e) : ℝ)| ∂P
        ≤ ∫ _y, (1 : ℝ) ∂P := integral_mono (hint_s.sub hint_p).abs (integrable_const 1)
            fun y ↦ abs_card_survivingList_sub_punctured_le_one H L y e
      _ = 1 := by rw [integral_const, probReal_univ, one_smul]
  have hsub_ev : {ω | s ≤ |(#(survivingList H L ω e) : ℝ) -
      ∫ y, (#(survivingList H L y e) : ℝ) ∂P|} ⊆
      {ω | s / 2 ≤ |(#(puncturedSurvivingList H L ω e) : ℝ) -
        ∫ y, (#(puncturedSurvivingList H L y e) : ℝ) ∂P|} := by
    intro ω hω
    dsimp only [Set.mem_ofPred_eq] at hω ⊢
    have hpt := abs_card_survivingList_sub_punctured_le_one H L ω e
    have htri1 := abs_sub_le (#(survivingList H L ω e) : ℝ)
      (#(puncturedSurvivingList H L ω e) : ℝ) (∫ y, (#(survivingList H L y e) : ℝ) ∂P)
    have htri2 := abs_sub_le (#(puncturedSurvivingList H L ω e) : ℝ)
      (∫ y, (#(puncturedSurvivingList H L y e) : ℝ) ∂P)
      (∫ y, (#(survivingList H L y e) : ℝ) ∂P)
    rw [abs_sub_comm (∫ y, (#(puncturedSurvivingList H L y e) : ℝ) ∂P)] at htri2
    linarith
  calc P.real {ω | s ≤ |(#(survivingList H L ω e) : ℝ) -
        ∫ y, (#(survivingList H L y e) : ℝ) ∂P|}
      ≤ P.real {ω | s / 2 ≤ |(#(puncturedSurvivingList H L ω e) : ℝ) -
          ∫ y, (#(puncturedSurvivingList H L y e) : ℝ) ∂P|} := measureReal_mono hsub_ev
    _ ≤ (3 ^ k : ℝ) * Real.exp 16 *
          Real.exp (-((s / 2) ^ 2) / (nibbleConcConst k * (ℓ : ℝ))) :=
        measureReal_abs_card_puncturedSurvivingList_sub_integral_ge hk hℓ he hLe (by linarith)
    _ = (3 ^ k : ℝ) * Real.exp 16 *
          Real.exp (-(s ^ 2) / (4 * nibbleConcConst k * (ℓ : ℝ))) := by
        congr 2
        have hpos : 0 < nibbleConcConst k * (ℓ : ℝ) :=
          mul_pos (nibbleConcConst_pos k) (Nat.cast_pos.mpr hℓ)
        field_simp [hpos.ne']
        ring

/-- **Shift-Free Gaussian Concentration for `puncturedSurvivingDegree H L ω v γ`**:
for every vertex `v : V` and color `γ : ℕ` in a linear `k`-uniform hypergraph (`1 ≤ k`, `1 ≤ ℓ`,
`D ≤ ℓ`, `0 ≤ s`),
`P.real {ω | s ≤ |puncturedSurvivingDegree H L ω v γ - ∫ y, puncturedSurvivingDegree H L y v γ ∂P|}
  ≤ 3 ^ k * exp 16 * exp (-(s ^ 2) / (nibbleConcConst k * ℓ))`. -/
theorem measureReal_abs_puncturedSurvivingDegree_sub_integral_ge
    {H : UniformHypergraph k V} (hlin : H.IsLinear) {L : Finset V → Finset ℕ}
    {ℓ D : ℕ} {θ : ℝ} (hk : 1 ≤ k) (hℓ : 1 ≤ ℓ)
    (hD : ∀ u : V, ∀ η : ℕ, H.colorDegree L u η ≤ D) (hDℓ : D ≤ ℓ)
    (v : V) (γ : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    (nibbleMeasure H L ℓ D θ).real
        {ω | s ≤ |(puncturedSurvivingDegree H L ω v γ : ℝ) -
          ∫ y, (puncturedSurvivingDegree H L y v γ : ℝ) ∂(nibbleMeasure H L ℓ D θ)|} ≤
      (3 ^ k : ℝ) * Real.exp 16 *
        Real.exp (-(s ^ 2) / (nibbleConcConst k * (ℓ : ℝ))) := by
  let κ := Fin 3 × (Fin (k - 1) → Fin 3)
  let sgn : κ → ℝ := fun p ↦ modeSign p.1 * ∏ i : Fin (k - 1), modeSign (p.2 i)
  have hsgn : ∀ p : κ, |sgn p| ≤ 1 := fun p ↦ by
    dsimp only [sgn]
    rw [abs_mul, Finset.abs_prod, ← one_mul (1 : ℝ)]
    exact mul_le_mul (abs_modeSign_le_one p.1)
      (prod_le_one₀ (fun _ _ ↦ abs_nonneg _) fun i _ ↦ abs_modeSign_le_one (p.2 i))
      (prod_nonneg fun _ _ ↦ abs_nonneg _) zero_le_one
  have hZ_eq : ∀ ω : NibbleConfig H L,
      (puncturedSurvivingDegree H L ω v γ : ℝ) = ∑ p : κ, sgn p * degMonomial H L v γ p ω := by
    intro ω
    rw [puncturedSurvivingDegree_def,
      card_filter_eq_sum_propInd (H.colorIncEdges L v γ) _ (Classical.decPred _),
      ← Finset.sum_attach]
    have heach_f : ∀ f ∈ (H.colorIncEdges L v γ).attach,
        propInd (¬ edgeOfficiallyColored H L ω f.val ∧
          ∀ w ∈ f.val.erase v, ¬ vertexForbid H L ω w γ) =
        ∑ p : κ, sgn p * propInd (edgeAtom H L ω f.val p.1 ∧
          ∀ i : Fin (k - 1),
            puncAtom H L ω f.val (puncturedEdgeEquiv f.property i).val γ (p.2 i)) := by
      intro f _
      let φ_f := puncturedEdgeEquiv f.property
      have hγ_f : γ ∈ L f.val := (mem_colorIncEdges_iff.mp f.property).2.2
      have hind_eq1 : propInd (¬ edgeOfficiallyColored H L ω f.val ∧
          ∀ w ∈ f.val.erase v, ¬ vertexForbid H L ω w γ) =
          propInd (¬ edgeOfficiallyColored H L ω f.val) *
            propInd (∀ i ∈ (univ : Finset (Fin (k - 1))),
              ¬ puncturedVertexForbid H L ω f.val (φ_f i).val γ) := by
        rw [← propInd_and]
        refine propInd_iff (and_congr_right fun hn_col ↦ ?_)
        have hn_ret : ¬ edgeRetains H L ω f.val γ := fun hr ↦ hn_col ⟨γ, hγ_f, hr⟩
        exact ⟨fun hall i _ hp ↦ hall (φ_f i).val (φ_f i).property
          ((vertexForbid_iff_punctured_of_not_edgeRetains hn_ret).mpr hp),
          fun hall w hw hv_f ↦ hall (φ_f.symm ⟨w, hw⟩) (mem_univ _)
            (by simpa using (vertexForbid_iff_punctured_of_not_edgeRetains hn_ret).mp hv_f)⟩
      rw [hind_eq1, ← prod_propInd, ← sum_modeSign_edgeAtom_eq H L ω f.val]
      simp_rw [← sum_modeSign_puncAtom_eq H L ω f.val _ γ]
      rw [Fintype.prod_sum, Fintype.sum_prod_type, Finset.sum_mul]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun τ _ ↦ ?_
      have hp_univ : propInd (∀ i ∈ (univ : Finset (Fin (k - 1))),
            puncAtom H L ω f.val (φ_f i).val γ (τ i)) =
          propInd (∀ i : Fin (k - 1), puncAtom H L ω f.val (φ_f i).val γ (τ i)) :=
        propInd_iff ⟨fun h i ↦ h i (mem_univ i), fun h i _ ↦ h i⟩
      rw [Finset.prod_mul_distrib, prod_propInd, propInd_and, hp_univ]
      dsimp only [sgn]
      ring
    rw [Finset.sum_congr rfl heach_f, Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [← Finset.mul_sum]
    rfl
  have hF_bdd : ∀ p : κ, ∃ B : ℝ, ∀ ω, |degMonomial H L v γ p ω| ≤ B := fun p ↦
    ⟨(ℓ : ℝ), fun ω ↦ by
      dsimp only [degMonomial]
      rw [abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ propInd_nonneg _)]
      exact (sum_le_sum fun _ _ ↦ propInd_le_one _).trans (by
        rw [sum_const, card_attach, nsmul_eq_mul, mul_one]
        exact_mod_cast (hD v γ).trans hDℓ)⟩
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hc_pos : 0 < 6 * (k : ℝ) ^ 2 := by positivity
  have hψ_pos : 0 < ((4 * k : ℕ) : ℝ) * (ℓ : ℝ) :=
    mul_pos (Nat.cast_pos.mpr (by omega)) (Nat.cast_pos.mpr hℓ)
  have hraw := measureReal_abs_signedSum_sub_integral_ge_le (nibbleCoordMeasure H L ℓ D θ)
    sgn (fun p ↦ degMonomial H L v γ p) hsgn hZ_eq hF_bdd hc_pos hψ_pos
    (fun p ↦ degMonomial_lip hlin hk v γ p)
    (fun p ↦ degMonomial_certifiable hk hD hDℓ v γ p) hs
  rw [← nibbleMeasure_def] at hraw
  have hcard_κ : (Fintype.card κ : ℝ) = 3 ^ k := by
    dsimp only [κ]
    rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
      Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, ← pow_succ', show k - 1 + 1 = k by omega]
  rw [hcard_κ] at hraw
  refine hraw.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity))
  have hden_le :
      16 * (3 ^ k : ℝ) ^ 2 * (6 * (k : ℝ) ^ 2) ^ 2 * (((4 * k : ℕ) : ℝ) * (ℓ : ℝ)) ≤
        nibbleConcConst k * (ℓ : ℝ) := by
    rw [nibbleConcConst_def, three_pow_sq_eq_nine_pow, Nat.cast_mul, Nat.cast_ofNat]
    have hk5 : (k : ℝ) ^ 5 ≤ (k + 1 : ℝ) ^ 5 :=
      pow_le_pow_left₀ (Nat.cast_nonneg k) (by linarith) 5
    have hlhs : 16 * (9 ^ k : ℝ) * (6 * (k : ℝ) ^ 2) ^ 2 * (4 * (k : ℝ) * (ℓ : ℝ)) =
        2304 * (9 ^ k : ℝ) * ((k : ℝ) ^ 5) * (ℓ : ℝ) := by ring
    rw [hlhs]
    nlinarith [show (0 : ℝ) ≤ 2304 * (9 ^ k : ℝ) * (ℓ : ℝ) by positivity]
  have hden1_pos :
      0 < 16 * (3 ^ k : ℝ) ^ 2 * (6 * (k : ℝ) ^ 2) ^ 2 * (((4 * k : ℕ) : ℝ) * (ℓ : ℝ)) := by
    positivity
  rw [neg_div, neg_div, neg_le_neg_iff]
  exact div_le_div_of_nonneg_left (sq_nonneg s) hden1_pos hden_le

end MainConcentrationBounds

/-- Unfolding characterization of `TauCeti.UniformHypergraph.tentRet`. -/
@[scoped simp]
theorem tentRet_iff {k : ℕ} {V : Type*} [DecidableEq V]
    (H : UniformHypergraph k V) (L : Finset V → Finset ℕ)
    (ω : NibbleConfig H L) (g : Finset V) (γ : ℕ) :
    tentRet H L ω g γ ↔ tentativeChoice ω g = some γ ∧ retCoin ω g γ = true :=
  Iff.rfl

end TauCeti.UniformHypergraph
