module

public import PaperLib.AlgebraicGeometry.FlagVariety.MultiplicativeHorn.Alcove
public import PaperLib.AlgebraicGeometry.FlagVariety.MultiplicativeHorn.QuantumSchubert

/-!
# The Multiplicative Horn Condition and Locus on the Special Unitary Group

This module formalizes the quantum Horn linear-inequality predicate
`PaperLib.AlgebraicGeometry.quantumHornCondition`, the realizable eigenvalue locus
`PaperLib.AlgebraicGeometry.multiplicativeHornLocus` on
`Matrix.specialUnitaryGroup (Fin n) ℂ`, and the Agnihotri–Woodward–Teleman–Belkale
characterization predicate `PaperLib.AlgebraicGeometry.MultiplicativeHornProperty n s`, proves
polyhedral degree bounds, compactness, closedness, permutation symmetry, and target-conjugacy
reductions, establishes conditional convexity and target-conjugacy consequences under
`MultiplicativeHornProperty`, and proves unconditional base cases (`n ≤ 1`, `s = 0`, `s = 1`)
alongside sharpness counterexamples.

## Main declarations

* `PaperLib.AlgebraicGeometry.quantumHornCondition`,
  `PaperLib.AlgebraicGeometry.quantumHornCondition_iff`,
  `PaperLib.AlgebraicGeometry.quantumHornCondition_zero`,
  `PaperLib.AlgebraicGeometry.convex_setOf_quantumHornCondition`,
  `PaperLib.AlgebraicGeometry.isClosed_setOf_quantumHornCondition`,
  `PaperLib.AlgebraicGeometry.quantumHornCondition_comp_perm`,
  `PaperLib.AlgebraicGeometry.quantumHornCondition_comp_perm_iff`,
  `PaperLib.AlgebraicGeometry.le_mul_sub_of_grassmannianGW_ne_zero`,
  `PaperLib.AlgebraicGeometry.le_mul_sub_of_grassmannianGW_eq_one`,
  `PaperLib.AlgebraicGeometry.quantumHornCondition_iff_bounded`:
  the quantum Horn linear-inequality predicate on `(Fin s → Fin n → ℝ)`, its convexity, closedness,
  `Equiv.Perm (Fin s)`-symmetry, and finite degree bound `d ≤ s * r * (n - r)`.
* `PaperLib.AlgebraicGeometry.multiplicativeHornLocus`,
  `PaperLib.AlgebraicGeometry.mem_multiplicativeHornLocus_iff`,
  `PaperLib.AlgebraicGeometry.zero_mem_multiplicativeHornLocus`,
  `PaperLib.AlgebraicGeometry.multiplicativeHornLocus_subset_pi_alcove`,
  `PaperLib.AlgebraicGeometry.isCompact_multiplicativeHornLocus`,
  `PaperLib.AlgebraicGeometry.isClosed_multiplicativeHornLocus`,
  `PaperLib.AlgebraicGeometry.mem_multiplicativeHornLocus_comp_perm`,
  `PaperLib.AlgebraicGeometry.mem_multiplicativeHornLocus_comp_perm_iff`,
  `PaperLib.AlgebraicGeometry.specialUnitary_exists_prod_mem_conjClass_iff_mem_locus`:
  the realizable eigenvalue locus `ℋ(n, s) ⊆ Δ(n)^s` of ordered `s`-tuples in `SU(n)` with product
  `1`, its compactness, closedness, `Equiv.Perm (Fin s)`-symmetry, and `(s + 1)`-factor
  target-conjugacy reduction.
* `PaperLib.AlgebraicGeometry.MultiplicativeHornProperty`,
  `PaperLib.AlgebraicGeometry.multiplicativeHornProperty_iff`:
  the Agnihotri–Woodward–Teleman–Belkale equivalence between product realization in `SU(n)` and
  `quantumHornCondition` for rank `n` and `s` conjugacy classes.
* `PaperLib.AlgebraicGeometry.convex_multiplicativeHornLocus`,
  `PaperLib.AlgebraicGeometry.specialUnitary_exists_prod_mem_conjClass_iff_quantumHorn`:
  convexity and target-conjugacy quantum Horn consequences conditional on
  `MultiplicativeHornProperty`.
* `PaperLib.AlgebraicGeometry.specialUnitary_exists_prod_eq_one_of_le_one`,
  `PaperLib.AlgebraicGeometry.quantumHornCondition_of_le_one`,
  `PaperLib.AlgebraicGeometry.multiplicativeHornProperty_of_le_one`,
  `PaperLib.AlgebraicGeometry.specialUnitary_exists_prod_fin_zero`,
  `PaperLib.AlgebraicGeometry.quantumHornCondition_fin_zero`,
  `PaperLib.AlgebraicGeometry.multiplicativeHornProperty_fin_zero`,
  `PaperLib.AlgebraicGeometry.quantumHornCondition_fin_one_iff_eq_zero`,
  `PaperLib.AlgebraicGeometry.specialUnitary_exists_prod_fin_one_iff_quantumHornCondition`,
  `PaperLib.AlgebraicGeometry.multiplicativeHornProperty_fin_one`,
  `PaperLib.AlgebraicGeometry.classical_horn_holds_central_su2_fin_three`,
  `PaperLib.AlgebraicGeometry.not_exists_prod_eq_one_central_su2_fin_three_and_quantum_violation`,
  `PaperLib.AlgebraicGeometry.exists_prod_eq_one_and_not_quantumHornCondition_outside_alcove`:
  unconditional base cases (`n ≤ 1`, `s = 0`, `s = 1`) and `SU(2)` sharpness counterexamples.

## References

* Nathan Grieve, *About the Bohr-Sommerfeld polytope and the multiplicative
  $\operatorname{SU}(2)$-eigenvalue problem for the trinion*, arXiv:2506.16681 (2025) (source
  licensed under CC BY 4.0).
-/

public section

namespace PaperLib.AlgebraicGeometry

/-! ### 1. Quantum Horn Condition and Multiplicative Horn Locus -/

/-- The **quantum Horn condition** on an `s`-tuple of real `n`-vectors `α : Fin s → Fin n → ℝ`:
for all integers `0 < r < n`, all degrees `d : ℕ`, and all `s`-tuples `I` of `r`-element subsets of
`Fin n` whose Grassmannian Gromov–Witten invariant `⟨σ_{I_0}, …, σ_{I_{s - 1}}⟩_d` equals `1`, the
subset-sum inequality `∑ j, ∑ k ∈ I j, α j k ≤ d` holds. -/
def quantumHornCondition {n s : ℕ} (α : Fin s → Fin n → ℝ) : Prop :=
  ∀ (r d : ℕ) (hr₀ : 0 < r) (hrn : r < n) (I : Fin s → Finset (Fin n))
    (hI : ∀ j : Fin s, (I j).card = r),
    grassmannianGW r n hr₀ hrn I hI d = 1 → ∑ j : Fin s, ∑ k ∈ I j, α j k ≤ (d : ℝ)

@[grind =]
theorem quantumHornCondition_iff {n s : ℕ} {α : Fin s → Fin n → ℝ} :
    quantumHornCondition α ↔
      ∀ (r d : ℕ) (hr₀ : 0 < r) (hrn : r < n) (I : Fin s → Finset (Fin n))
        (hI : ∀ j : Fin s, (I j).card = r),
        grassmannianGW r n hr₀ hrn I hI d = 1 → ∑ j : Fin s, ∑ k ∈ I j, α j k ≤ (d : ℝ) :=
  Iff.rfl

/-- The zero `s`-tuple satisfies `quantumHornCondition` for all `n, s : ℕ`. -/
theorem quantumHornCondition_zero (n s : ℕ) :
    quantumHornCondition (0 : Fin s → Fin n → ℝ) := by
  intro _ d _ _ _ _ _
  simp only [Pi.zero_apply, Finset.sum_const_zero]
  exact Nat.cast_nonneg d

/-- The set of `s`-tuples satisfying `quantumHornCondition` is convex in `Fin s → Fin n → ℝ`. -/
theorem convex_setOf_quantumHornCondition (n s : ℕ) :
    Convex ℝ {α : Fin s → Fin n → ℝ | quantumHornCondition α} := by
  intro α hα β hβ a b ha hb hab r d hr₀ hrn I hI hgw
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
  calc
    a * ∑ j : Fin s, ∑ k ∈ I j, α j k + b * ∑ j : Fin s, ∑ k ∈ I j, β j k
      ≤ a * (d : ℝ) + b * (d : ℝ) :=
        add_le_add (mul_le_mul_of_nonneg_left (hα r d hr₀ hrn I hI hgw) ha)
          (mul_le_mul_of_nonneg_left (hβ r d hr₀ hrn I hI hgw) hb)
    _ = (a + b) * (d : ℝ) := by ring
    _ = (d : ℝ) := by rw [hab, one_mul]

/-- The set of `s`-tuples satisfying `quantumHornCondition` is closed in `Fin s → Fin n → ℝ`. -/
theorem isClosed_setOf_quantumHornCondition (n s : ℕ) :
    IsClosed {α : Fin s → Fin n → ℝ | quantumHornCondition α} := by
  have heq : {α : Fin s → Fin n → ℝ | quantumHornCondition α} =
      ⋂ (r : ℕ) (d : ℕ) (hr₀ : 0 < r) (hrn : r < n) (I : Fin s → Finset (Fin n))
        (hI : ∀ j : Fin s, (I j).card = r)
        (_ : grassmannianGW r n hr₀ hrn I hI d = 1),
        {α : Fin s → Fin n → ℝ | ∑ j : Fin s, ∑ k ∈ I j, α j k ≤ (d : ℝ)} := by
    ext α
    simp [quantumHornCondition_iff]
  rw [heq]
  refine isClosed_iInter fun r ↦ isClosed_iInter fun d ↦ isClosed_iInter fun _ ↦
    isClosed_iInter fun _ ↦ isClosed_iInter fun I ↦ isClosed_iInter fun _ ↦
    isClosed_iInter fun _ ↦ isClosed_le ?_ continuous_const
  fun_prop

/-- Reindexing factors along a permutation `σ : Equiv.Perm (Fin s)` preserves
`quantumHornCondition`. -/
theorem quantumHornCondition_comp_perm {n s : ℕ} {α : Fin s → Fin n → ℝ}
    (σ : Equiv.Perm (Fin s)) (h : quantumHornCondition α) :
    quantumHornCondition (α ∘ σ) := by
  intro r d hr₀ hrn I hI hgw
  have hgw' : grassmannianGW r n hr₀ hrn (I ∘ σ.symm) (fun j ↦ hI (σ.symm j)) d = 1 := by
    rwa [grassmannianGW_comp_perm]
  have hle := h r d hr₀ hrn (I ∘ σ.symm) (fun j ↦ hI (σ.symm j)) hgw'
  have hsum : (∑ j : Fin s, ∑ k ∈ I j, α (σ j) k) =
      ∑ u : Fin s, ∑ k ∈ I (σ.symm u), α u k := by
    rw [← Equiv.sum_comp σ.symm (fun j ↦ ∑ k ∈ I j, α (σ j) k)]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    simp
  exact hsum ▸ hle

/-- Equivalence of `quantumHornCondition` under permutation of the `s` factors. -/
theorem quantumHornCondition_comp_perm_iff {n s : ℕ} {α : Fin s → Fin n → ℝ}
    (σ : Equiv.Perm (Fin s)) :
    quantumHornCondition (α ∘ σ) ↔ quantumHornCondition α :=
  ⟨fun h ↦ by
    have h' := quantumHornCondition_comp_perm σ.symm h
    have heq : (α ∘ σ) ∘ σ.symm = α := by ext j k; simp
    rwa [heq] at h', quantumHornCondition_comp_perm σ⟩

/-- **Degree bound for nonvanishing Gromov–Witten facets**: whenever
`grassmannianGW r n hr₀ hrn I hI d ≠ 0` (and in particular when it equals `1`), the curve degree
satisfies `d ≤ s * r * (n - r)`. -/
theorem le_mul_sub_of_grassmannianGW_ne_zero {n s r d : ℕ} (hr₀ : 0 < r) (hrn : r < n)
    {I : Fin s → Finset (Fin n)} (hI : ∀ j : Fin s, (I j).card = r)
    (hgw : grassmannianGW r n hr₀ hrn I hI d ≠ 0) :
    d ≤ s * r * (n - r) := by
  have hsum_eq : ∑ j : Fin s, (grassmannianBoxDiagram hrn.le (I j) (hI j)).val.card =
      r * (n - r) + n * d := by
    by_contra hne
    exact hgw (grassmannianGW_eq_zero_of_sum_card_ne r n hr₀ hrn I hI hne)
  have hcard_le : ∀ j : Fin s,
      (grassmannianBoxDiagram hrn.le (I j) (hI j)).val.card ≤ r * (n - r) := fun j ↦ by
    have hle := (grassmannianBoxDiagram hrn.le (I j) (hI j)).le_boxTop
    exact (Finset.card_le_card hle).trans_eq (YoungDiagram.BoxDiagram.card_boxTop r (n - r))
  have hsum_le : ∑ j : Fin s, (grassmannianBoxDiagram hrn.le (I j) (hI j)).val.card ≤
      s * (r * (n - r)) := by
    calc
      ∑ j : Fin s, (grassmannianBoxDiagram hrn.le (I j) (hI j)).val.card
        ≤ ∑ _ : Fin s, r * (n - r) := Finset.sum_le_sum fun j _ ↦ hcard_le j
      _ = s * (r * (n - r)) := by simp
  rw [hsum_eq, ← Nat.mul_assoc] at hsum_le
  have hd_le : 1 * d ≤ n * d := Nat.mul_le_mul_right d (by omega)
  omega

/-- Whenever `grassmannianGW r n hr₀ hrn I hI d = 1`, the degree satisfies `d ≤ s * r * (n - r)`. -/
theorem le_mul_sub_of_grassmannianGW_eq_one {n s r d : ℕ} (hr₀ : 0 < r) (hrn : r < n)
    {I : Fin s → Finset (Fin n)} (hI : ∀ j : Fin s, (I j).card = r)
    (hgw : grassmannianGW r n hr₀ hrn I hI d = 1) :
    d ≤ s * r * (n - r) :=
  le_mul_sub_of_grassmannianGW_ne_zero hr₀ hrn hI (by rw [hgw]; exact one_ne_zero)

/-- `quantumHornCondition` is equivalent to the finitely bounded system restricting `d` to
`d ≤ s * r * (n - r)`. -/
theorem quantumHornCondition_iff_bounded {n s : ℕ} {α : Fin s → Fin n → ℝ} :
    quantumHornCondition α ↔
      ∀ (r d : ℕ) (hr₀ : 0 < r) (hrn : r < n), d ≤ s * r * (n - r) →
        ∀ (I : Fin s → Finset (Fin n)) (hI : ∀ j : Fin s, (I j).card = r),
          grassmannianGW r n hr₀ hrn I hI d = 1 → ∑ j : Fin s, ∑ k ∈ I j, α j k ≤ (d : ℝ) :=
  ⟨fun h r d hr₀ hrn _ I hI hgw ↦ h r d hr₀ hrn I hI hgw,
    fun h r d hr₀ hrn I hI hgw ↦
      h r d hr₀ hrn (le_mul_sub_of_grassmannianGW_eq_one hr₀ hrn hI hgw) I hI hgw⟩

/-- The **multiplicative Horn locus** `ℋ(n, s) ⊆ (ℝ^n)^s`, consisting of all `s`-tuples
`α : Fin s → Fin n → ℝ` of Weyl alcove vectors `α j ∈ Δ(n)` realized by matrices
`A_0, …, A_{s - 1} ∈ SU(n)` in the respective conjugacy classes satisfying `A_0 ⋯ A_{s - 1} = 1`. -/
def multiplicativeHornLocus (n s : ℕ) : Set (Fin s → Fin n → ℝ) :=
  {α | ∃ (hα : ∀ j : Fin s, α j ∈ PaperLib.Matrix.specialUnitaryAlcove n),
    ∃ A : Fin s → Matrix.specialUnitaryGroup (Fin n) ℂ,
      (∀ j : Fin s, A j ∈ PaperLib.Matrix.specialUnitaryAlcoveConjClass (α j) (hα j).2.2) ∧
        (List.ofFn A).prod = 1}

@[grind =]
theorem mem_multiplicativeHornLocus_iff {n s : ℕ} {α : Fin s → Fin n → ℝ} :
    α ∈ multiplicativeHornLocus n s ↔
      ∃ (hα : ∀ j : Fin s, α j ∈ PaperLib.Matrix.specialUnitaryAlcove n),
        ∃ A : Fin s → Matrix.specialUnitaryGroup (Fin n) ℂ,
          (∀ j : Fin s, A j ∈ PaperLib.Matrix.specialUnitaryAlcoveConjClass (α j) (hα j).2.2) ∧
            (List.ofFn A).prod = 1 :=
  Iff.rfl

/-- The zero `s`-tuple belongs to `multiplicativeHornLocus n s`, witnessed by `A_j = 1`. -/
theorem zero_mem_multiplicativeHornLocus (n s : ℕ) :
    (0 : Fin s → Fin n → ℝ) ∈ multiplicativeHornLocus n s := by
  rw [mem_multiplicativeHornLocus_iff]
  refine ⟨fun _ ↦ PaperLib.Matrix.zero_mem_specialUnitaryAlcove n, fun _ ↦ 1, fun j ↦ ?_, ?_⟩
  · rw [PaperLib.Matrix.mem_specialUnitaryAlcoveConjClass_iff]
    change IsConj (1 : Matrix.specialUnitaryGroup (Fin n) ℂ)
      (PaperLib.Matrix.specialUnitaryAlcoveDiag (0 : Fin n → ℝ) _)
    rw [PaperLib.Matrix.specialUnitaryAlcoveDiag_zero]
  · simp [List.prod_replicate]

/-- Every element of `multiplicativeHornLocus n s` lies in the `s`-fold product of the Weyl alcove
`Δ(n)`. -/
theorem multiplicativeHornLocus_subset_pi_alcove (n s : ℕ) :
    multiplicativeHornLocus n s ⊆
      Set.univ.pi fun _ : Fin s ↦ PaperLib.Matrix.specialUnitaryAlcove n := by
  intro α hα j _
  exact (mem_multiplicativeHornLocus_iff.mp hα).1 j

private theorem continuous_specialUnitaryAlcoveDiag (n : ℕ) :
    Continuous (fun α : PaperLib.Matrix.specialUnitaryAlcove n ↦
      PaperLib.Matrix.specialUnitaryAlcoveDiag α.val α.property.2.2) := by
  rw [continuous_induced_rng]
  refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
  by_cases hij : i = j
  · subst hij
    have hcont : Continuous fun α : PaperLib.Matrix.specialUnitaryAlcove n ↦
        Complex.exp (2 * Real.pi * Complex.I * (α.val i : ℂ)) :=
      Complex.continuous_exp.comp (continuous_const.mul
        (Complex.continuous_ofReal.comp ((continuous_apply i).comp continuous_subtypeVal)))
    simpa [PaperLib.Matrix.coe_specialUnitaryAlcoveDiag] using hcont
  · simpa [PaperLib.Matrix.coe_specialUnitaryAlcoveDiag, hij] using
      (continuous_const : Continuous fun _ : PaperLib.Matrix.specialUnitaryAlcove n ↦ (0 : ℂ))

private theorem continuous_list_ofFn_prod {G : Type*} [TopologicalSpace G] [Monoid G]
    [ContinuousMul G] :
    ∀ s : ℕ, Continuous (fun A : Fin s → G ↦ (List.ofFn A).prod)
  | 0 => by
    simpa using (continuous_const : Continuous fun _ : Fin 0 → G ↦ (1 : G))
  | s + 1 => by
    have hcont : Continuous (fun A : Fin (s + 1) → G ↦
        A 0 * (List.ofFn fun i : Fin s ↦ A i.succ).prod) :=
      (continuous_apply 0).mul
        ((continuous_list_ofFn_prod s).comp (continuous_pi fun i ↦ continuous_apply i.succ))
    simpa [List.ofFn_succ] using hcont

/-- The multiplicative Horn locus `multiplicativeHornLocus n s` is compact in
`Fin s → Fin n → ℝ`. -/
theorem isCompact_multiplicativeHornLocus (n s : ℕ) :
    IsCompact (multiplicativeHornLocus n s) := by
  have : CompactSpace (PaperLib.Matrix.specialUnitaryAlcove n) :=
    isCompact_iff_compactSpace.mp (PaperLib.Matrix.isCompact_specialUnitaryAlcove n)
  let K := (Fin s → PaperLib.Matrix.specialUnitaryAlcove n) ×
    (Fin s → Matrix.specialUnitaryGroup (Fin n) ℂ) ×
    (Fin s → Matrix.specialUnitaryGroup (Fin n) ℂ)
  let S : Set K :=
    {p | (∀ j : Fin s, p.2.2 j * p.2.1 j * (p.2.2 j)⁻¹ =
        PaperLib.Matrix.specialUnitaryAlcoveDiag (p.1 j).val (p.1 j).property.2.2) ∧
      (List.ofFn p.2.1).prod = 1}
  have hS_eq : S =
      (⋂ j : Fin s, {p : K | p.2.2 j * p.2.1 j * (p.2.2 j)⁻¹ =
        PaperLib.Matrix.specialUnitaryAlcoveDiag (p.1 j).val (p.1 j).property.2.2}) ∩
      {p : K | (List.ofFn p.2.1).prod = 1} := by
    ext p
    simp [S]
  have hS_closed : IsClosed S := by
    rw [hS_eq]
    refine IsClosed.inter (isClosed_iInter fun j ↦ isClosed_eq ?_ ?_)
      (isClosed_eq ?_ continuous_const)
    · fun_prop
    · exact (continuous_specialUnitaryAlcoveDiag n).comp ((continuous_apply j).comp continuous_fst)
    · exact (continuous_list_ofFn_prod s).comp (continuous_fst.comp continuous_snd)
  have hS_compact : IsCompact S := hS_closed.isCompact
  let π : K → (Fin s → Fin n → ℝ) := fun p j ↦ (p.1 j).val
  have hπ_cont : Continuous π :=
    continuous_pi fun j ↦ continuous_subtypeVal.comp ((continuous_apply j).comp continuous_fst)
  have himg : π '' S = multiplicativeHornLocus n s := by
    ext α
    simp only [Set.mem_image, S, Set.mem_ofPred_eq, π, mem_multiplicativeHornLocus_iff]
    constructor
    · rintro ⟨⟨β, A, u⟩, ⟨hconj, hprod⟩, rfl⟩
      refine ⟨fun j ↦ (β j).property, A, fun j ↦ ?_, hprod⟩
      rw [PaperLib.Matrix.mem_specialUnitaryAlcoveConjClass_iff]
      exact isConj_iff.mpr ⟨u j, hconj j⟩
    · rintro ⟨hα, A, hA, hprod⟩
      have hu_exists : ∀ j : Fin s, ∃ u : Matrix.specialUnitaryGroup (Fin n) ℂ,
          u * A j * u⁻¹ = PaperLib.Matrix.specialUnitaryAlcoveDiag (α j) (hα j).2.2 :=
        fun j ↦ isConj_iff.mp (PaperLib.Matrix.mem_specialUnitaryAlcoveConjClass_iff.mp (hA j))
      choose u hu using hu_exists
      exact ⟨⟨fun j ↦ ⟨α j, hα j⟩, A, u⟩, ⟨hu, hprod⟩, rfl⟩
  rw [← himg]
  exact hS_compact.image hπ_cont

/-- The multiplicative Horn locus `multiplicativeHornLocus n s` is closed in `Fin s → Fin n → ℝ`. -/
theorem isClosed_multiplicativeHornLocus (n s : ℕ) :
    IsClosed (multiplicativeHornLocus n s) :=
  (isCompact_multiplicativeHornLocus n s).isClosed

private theorem list_ofFn_prod_swap_castSucc_succ {G : Type*} [Group G] :
    ∀ (m : ℕ) (i : Fin m) (A : Fin (m + 1) → G),
      (List.ofFn fun j : Fin (m + 1) ↦
        if j = i.castSucc then A i.castSucc * A i.succ * (A i.castSucc)⁻¹
        else A (Equiv.swap i.castSucc i.succ j)).prod =
      (List.ofFn A).prod
  | 0, i, _ => Fin.elim0 i
  | m + 1, i, A => by
    refine Fin.cases ?_ (fun i' ↦ ?_) i
    · conv_lhs => rw [List.ofFn_succ]; arg 1; arg 2; rw [List.ofFn_succ]
      conv_rhs => rw [List.ofFn_succ]; arg 1; arg 2; rw [List.ofFn_succ]
      rw [List.prod_cons, List.prod_cons, List.prod_cons, List.prod_cons]
      have h0 : (0 : Fin (m + 1)).castSucc = 0 := rfl
      have h0_eq : (if (0 : Fin (m + 2)) = (0 : Fin (m + 1)).castSucc then
          A (0 : Fin (m + 1)).castSucc * A (0 : Fin (m + 1)).succ *
            (A (0 : Fin (m + 1)).castSucc)⁻¹
        else A (Equiv.swap (0 : Fin (m + 1)).castSucc (0 : Fin (m + 1)).succ 0)) =
          A 0 * A (Fin.succ 0) * (A 0)⁻¹ := by
        simp [h0]
      have h1_eq : (if Fin.succ (0 : Fin (m + 1)) = (0 : Fin (m + 1)).castSucc then
          A (0 : Fin (m + 1)).castSucc * A (0 : Fin (m + 1)).succ *
            (A (0 : Fin (m + 1)).castSucc)⁻¹
        else A (Equiv.swap (0 : Fin (m + 1)).castSucc (0 : Fin (m + 1)).succ
          (Fin.succ 0))) = A 0 := by
        have h10 : Fin.succ (0 : Fin (m + 1)) ≠ (0 : Fin (m + 1)).castSucc := by
          rw [h0]
          exact Fin.succ_ne_zero 0
        simp only [h10, ↓reduceIte]
        simp [h0]
      have htail : (List.ofFn fun j : Fin m ↦
          if j.succ.succ = (0 : Fin (m + 1)).castSucc then
            A (0 : Fin (m + 1)).castSucc * A (0 : Fin (m + 1)).succ *
              (A (0 : Fin (m + 1)).castSucc)⁻¹
          else A (Equiv.swap (0 : Fin (m + 1)).castSucc (0 : Fin (m + 1)).succ
            j.succ.succ)) =
          List.ofFn fun j : Fin m ↦ A j.succ.succ := by
        refine congrArg List.ofFn (funext fun j ↦ ?_)
        have hj0 : j.succ.succ ≠ (0 : Fin (m + 1)).castSucc := by
          intro h
          have hv := congrArg Fin.val h
          simp [h0] at hv
        have hj1 : j.succ.succ ≠ (0 : Fin (m + 1)).succ := by
          intro h
          have hv := congrArg Fin.val h
          simp at hv
        simp only [hj0, ↓reduceIte, Equiv.swap_apply_of_ne_of_ne hj0 hj1]
      rw [h0_eq, h1_eq, htail]
      simp only [mul_assoc, inv_mul_cancel_left]
    · have hcast : i'.succ.castSucc = i'.castSucc.succ := Fin.castSucc_succ i'
      conv_lhs => rw [List.ofFn_succ]
      conv_rhs => rw [List.ofFn_succ]
      rw [List.prod_cons, List.prod_cons]
      have hhead : (if (0 : Fin (m + 2)) = i'.succ.castSucc then
          A i'.succ.castSucc * A i'.succ.succ * (A i'.succ.castSucc)⁻¹
        else A (Equiv.swap i'.succ.castSucc i'.succ.succ 0)) = A 0 := by
        have h0c : (0 : Fin (m + 2)) ≠ i'.succ.castSucc := by
          rw [hcast]
          exact (Fin.succ_ne_zero _).symm
        have h0s : (0 : Fin (m + 2)) ≠ i'.succ.succ := (Fin.succ_ne_zero _).symm
        simp only [h0c, ↓reduceIte, Equiv.swap_apply_of_ne_of_ne h0c h0s]
      have htail : (List.ofFn fun k : Fin (m + 1) ↦
          if k.succ = i'.succ.castSucc then
            A i'.succ.castSucc * A i'.succ.succ * (A i'.succ.castSucc)⁻¹
          else A (Equiv.swap i'.succ.castSucc i'.succ.succ k.succ)) =
          List.ofFn fun k : Fin (m + 1) ↦
            if k = i'.castSucc then
              A i'.castSucc.succ * A i'.succ.succ * (A i'.castSucc.succ)⁻¹
            else A (Equiv.swap i'.castSucc i'.succ k).succ := by
        refine congrArg List.ofFn (funext fun k ↦ ?_)
        rw [hcast]
        simp only [Fin.succ_inj]
        split_ifs with hk
        · rfl
        · congr 1
          rw [Equiv.swap_apply_def, Equiv.swap_apply_def]
          simp only [Fin.succ_inj]
          split_ifs <;> rfl
      rw [hhead, htail, list_ofFn_prod_swap_castSucc_succ m i' (fun k ↦ A k.succ)]

private theorem mem_multiplicativeHornLocus_comp_swap_castSucc_succ {n m : ℕ}
    {α : Fin (m + 1) → Fin n → ℝ} (i : Fin m)
    (hα : α ∈ multiplicativeHornLocus n (m + 1)) :
    α ∘ Equiv.swap i.castSucc i.succ ∈ multiplicativeHornLocus n (m + 1) := by
  rw [mem_multiplicativeHornLocus_iff] at hα ⊢
  obtain ⟨hmem, A, hA, hprod⟩ := hα
  let τ : Equiv.Perm (Fin (m + 1)) := Equiv.swap i.castSucc i.succ
  let B : Fin (m + 1) → Matrix.specialUnitaryGroup (Fin n) ℂ := fun j ↦
    if j = i.castSucc then A i.castSucc * A i.succ * (A i.castSucc)⁻¹ else A (τ j)
  refine ⟨fun j ↦ hmem (τ j), B, fun j ↦ ?_, ?_⟩
  · by_cases hj : j = i.castSucc
    · subst hj
      simp only [B, ↓reduceIte]
      rw [PaperLib.Matrix.mem_specialUnitaryAlcoveConjClass_iff]
      have hconj₁ : IsConj (A i.castSucc * A i.succ * (A i.castSucc)⁻¹) (A i.succ) :=
        isConj_iff.mpr ⟨(A i.castSucc)⁻¹, by group⟩
      have hdiag_eq :
          PaperLib.Matrix.specialUnitaryAlcoveDiag (α i.succ) (hmem i.succ).2.2 =
            PaperLib.Matrix.specialUnitaryAlcoveDiag ((α ∘ τ) i.castSucc)
              (hmem (τ i.castSucc)).2.2 := by
        congr 1
        simp [τ]
      rw [← hdiag_eq]
      exact hconj₁.trans (PaperLib.Matrix.mem_specialUnitaryAlcoveConjClass_iff.mp (hA i.succ))
    · simp only [B, hj, ↓reduceIte]
      exact hA (τ j)
  · change (List.ofFn fun j : Fin (m + 1) ↦
      if j = i.castSucc then A i.castSucc * A i.succ * (A i.castSucc)⁻¹ else A (τ j)).prod = 1
    exact (list_ofFn_prod_swap_castSucc_succ m i A).trans hprod

/-- Reindexing factors along any permutation `σ : Equiv.Perm (Fin s)` preserves membership in
`multiplicativeHornLocus n s`. -/
theorem mem_multiplicativeHornLocus_comp_perm {n s : ℕ} {α : Fin s → Fin n → ℝ}
    (σ : Equiv.Perm (Fin s)) (hα : α ∈ multiplicativeHornLocus n s) :
    α ∘ σ ∈ multiplicativeHornLocus n s := by
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · have hσ : σ = 1 := Subsingleton.elim σ 1
    simpa [hσ] using hα
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hs.ne'
    have hmem : σ ∈ Submonoid.closure (Set.range fun i : Fin m ↦ Equiv.swap i.castSucc i.succ) := by
      rw [Equiv.Perm.mclosure_swap_castSucc_succ m]
      trivial
    revert α
    induction hmem using Submonoid.closure_induction with
    | mem π hπ =>
      rcases hπ with ⟨i, rfl⟩
      intro α hα
      exact mem_multiplicativeHornLocus_comp_swap_castSucc_succ i hα
    | one =>
      intro α hα
      simpa using hα
    | mul π₁ π₂ _ _ ih₁ ih₂ =>
      intro α hα
      have hcomp : α ∘ (π₁ * π₂) = (α ∘ π₁) ∘ π₂ := by ext j k; rfl
      rw [hcomp]
      exact ih₂ (ih₁ hα)

/-- **Permutation symmetry across factors**: for every permutation `σ : Equiv.Perm (Fin s)`,
`α ∘ σ ∈ multiplicativeHornLocus n s ↔ α ∈ multiplicativeHornLocus n s`. -/
theorem mem_multiplicativeHornLocus_comp_perm_iff {n s : ℕ} {α : Fin s → Fin n → ℝ}
    (σ : Equiv.Perm (Fin s)) :
    α ∘ σ ∈ multiplicativeHornLocus n s ↔ α ∈ multiplicativeHornLocus n s :=
  ⟨fun h ↦ by
    have h' := mem_multiplicativeHornLocus_comp_perm σ.symm h
    have heq : (α ∘ σ) ∘ σ.symm = α := by ext j k; simp
    rwa [heq] at h', mem_multiplicativeHornLocus_comp_perm σ⟩

/-- **Target-conjugacy `(s + 1)`-factor reduction**: for `α : Fin s → Fin n → ℝ` with
`∀ j, α j ∈ Δ(n)` and `β ∈ Δ(n)`, there exist `A : Fin s → SU(n)` in the conjugacy classes of
`α j` whose ordered product `(List.ofFn A).prod` lies in the conjugacy class of `β` if and only if
the appended `(s + 1)`-tuple `Fin.snoc α (PaperLib.Matrix.dualAlcoveVec β)` belongs to
`multiplicativeHornLocus n (s + 1)`. -/
theorem specialUnitary_exists_prod_mem_conjClass_iff_mem_locus {n s : ℕ}
    {α : Fin s → Fin n → ℝ} (hα : ∀ j : Fin s, α j ∈ PaperLib.Matrix.specialUnitaryAlcove n)
    {β : Fin n → ℝ} (hβ : β ∈ PaperLib.Matrix.specialUnitaryAlcove n) :
    (∃ A : Fin s → Matrix.specialUnitaryGroup (Fin n) ℂ,
      (∀ j : Fin s, A j ∈ PaperLib.Matrix.specialUnitaryAlcoveConjClass (α j) (hα j).2.2) ∧
        (List.ofFn A).prod ∈ PaperLib.Matrix.specialUnitaryAlcoveConjClass β hβ.2.2) ↔
      Fin.snoc α (PaperLib.Matrix.dualAlcoveVec β) ∈ multiplicativeHornLocus n (s + 1) := by
  let γ : Fin (s + 1) → Fin n → ℝ := Fin.snoc α (PaperLib.Matrix.dualAlcoveVec β)
  have hsnoc : ∀ j : Fin (s + 1), γ j ∈ PaperLib.Matrix.specialUnitaryAlcove n := by
    intro j
    refine Fin.lastCases ?_ (fun i ↦ ?_) j
    · simpa [γ] using PaperLib.Matrix.dualAlcoveVec_mem_specialUnitaryAlcove hβ
    · simpa [γ] using hα i
  change _ ↔ γ ∈ multiplicativeHornLocus n (s + 1)
  rw [mem_multiplicativeHornLocus_iff]
  refine ⟨fun ⟨A, hA, hprod_mem⟩ ↦ ?_, fun ⟨_, B, hB, hBprod⟩ ↦ ?_⟩
  · let P := (List.ofFn A).prod
    let C : Fin (s + 1) → Matrix.specialUnitaryGroup (Fin n) ℂ := Fin.snoc A P⁻¹
    refine ⟨hsnoc, C, fun j ↦ ?_, ?_⟩
    · refine Fin.lastCases ?_ (fun i ↦ ?_) j
      · simp only [C, Fin.snoc_last, PaperLib.Matrix.mem_specialUnitaryAlcoveConjClass_iff]
        obtain ⟨u, hu⟩ :=
          isConj_iff.mp (PaperLib.Matrix.mem_specialUnitaryAlcoveConjClass_iff.mp hprod_mem)
        have hinv_conj : IsConj P⁻¹ (PaperLib.Matrix.specialUnitaryAlcoveDiag β hβ.2.2)⁻¹ :=
          isConj_iff.mpr ⟨u, by calc
            u * P⁻¹ * u⁻¹ = (u * P * u⁻¹)⁻¹ := by group
            _ = (PaperLib.Matrix.specialUnitaryAlcoveDiag β hβ.2.2)⁻¹ := by rw [hu]⟩
        have hdual_conj := PaperLib.Matrix.isConj_inv_specialUnitaryAlcoveDiag_dualAlcoveVec hβ.2.2
        have hdiag_eq : PaperLib.Matrix.specialUnitaryAlcoveDiag (PaperLib.Matrix.dualAlcoveVec β)
            (PaperLib.Matrix.sum_dualAlcoveVec_eq_zero hβ.2.2) =
            PaperLib.Matrix.specialUnitaryAlcoveDiag (γ (Fin.last s))
              (hsnoc (Fin.last s)).2.2 := by
          congr 1; simp [γ]
        exact hinv_conj.trans (hdiag_eq ▸ hdual_conj)
      · have hAi := PaperLib.Matrix.mem_specialUnitaryAlcoveConjClass_iff.mp (hA i)
        simp only [C, Fin.snoc_castSucc, PaperLib.Matrix.mem_specialUnitaryAlcoveConjClass_iff]
        have hdiag_eq : PaperLib.Matrix.specialUnitaryAlcoveDiag (α i) (hα i).2.2 =
            PaperLib.Matrix.specialUnitaryAlcoveDiag (γ i.castSucc) (hsnoc i.castSucc).2.2 := by
          congr 1; simp [γ]
        rwa [← hdiag_eq]
    · rw [List.ofFn_succ', List.prod_concat]
      simp [C, P]
  · refine ⟨fun i ↦ B i.castSucc, fun i ↦ ?_, ?_⟩
    · have hBi := PaperLib.Matrix.mem_specialUnitaryAlcoveConjClass_iff.mp (hB i.castSucc)
      rw [PaperLib.Matrix.mem_specialUnitaryAlcoveConjClass_iff]
      have hdiag_eq :
          PaperLib.Matrix.specialUnitaryAlcoveDiag (γ i.castSucc) (hsnoc i.castSucc).2.2 =
            PaperLib.Matrix.specialUnitaryAlcoveDiag (α i) (hα i).2.2 := by
        congr 1; simp [γ]
      rwa [hdiag_eq] at hBi
    · rw [List.ofFn_succ', List.prod_concat] at hBprod
      have hprod_eq : (List.ofFn fun i : Fin s ↦ B i.castSucc).prod = (B (Fin.last s))⁻¹ :=
        eq_inv_of_mul_eq_one_left hBprod
      rw [hprod_eq, PaperLib.Matrix.mem_specialUnitaryAlcoveConjClass_iff]
      have hBlast := PaperLib.Matrix.mem_specialUnitaryAlcoveConjClass_iff.mp (hB (Fin.last s))
      have hdiag_last :
          PaperLib.Matrix.specialUnitaryAlcoveDiag (γ (Fin.last s)) (hsnoc (Fin.last s)).2.2 =
            PaperLib.Matrix.specialUnitaryAlcoveDiag (PaperLib.Matrix.dualAlcoveVec β)
              (PaperLib.Matrix.sum_dualAlcoveVec_eq_zero hβ.2.2) := by
        congr 1; simp [γ]
      rw [hdiag_last] at hBlast
      obtain ⟨u, hu⟩ := isConj_iff.mp hBlast
      have hinv_conj : IsConj (B (Fin.last s))⁻¹
          (PaperLib.Matrix.specialUnitaryAlcoveDiag (PaperLib.Matrix.dualAlcoveVec β)
            (PaperLib.Matrix.sum_dualAlcoveVec_eq_zero hβ.2.2))⁻¹ :=
        isConj_iff.mpr ⟨u, by calc
          u * (B (Fin.last s))⁻¹ * u⁻¹ = (u * B (Fin.last s) * u⁻¹)⁻¹ := by group
          _ = (PaperLib.Matrix.specialUnitaryAlcoveDiag (PaperLib.Matrix.dualAlcoveVec β)
                (PaperLib.Matrix.sum_dualAlcoveVec_eq_zero hβ.2.2))⁻¹ := by rw [hu]⟩
      have hdual_inv := PaperLib.Matrix.isConj_inv_specialUnitaryAlcoveDiag_dualAlcoveVec
        (PaperLib.Matrix.sum_dualAlcoveVec_eq_zero hβ.2.2)
      have hdiag_dd : PaperLib.Matrix.specialUnitaryAlcoveDiag
          (PaperLib.Matrix.dualAlcoveVec (PaperLib.Matrix.dualAlcoveVec β))
          (PaperLib.Matrix.sum_dualAlcoveVec_eq_zero
            (PaperLib.Matrix.sum_dualAlcoveVec_eq_zero hβ.2.2)) =
          PaperLib.Matrix.specialUnitaryAlcoveDiag β hβ.2.2 := by
        congr 1
        exact PaperLib.Matrix.dualAlcoveVec_dualAlcoveVec β
      exact hinv_conj.trans (hdiag_dd ▸ hdual_inv)

/-! ### 2. Multiplicative Horn Characterization Predicate -/

/-- The **Multiplicative Horn Property**
`PaperLib.AlgebraicGeometry.MultiplicativeHornProperty n s` (Agnihotri–Woodward, *Math. Res. Lett.*
**5** (1998), no. 6, 817–836, Thm. 7.1; Teleman–Woodward, *Ann. Inst. Fourier (Grenoble)* **53**
(2003), no. 3, 713–748; Belkale, *J. Amer. Math. Soc.* **21** (2008), no. 2, 365–408, Thm. 1.1;
see also Belkale, *Ann. of Math. (2)* **195** (2022), no. 3, 911–995, Thm. 1.4.3): for every
`s`-tuple `α : Fin s → Fin n → ℝ` of elements in the special unitary Weyl alcove `Δ(n)`, there exist
matrices `A : Fin s → Matrix.specialUnitaryGroup (Fin n) ℂ` in the `SU(n)`-conjugacy classes of
`α j` whose ordered product `(List.ofFn A).prod` equals `1` if and only if
`quantumHornCondition α` holds. -/
def MultiplicativeHornProperty (n s : ℕ) : Prop :=
  ∀ {α : Fin s → Fin n → ℝ} (hα : ∀ j : Fin s, α j ∈ PaperLib.Matrix.specialUnitaryAlcove n),
    (∃ A : Fin s → Matrix.specialUnitaryGroup (Fin n) ℂ,
      (∀ j : Fin s, A j ∈ PaperLib.Matrix.specialUnitaryAlcoveConjClass (α j) (hα j).2.2) ∧
        (List.ofFn A).prod = 1) ↔
      quantumHornCondition α

@[grind =]
theorem multiplicativeHornProperty_iff {n s : ℕ} :
    MultiplicativeHornProperty n s ↔
      ∀ {α : Fin s → Fin n → ℝ}
        (hα : ∀ j : Fin s, α j ∈ PaperLib.Matrix.specialUnitaryAlcove n),
        (∃ A : Fin s → Matrix.specialUnitaryGroup (Fin n) ℂ,
          (∀ j : Fin s, A j ∈ PaperLib.Matrix.specialUnitaryAlcoveConjClass (α j) (hα j).2.2) ∧
            (List.ofFn A).prod = 1) ↔
          quantumHornCondition α :=
  Iff.rfl

/-! ### 3. Conditional Consequences of `MultiplicativeHornProperty` -/

/-- Assuming `MultiplicativeHornProperty n s`, the multiplicative Horn locus
`multiplicativeHornLocus n s` is convex in `Fin s → Fin n → ℝ`. -/
theorem convex_multiplicativeHornLocus {n s : ℕ} (hHorn : MultiplicativeHornProperty n s) :
    Convex ℝ (multiplicativeHornLocus n s) := by
  have heq : multiplicativeHornLocus n s =
      (Set.univ.pi fun _ : Fin s ↦ PaperLib.Matrix.specialUnitaryAlcove n) ∩
        {α : Fin s → Fin n → ℝ | quantumHornCondition α} := by
    ext α
    rw [mem_multiplicativeHornLocus_iff]
    exact ⟨fun ⟨hα, hA⟩ ↦ ⟨fun j _ ↦ hα j, (hHorn hα).mp hA⟩,
      fun ⟨hα, hq⟩ ↦ ⟨fun j ↦ hα j (Set.mem_univ j),
        (hHorn (fun j ↦ hα j (Set.mem_univ j))).mpr hq⟩⟩
  rw [heq]
  exact (convex_pi fun _ _ ↦ PaperLib.Matrix.convex_specialUnitaryAlcove n).inter
    (convex_setOf_quantumHornCondition n s)

/-- **Conditional target-conjugacy `(s + 1)`-factor reformulation**: assuming
`MultiplicativeHornProperty n (s + 1)`, for `α : Fin s → Fin n → ℝ` with `∀ j, α j ∈ Δ(n)` and
`β ∈ Δ(n)`, there exist `A : Fin s → SU(n)` in the conjugacy classes of `α j` whose ordered
product `(List.ofFn A).prod` lies in the conjugacy class of `β` if and only if the appended
`(s + 1)`-tuple `Fin.snoc α (PaperLib.Matrix.dualAlcoveVec β)` satisfies
`quantumHornCondition`. -/
theorem specialUnitary_exists_prod_mem_conjClass_iff_quantumHorn {n s : ℕ}
    (hHorn : MultiplicativeHornProperty n (s + 1))
    {α : Fin s → Fin n → ℝ} (hα : ∀ j : Fin s, α j ∈ PaperLib.Matrix.specialUnitaryAlcove n)
    {β : Fin n → ℝ} (hβ : β ∈ PaperLib.Matrix.specialUnitaryAlcove n) :
    (∃ A : Fin s → Matrix.specialUnitaryGroup (Fin n) ℂ,
      (∀ j : Fin s, A j ∈ PaperLib.Matrix.specialUnitaryAlcoveConjClass (α j) (hα j).2.2) ∧
        (List.ofFn A).prod ∈ PaperLib.Matrix.specialUnitaryAlcoveConjClass β hβ.2.2) ↔
      quantumHornCondition
        (Fin.snoc α (PaperLib.Matrix.dualAlcoveVec β) : Fin (s + 1) → Fin n → ℝ) := by
  rw [specialUnitary_exists_prod_mem_conjClass_iff_mem_locus hα hβ,
    mem_multiplicativeHornLocus_iff]
  have hsnoc : ∀ j : Fin (s + 1),
      (Fin.snoc α (PaperLib.Matrix.dualAlcoveVec β) : Fin (s + 1) → Fin n → ℝ) j ∈
        PaperLib.Matrix.specialUnitaryAlcove n := by
    intro j
    refine Fin.lastCases ?_ (fun i ↦ ?_) j
    · simpa using PaperLib.Matrix.dualAlcoveVec_mem_specialUnitaryAlcove hβ
    · simpa using hα i
  exact ⟨fun ⟨_, hA⟩ ↦ (hHorn hsnoc).mp hA, fun hq ↦ ⟨hsnoc, (hHorn hsnoc).mpr hq⟩⟩

/-! ### 4. Unconditional Base Cases and Sharpness Counterexamples -/

/-- **Low-rank base case (`n ≤ 1`, product realization)**: for `n ≤ 1`, every `s`-tuple in `Δ(n)`
is realized in `SU(n)` by `A = 1` with ordered product `1`. -/
theorem specialUnitary_exists_prod_eq_one_of_le_one {n s : ℕ} (hn : n ≤ 1)
    {α : Fin s → Fin n → ℝ} (hα : ∀ j : Fin s, α j ∈ PaperLib.Matrix.specialUnitaryAlcove n) :
    ∃ A : Fin s → Matrix.specialUnitaryGroup (Fin n) ℂ,
      (∀ j : Fin s, A j ∈ PaperLib.Matrix.specialUnitaryAlcoveConjClass (α j) (hα j).2.2) ∧
        (List.ofFn A).prod = 1 := by
  refine ⟨fun _ ↦ 1, fun j ↦ ?_, by simp [List.prod_replicate]⟩
  have hzero : α j = 0 :=
    PaperLib.Matrix.eq_zero_of_mem_specialUnitaryAlcove_subsingleton hn (hα j)
  rw [PaperLib.Matrix.mem_specialUnitaryAlcoveConjClass_iff]
  have hdiag : PaperLib.Matrix.specialUnitaryAlcoveDiag (α j) (hα j).2.2 = 1 :=
    (PaperLib.Matrix.specialUnitaryAlcoveDiag_eq_one_iff_of_mem (hα j)).mpr hzero
  exact isConj_one_right.mpr hdiag

/-- **Low-rank base case (`n ≤ 1`, quantum Horn condition)**: for `n ≤ 1`, every `s`-tuple
`α : Fin s → Fin n → ℝ` vacuously satisfies `quantumHornCondition`, since no integer `r` satisfies
`0 < r < n`. -/
theorem quantumHornCondition_of_le_one {n s : ℕ} (hn : n ≤ 1) (α : Fin s → Fin n → ℝ) :
    quantumHornCondition α := by
  intro r _ hr₀ hrn
  omega

/-- **Low-rank Multiplicative Horn Property (`n ≤ 1`)**: for every `n ≤ 1` and every `s : ℕ`,
`MultiplicativeHornProperty n s` holds unconditionally. -/
theorem multiplicativeHornProperty_of_le_one {n s : ℕ} (hn : n ≤ 1) :
    MultiplicativeHornProperty n s :=
  fun hα ↦ ⟨fun _ ↦ quantumHornCondition_of_le_one hn _,
    fun _ ↦ specialUnitary_exists_prod_eq_one_of_le_one hn hα⟩

/-- **Empty-product base case (`s = 0`, product realization)**: for `s = 0`, the unique empty tuple
in `Δ(n)^0` is realized in `SU(n)` by the empty product `1`. -/
theorem specialUnitary_exists_prod_fin_zero {n : ℕ}
    {α : Fin 0 → Fin n → ℝ} (hα : ∀ j : Fin 0, α j ∈ PaperLib.Matrix.specialUnitaryAlcove n) :
    ∃ A : Fin 0 → Matrix.specialUnitaryGroup (Fin n) ℂ,
      (∀ j : Fin 0, A j ∈ PaperLib.Matrix.specialUnitaryAlcoveConjClass (α j) (hα j).2.2) ∧
        (List.ofFn A).prod = 1 :=
  ⟨Fin.elim0, fun j ↦ Fin.elim0 j, by simp⟩

/-- **Empty-product base case (`s = 0`, quantum Horn condition)**: for `s = 0`, every
`α : Fin 0 → Fin n → ℝ` satisfies `quantumHornCondition`. -/
theorem quantumHornCondition_fin_zero {n : ℕ} (α : Fin 0 → Fin n → ℝ) :
    quantumHornCondition α := by
  intro _ d _ _ _ _ _
  simp only [Finset.univ_eq_empty, Finset.sum_empty]
  exact Nat.cast_nonneg d

/-- **Empty-product Multiplicative Horn Property (`s = 0`)**: for every `n : ℕ`,
`MultiplicativeHornProperty n 0` holds unconditionally. -/
theorem multiplicativeHornProperty_fin_zero (n : ℕ) :
    MultiplicativeHornProperty n 0 :=
  fun hα ↦ ⟨fun _ ↦ quantumHornCondition_fin_zero _,
    fun _ ↦ specialUnitary_exists_prod_fin_zero hα⟩

/-- **Single-factor base case (`s = 1`, quantum Horn characterization)**: for every `n : ℕ` and
every `1`-tuple `α : Fin 1 → Fin n → ℝ` in `Δ(n)`, `quantumHornCondition α` holds if and only if
`α 0 = 0`. -/
theorem quantumHornCondition_fin_one_iff_eq_zero {n : ℕ} {α : Fin 1 → Fin n → ℝ}
    (hα : ∀ j : Fin 1, α j ∈ PaperLib.Matrix.specialUnitaryAlcove n) :
    quantumHornCondition α ↔ α 0 = 0 := by
  refine ⟨fun hq ↦ ?_, fun h0 ↦ ?_⟩
  · rcases le_or_gt n 1 with hn | hn
    · exact PaperLib.Matrix.eq_zero_of_mem_specialUnitaryAlcove_subsingleton hn (hα 0)
    · let I₀ : Finset (Fin n) := Finset.univ.filter fun x : Fin n ↦ x.val < 1
      have hI₀_eq : I₀ = {⟨0, by omega⟩} := by
        ext x
        simp only [I₀, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
          Fin.ext_iff]
        omega
      have hcard₀ : I₀.card = 1 := by rw [hI₀_eq, Finset.card_singleton]
      have hgw : grassmannianGW 1 n Nat.one_pos hn (fun _ : Fin 1 ↦ I₀) (fun _ ↦ hcard₀) 0 = 1 :=
        grassmannianGW_fin_one_filter_lt_zero 1 n Nat.one_pos hn (fun _ ↦ hcard₀)
      have hineq := hq 1 0 Nat.one_pos hn (fun _ : Fin 1 ↦ I₀) (fun _ ↦ hcard₀) hgw
      rw [Fin.sum_univ_one, hI₀_eq, Finset.sum_singleton, Nat.cast_zero] at hineq
      have hant := (hα 0).1
      have hsum := (hα 0).2.2
      have hnonpos : ∀ k : Fin n, α 0 k ≤ 0 := fun k ↦
        (hant (Fin.mk_le_mk.mpr (Nat.zero_le k.val))).trans hineq
      ext k
      have hk_ge : 0 ≤ α 0 k := by
        have herase := Finset.add_sum_erase Finset.univ (α 0) (Finset.mem_univ k)
        have hrest : ∑ i ∈ Finset.univ.erase k, α 0 i ≤ 0 :=
          Finset.sum_nonpos fun i _ ↦ hnonpos i
        linarith
      exact le_antisymm (hnonpos k) hk_ge
  · intro _ d _ _ _ _ _
    rw [Fin.sum_univ_one, h0]
    simp only [Pi.zero_apply, Finset.sum_const_zero]
    exact Nat.cast_nonneg d

/-- **Single-factor Multiplicative Horn Theorem (`s = 1`)**: for every `n : ℕ` and every
`α : Fin 1 → Fin n → ℝ` in `Δ(n)`, product realization in `SU(n)` is equivalent to
`quantumHornCondition α`. -/
theorem specialUnitary_exists_prod_fin_one_iff_quantumHornCondition {n : ℕ}
    {α : Fin 1 → Fin n → ℝ} (hα : ∀ j : Fin 1, α j ∈ PaperLib.Matrix.specialUnitaryAlcove n) :
    (∃ A : Fin 1 → Matrix.specialUnitaryGroup (Fin n) ℂ,
      (∀ j : Fin 1, A j ∈ PaperLib.Matrix.specialUnitaryAlcoveConjClass (α j) (hα j).2.2) ∧
        (List.ofFn A).prod = 1) ↔
      quantumHornCondition α :=
  (PaperLib.Matrix.specialUnitary_exists_prod_fin_one_iff hα).trans
    (quantumHornCondition_fin_one_iff_eq_zero hα).symm

/-- **Single-factor Multiplicative Horn Property (`s = 1`)**: for every `n : ℕ`,
`MultiplicativeHornProperty n 1` holds unconditionally. -/
theorem multiplicativeHornProperty_fin_one (n : ℕ) :
    MultiplicativeHornProperty n 1 :=
  fun hα ↦ specialUnitary_exists_prod_fin_one_iff_quantumHornCondition hα

/-- **Sharpness of positive-degree quantum inequalities, part (a) (classical `d = 0`
insufficiency)**: in rank `n = 2` with `s = 3` factors, the central alcove triple
`fun _ : Fin 3 ↦ PaperLib.Matrix.su2AlcoveVec Real.pi` (`= (1/2, -1/2) ∈ Δ(2)`) satisfies every
classical `d = 0` Grassmannian Horn inequality, with left-hand sum equal to `-1 / 2 ≤ 0`. -/
theorem classical_horn_holds_central_su2_fin_three :
    let α : Fin 3 → Fin 2 → ℝ := fun _ ↦ PaperLib.Matrix.su2AlcoveVec Real.pi
    (∀ j : Fin 3, α j ∈ PaperLib.Matrix.specialUnitaryAlcove 2) ∧
      ∀ (r : ℕ) (hr₀ : 0 < r) (hrn : r < 2) (I : Fin 3 → Finset (Fin 2))
        (hI : ∀ j : Fin 3, (I j).card = r),
        grassmannianGW r 2 hr₀ hrn I hI 0 = 1 →
          ∑ j : Fin 3, ∑ k ∈ I j, α j k = -(1 / 2 : ℝ) ∧
            ∑ j : Fin 3, ∑ k ∈ I j, α j k ≤ 0 := by
  dsimp only
  have hmem : PaperLib.Matrix.su2AlcoveVec Real.pi ∈ PaperLib.Matrix.specialUnitaryAlcove 2 :=
    PaperLib.Matrix.su2AlcoveVec_mem_specialUnitaryAlcove_iff.mpr ⟨Real.pi_nonneg, le_rfl⟩
  have h0 : PaperLib.Matrix.su2AlcoveVec Real.pi 0 = 1 / 2 := by
    rw [PaperLib.Matrix.su2AlcoveVec_apply_zero]
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp [hpi]
  have h1 : PaperLib.Matrix.su2AlcoveVec Real.pi 1 = -(1 / 2) := by
    rw [PaperLib.Matrix.su2AlcoveVec_apply_one]
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp [hpi]
  refine ⟨fun _ ↦ hmem, fun r hr₀ hrn I hI hgw ↦ ?_⟩
  obtain rfl : r = 1 := by omega
  have hclass := (grassmannianGW_one_two_fin_three_eq_one_iff I hI 0).mp hgw
  rcases hclass with ⟨_, hcases⟩ | ⟨hd, _⟩
  · have hval :
        ∑ j : Fin 3, ∑ k ∈ I j, PaperLib.Matrix.su2AlcoveVec Real.pi k = -(1 / 2 : ℝ) := by
      rw [Fin.sum_univ_three]
      rcases hcases with ⟨hI0, hI1, hI2⟩ | ⟨hI0, hI1, hI2⟩ | ⟨hI0, hI1, hI2⟩ <;>
        (rw [hI0, hI1, hI2]; simp only [Finset.sum_singleton, h0, h1]; ring)
    exact ⟨hval, by linarith⟩
  · omega

/-- **Sharpness of positive-degree quantum inequalities, part (b)**: for the central `SU(2)` alcove
triple `α = fun _ : Fin 3 ↦ PaperLib.Matrix.su2AlcoveVec Real.pi`, no triple `A : Fin 3 → SU(2)` in
the conjugacy classes of `α j` satisfies `(List.ofFn A).prod = 1`, and the degree-`1` quantum Horn
inequality at `r = 1`, `I = fun _ ↦ {0}` has `grassmannianGW = 1` while
`∑ j, ∑ k ∈ I j, α j k = 3 / 2 > 1` (so `¬ quantumHornCondition α`). -/
theorem not_exists_prod_eq_one_central_su2_fin_three_and_quantum_violation :
    let α : Fin 3 → Fin 2 → ℝ := fun _ ↦ PaperLib.Matrix.su2AlcoveVec Real.pi
    let hα : ∀ j : Fin 3, α j ∈ PaperLib.Matrix.specialUnitaryAlcove 2 :=
      fun _ ↦
        PaperLib.Matrix.su2AlcoveVec_mem_specialUnitaryAlcove_iff.mpr ⟨Real.pi_nonneg, le_rfl⟩
    (¬ ∃ A : Fin 3 → Matrix.specialUnitaryGroup (Fin 2) ℂ,
        (∀ j : Fin 3, A j ∈ PaperLib.Matrix.specialUnitaryAlcoveConjClass (α j) (hα j).2.2) ∧
          (List.ofFn A).prod = 1) ∧
      grassmannianGW 1 2 Nat.one_pos Nat.one_lt_two (fun _ : Fin 3 ↦ ({0} : Finset (Fin 2)))
        (fun _ ↦ Finset.card_singleton 0) 1 = 1 ∧
      ∑ j : Fin 3, ∑ k ∈ ({0} : Finset (Fin 2)), α j k = (3 / 2 : ℝ) ∧
      ¬ quantumHornCondition α := by
  dsimp only
  set α : Fin 3 → Fin 2 → ℝ := fun _ ↦ PaperLib.Matrix.su2AlcoveVec Real.pi
  let hα : ∀ j : Fin 3, α j ∈ PaperLib.Matrix.specialUnitaryAlcove 2 :=
    fun _ ↦ PaperLib.Matrix.su2AlcoveVec_mem_specialUnitaryAlcove_iff.mpr ⟨Real.pi_nonneg, le_rfl⟩
  have hdiag_neg_one : ∀ j : Fin 3,
      (PaperLib.Matrix.specialUnitaryAlcoveDiag (α j) (hα j).2.2 : Matrix (Fin 2) (Fin 2) ℂ) =
        -1 := by
    intro j
    have hdiag_eq : PaperLib.Matrix.specialUnitaryAlcoveDiag (α j) (hα j).2.2 =
        TauCeti.SU2.torusExp Real.pi :=
      PaperLib.Matrix.specialUnitaryAlcoveDiag_su2AlcoveVec Real.pi
    rw [hdiag_eq, TauCeti.SU2.coe_torusExp]
    have hexp_neg : Complex.exp (-(Real.pi * Complex.I)) = -1 := by
      rw [Complex.exp_neg, Complex.exp_pi_mul_I]
      norm_num
    rw [Complex.exp_pi_mul_I, hexp_neg]
    ext a b
    fin_cases a <;> fin_cases b <;> simp
  have hno_prod : ¬ ∃ A : Fin 3 → Matrix.specialUnitaryGroup (Fin 2) ℂ,
      (∀ j : Fin 3, A j ∈ PaperLib.Matrix.specialUnitaryAlcoveConjClass (α j) (hα j).2.2) ∧
        (List.ofFn A).prod = 1 := by
    rintro ⟨A, hA, hprod⟩
    have hAj : ∀ j : Fin 3, (A j : Matrix (Fin 2) (Fin 2) ℂ) = -1 := fun j ↦ by
      obtain ⟨u, hu⟩ :=
        isConj_iff.mp (PaperLib.Matrix.mem_specialUnitaryAlcoveConjClass_iff.mp (hA j))
      have hmul : u * A j = PaperLib.Matrix.specialUnitaryAlcoveDiag (α j) (hα j).2.2 * u :=
        eq_mul_of_mul_inv_eq hu
      have hval := congrArg Subtype.val hmul
      rw [Submonoid.coe_mul, Submonoid.coe_mul, hdiag_neg_one j, neg_one_mul] at hval
      have hu_inv : (u⁻¹ : Matrix.specialUnitaryGroup (Fin 2) ℂ).val * u.val = 1 := by
        rw [← Submonoid.coe_mul, inv_mul_cancel, OneMemClass.coe_one]
      calc
        (A j : Matrix (Fin 2) (Fin 2) ℂ)
          = ((u⁻¹ : Matrix.specialUnitaryGroup (Fin 2) ℂ).val * u.val) * (A j).val := by
              rw [hu_inv, Matrix.one_mul]
        _ = (u⁻¹ : Matrix.specialUnitaryGroup (Fin 2) ℂ).val * (u.val * (A j).val) := by
              rw [Matrix.mul_assoc]
        _ = (u⁻¹ : Matrix.specialUnitaryGroup (Fin 2) ℂ).val * (-u.val) := by rw [hval]
        _ = -((u⁻¹ : Matrix.specialUnitaryGroup (Fin 2) ℂ).val * u.val) := by rw [Matrix.mul_neg]
        _ = -1 := by rw [hu_inv]
    simp only [List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one,
      Fin.succ_zero_eq_one, Fin.succ_one_eq_two] at hprod
    have hprod_val := congrArg Subtype.val hprod
    simp only [Submonoid.coe_mul, OneMemClass.coe_one, hAj 0, hAj 1, hAj 2, neg_mul, one_mul,
      neg_neg] at hprod_val
    have h00 := congr_fun₂ hprod_val 0 0
    simp only [Matrix.neg_apply, Matrix.one_apply_eq] at h00
    norm_num at h00
  have hgw : grassmannianGW 1 2 Nat.one_pos Nat.one_lt_two
      (fun _ : Fin 3 ↦ ({0} : Finset (Fin 2))) (fun _ ↦ Finset.card_singleton 0) 1 = 1 :=
    (grassmannianGW_one_two_fin_three_eq_one_iff _ _ 1).mpr (Or.inr ⟨rfl, rfl, rfl, rfl⟩)
  have hsum : ∑ j : Fin 3, ∑ k ∈ ({0} : Finset (Fin 2)), α j k = (3 / 2 : ℝ) := by
    have h0 : PaperLib.Matrix.su2AlcoveVec Real.pi 0 = 1 / 2 := by
      rw [PaperLib.Matrix.su2AlcoveVec_apply_zero]
      have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
      field_simp [hpi]
    simp only [α, Finset.sum_singleton, h0, Fin.sum_univ_three]
    ring
  refine ⟨hno_prod, hgw, hsum, fun hq ↦ ?_⟩
  have hle := hq 1 1 Nat.one_pos Nat.one_lt_two (fun _ : Fin 3 ↦ ({0} : Finset (Fin 2)))
    (fun _ ↦ Finset.card_singleton 0) hgw
  rw [hsum, Nat.cast_one] at hle
  linarith

/-- **Sharpness of the alcove hypothesis `α j ∈ Δ(n)`**: in rank `n = 2` with `s = 2` factors, the
antitone trace-zero vector `α₀ = ![1, -1]` lies outside `PaperLib.Matrix.specialUnitaryAlcove 2`
(violating `α₀ 0 - α₀ 1 ≤ 1`), while `α₁ = 0 ∈ PaperLib.Matrix.specialUnitaryAlcove 2`. Their
diagonal matrices `D(α₀) = 1` and `D(α₁) = 1` in `SU(2)` satisfy
`(List.ofFn ![D(α₀), D(α₁)]).prod = 1`, yet `![α₀, α₁]` violates `quantumHornCondition` at
`r = 1`, `d = 0`, `I = ![{0}, {1}]` (where `grassmannianGW = 1` and the subset sum equals
`1 > 0`). -/
theorem exists_prod_eq_one_and_not_quantumHornCondition_outside_alcove :
    let α₀ : Fin 2 → ℝ := ![1, -1]
    let α₁ : Fin 2 → ℝ := 0
    let hsum₀ : ∑ i : Fin 2, α₀ i = 0 := by simp [α₀, Fin.sum_univ_two]
    let hsum₁ : ∑ i : Fin 2, α₁ i = 0 := by simp [α₁]
    Antitone α₀ ∧
      α₀ ∉ PaperLib.Matrix.specialUnitaryAlcove 2 ∧
      α₁ ∈ PaperLib.Matrix.specialUnitaryAlcove 2 ∧
      PaperLib.Matrix.specialUnitaryAlcoveDiag α₀ hsum₀ = 1 ∧
      PaperLib.Matrix.specialUnitaryAlcoveDiag α₁ hsum₁ = 1 ∧
      (List.ofFn ![PaperLib.Matrix.specialUnitaryAlcoveDiag α₀ hsum₀,
        PaperLib.Matrix.specialUnitaryAlcoveDiag α₁ hsum₁]).prod = 1 ∧
      grassmannianGW 1 2 Nat.one_pos Nat.one_lt_two ![(({0} : Finset (Fin 2))), {1}]
        (fun j ↦ by fin_cases j <;> decide) 0 = 1 ∧
      (∑ j : Fin 2, ∑ k ∈ (![(({0} : Finset (Fin 2))), {1}] : Fin 2 → Finset (Fin 2)) j,
        (![α₀, α₁] : Fin 2 → Fin 2 → ℝ) j k) = 1 ∧
      ¬ quantumHornCondition ![α₀, α₁] := by
  dsimp only
  set α₀ : Fin 2 → ℝ := ![1, -1]
  set α₁ : Fin 2 → ℝ := 0
  have hsum₀ : ∑ i : Fin 2, α₀ i = 0 := by simp [α₀, Fin.sum_univ_two]
  have hsum₁ : ∑ i : Fin 2, α₁ i = 0 := by simp [α₁]
  have hant₀ : Antitone α₀ := fun i j hij ↦ by
    fin_cases i <;> fin_cases j
    · exact le_rfl
    · simp [α₀]
    · exact absurd hij (by decide)
    · exact le_rfl
  have hnot_mem : α₀ ∉ PaperLib.Matrix.specialUnitaryAlcove 2 := by
    rw [PaperLib.Matrix.mem_specialUnitaryAlcove_iff]
    rintro ⟨_, hdiff, _⟩
    have h01 := hdiff 0 1
    simp only [α₀, Matrix.cons_val_zero, Matrix.cons_val_one] at h01
    linarith
  have hmem₁ : α₁ ∈ PaperLib.Matrix.specialUnitaryAlcove 2 :=
    PaperLib.Matrix.zero_mem_specialUnitaryAlcove 2
  have hdiag₀ : PaperLib.Matrix.specialUnitaryAlcoveDiag α₀ hsum₀ = 1 := by
    apply Subtype.ext
    rw [PaperLib.Matrix.coe_specialUnitaryAlcoveDiag, OneMemClass.coe_one]
    ext i j
    fin_cases i <;> fin_cases j
    · simp only [Fin.zero_eta, Matrix.diagonal_apply_eq, Matrix.one_apply_eq, α₀,
        Matrix.cons_val_zero, Complex.ofReal_one, mul_one]
      exact Complex.exp_two_pi_mul_I
    · simp [Matrix.diagonal_apply_ne]
    · simp [Matrix.diagonal_apply_ne]
    · simp only [Fin.mk_one, Matrix.diagonal_apply_eq, Matrix.one_apply_eq, α₀, Matrix.cons_val_one,
        Matrix.cons_val_zero, Complex.ofReal_neg, Complex.ofReal_one, mul_neg, mul_one,
        Complex.exp_neg, Complex.exp_two_pi_mul_I, inv_one]
  have hdiag₁ : PaperLib.Matrix.specialUnitaryAlcoveDiag α₁ hsum₁ = 1 :=
    PaperLib.Matrix.specialUnitaryAlcoveDiag_zero hsum₁
  have hprod : (List.ofFn ![PaperLib.Matrix.specialUnitaryAlcoveDiag α₀ hsum₀,
      PaperLib.Matrix.specialUnitaryAlcoveDiag α₁ hsum₁]).prod = 1 := by
    simp [hdiag₀, hdiag₁]
  let I : Fin 2 → Finset (Fin 2) := ![{0}, {1}]
  have hI : ∀ j : Fin 2, (I j).card = 1 := fun j ↦ by fin_cases j <;> decide
  have hgw : grassmannianGW 1 2 Nat.one_pos Nat.one_lt_two I hI 0 = 1 := by
    rw [grassmannianGW_one_two I hI 0]
    have hcard : (Finset.univ.filter fun j : Fin 2 ↦ (0 : Fin 2) ∈ I j).card = 1 := by decide
    rw [hcard]
    simp
  have hsum_val : (∑ j : Fin 2, ∑ k ∈ I j, (![α₀, α₁] : Fin 2 → Fin 2 → ℝ) j k) = 1 := by
    simp [I, α₀, α₁, Fin.sum_univ_two]
  refine ⟨hant₀, hnot_mem, hmem₁, hdiag₀, hdiag₁, hprod, hgw, hsum_val, fun hq ↦ ?_⟩
  have hle := hq 1 0 Nat.one_pos Nat.one_lt_two I hI hgw
  rw [hsum_val, Nat.cast_zero] at hle
  linarith

end PaperLib.AlgebraicGeometry
